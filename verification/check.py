"""Validate the source inventory and reproducibility contracts without invoking Lean."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
import subprocess
from lean_lex import spans, token_hash, self_test

if not __debug__:
    raise SystemExit('Run Python without optimization so all checks execute.')
ROOT = Path(__file__).resolve().parents[1]

def load(name):
    return json.loads((ROOT / name).read_text())

def main():
    self_test()
    expected = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT / name
        assert path.resolve().is_relative_to(ROOT) and path.is_file() and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.is_file()
              and not set(p.relative_to(ROOT).parts) & {'.lake', '.git', '__pycache__'}}
    assert actual == set(expected) | {'verification/files.sha256'}
    assert not (ROOT / '.github').exists()
    sources = load('verification/lean-sources.json')
    modules = {info['module'] for info in sources.values()}
    assert len(modules) == len(sources), 'Duplicate module name'
    assert {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*.lean')
            if not set(p.relative_to(ROOT).parts) & {'.lake', '.git'}} == set(sources)
    digest = hashlib.sha256(json.dumps({v['module']: v['executable_token_sha256']
                                       for v in sources.values()}, sort_keys=True,
                                      separators=(',', ':')).encode()).hexdigest()
    assert load('verification/source.json')['mathematical_sources_sha256'] == digest
    holes = []
    for name, info in sources.items():
        text = (ROOT / name).read_text()
        assert token_hash(text) == info['executable_token_sha256'], name
        lexical = list(spans(text))
        clean = ''.join(t if k != 'comment' else ''.join('\n' if c == '\n' else ' ' for c in t) for k, t in lexical)
        dependencies = []
        for line in clean.splitlines():
            match = re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)$', line)
            if match:
                parts = match[1].split()
                dependencies.extend(parts[1:] if parts[0] == 'all' else parts)
        for dep in dependencies:
            assert dep in modules or dep.split('.')[0] in {
                'Mathlib', 'Init', 'Lean', 'Std', 'Batteries', 'Aesop', 'Qq', 'Cli',
                'Plausible', 'ProofWidgets', 'LeanSearchClient', 'ImportGraph'}, (name, dep)
        holes.extend((name, t) for k, t in lexical if k == 'identifier' and t in {'sorry', 'admit', 'axiom', 'sorryAx'})
    assert len(holes) == 7 and all(p == 'comparators/Challenge.lean' and t == 'sorry' for p, t in holes), holes
    config = load('comparators/comparator.json')
    ledger = load('verification/statements.json')['statements']
    assert set(config['theorem_names']) == {s['declaration'] for s in ledger}
    assert set(config['permitted_axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
    assert not config.get('definition_names')
    challenge = (ROOT / 'comparators/Challenge.lean').read_text()
    for item in ledger:
        name = item['declaration'].split('.')[-1]
        start = re.search(r'(?m)^theorem ' + name + r'\b', challenge).start()
        finish = challenge.index(' :=', start)
        assert token_hash(challenge[start:finish]) == item['signature_token_sha256'], name
    for package in load('lake-manifest.json')['packages']:
        assert package['type'] == 'git' and re.fullmatch('[0-9a-f]{40}', package['rev'])
        assert package['url'].split('/')[3] in {'leanprover', 'leanprover-community'}
    config = tomllib.loads((ROOT / 'lakefile.toml').read_text())
    assert all(r['git'].split('/')[3] in {'leanprover', 'leanprover-community'} for r in config['require'])
    assert config['leanOptions']['autoImplicit'] is False
    matrix = next(lib for lib in config['lean_lib'] if lib['name'] == 'matrixBougerol')
    assert matrix['leanOptions']['autoImplicit'] is True
    configured = set()
    for lib in config['lean_lib']:
        if lib.get('srcDir', '').startswith('vendor/'):
            for module in lib['roots']:
                target = lib['srcDir'] + '/' + module.replace('.', '/') + '.lean'
                assert target in sources, target
                configured.add(target)
    assert configured == {p for p in sources if p.startswith('vendor/')}
    for path in ROOT.rglob('*.md'):
        if set(path.relative_to(ROOT).parts) & {'.lake', '.git'}:
            continue
        for link in re.findall(r'\]\(([^)]+)\)', path.read_text()):
            if '://' in link or link.startswith('#'):
                continue
            assert (path.parent / link.split('#')[0]).exists(), (path.name, link)
    for line in (ROOT / 'verification/evidence/historical-hashes.txt').read_text().splitlines():
        digest, name = line.split('  ', 1)
        if name.startswith('comparator/'):
            public_name = name.replace('comparator/', 'comparators/', 1)
            assert hashlib.sha256((ROOT / public_name).read_bytes()).hexdigest() == digest
    print(f'PASS: {len(expected)} payload hashes, {len(sources)} Lean token contracts, seven statements.')
    print('PASS: import closure, vendored Lake entries, public pins, placeholder isolation and links.')

def axiom_log(path):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",
                         Path(path).read_text(), re.S)
    required = set(load('comparators/comparator.json')['theorem_names'])
    found = set()
    for name, raw in reports:
        axioms = {word.strip() for word in raw.split(',') if word.strip()}
        assert axioms <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
        found.add(name)
    assert required <= found, ('Missing axiom reports', sorted(required - found))
    print('PASS: all seven required transitive axiom reports use permitted axioms.')


def dependency_checkouts():
    for package in load('lake-manifest.json')['packages']:
        path = ROOT / '.lake/packages' / package['name']
        head = subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'],
                                       text=True).strip()
        assert head == package['rev'], (package['name'], head, package['rev'])
        subprocess.run(['git', '-C', str(path), 'diff', '--exit-code', 'HEAD', '--'],
                       check=True, capture_output=True)
    print('PASS: public dependency checkouts match locked revisions and tracked sources.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--axiom-log', help='Check an existing Lean axiom diagnostic log.')
    parser.add_argument('--dependency-checkouts', action='store_true',
                        help='Check already resolved public Git dependencies.')
    options = parser.parse_args()
    main()
    if options.axiom_log:
        axiom_log(options.axiom_log)
    if options.dependency_checkouts:
        dependency_checkouts()
