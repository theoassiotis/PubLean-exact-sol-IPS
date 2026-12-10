import GaussianAffineKernelConsumer
import IntrinsicKilledBesselLawClosureConsumer
import RepulsiveStrongDoobConsumer

/-! The theorem signatures and the constructed analytic and
strong endpoints on the joint dependency resolution. -/

open ExactSolIPS
universe u

example : Theorem1_3.{u} := theorem1_3_intrinsic
example : Theorem1_5.{u} := theorem1_5_intrinsic
example : Theorem1_6.{u} := theorem1_6_intrinsic
example : Theorem1_9_proposed.{u} := theorem1_9_proposed_of_intrinsicScalarLaw

#check @ScalarTransitions.exists_densityExtension_region_independent_of_terminal_atLevel
#check @theorem1_9_exists_common_contour
#check @HasCanonicalRepulsiveSDE.indistinguishable
#check @exists_constructedVandermonde_strongSDE
#check @HasDeterminantalCorrelations.of_pathIdentDistrib

#print axioms theorem1_3_intrinsic
#print axioms theorem1_5_intrinsic
#print axioms theorem1_6_intrinsic
#print axioms theorem1_9_proposed_of_intrinsicScalarLaw
#print axioms ScalarTransitions.exists_densityExtension_region_independent_of_terminal_atLevel
#print axioms theorem1_9_exists_common_contour
#print axioms exists_constructedVandermonde_strongSDE
