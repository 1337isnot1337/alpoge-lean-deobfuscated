/- Reading edition
Derives a uniform syzygy bound for a lifted degree function from an iterated lift relation
combined with either unipotent relations or transcendence, perturbation and construction
hypotheses.
-/

module
public import P.AbelianHeights.S.SyzygyBoundAssembly
public import P.AbelianHeights.H.HomogenizationExistsProof
public import P.AbelianHeights.S.SpecialisationKernel
public import P.AbelianHeights.C.ComponentSpecialiseProof
public import P.AbelianHeights.S.SyzygyLiftProof
public import P.AbelianHeights.K.KernelPresentationProof
public import P.AbelianHeights.T.TwistedComponentKernelProof
public import P.AbelianHeights.H.HomogeneousPresentationProof
public import P.AbelianHeights.R.ResolutionAssemblyProof

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open ArithmeticCore.V.Vojta ArithmeticCore.Specialization12

theorem uniform_syzygy_of_lift_relations {G G' : ℕ → ℕ} (hLift48 : IteratedLift 1 G G')
    (hSyzygy : SyzygyModuloIdealStatement G) (hR : BoundedDifferenceChartEquations G) : hasUniformSyzygyBound G' :=
  syzygy_bound_of_ingredients
    (syzygy_lift_holds homogenization_exists_holds kernel_specialise_holds)
    (kernel_presentation_holds homogenization_exists_holds) twisted_component_kernel_holds
    (homogeneous_presentation_holds component_specialise_holds) resolution_assembly_holds
    hLift48 hSyzygy hR

theorem uniform_syzygy_of_transcendence_construction (G G' : ℕ → ℕ) (hLift48 : IteratedLift 1 G G')
    (h : TranscendenceBasisAlgSize G ∧ PolynomialBoundProperties2 G ∧ GeometricBoundProperties G) : hasUniformSyzygyBound G' :=
  uniform_syzygy_of_lift_relations hLift48 h.2.1.2.2.2.2.2.1 h.2.2.1

end ArithmeticCore.AbelianHeights2.WittVectors2
