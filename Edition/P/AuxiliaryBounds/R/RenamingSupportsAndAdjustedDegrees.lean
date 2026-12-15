/- Reading edition
Separates finite supports by renaming while fixing prescribed observables, and proves
invariance of rationality bounds and adjusted degrees under suitable renamings.
-/

module
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.admissibleDefect
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem exists_renamings_disjoint_supports {Γ Δ : Type} {W₀ : SampleDomain → Γ} {Z : SampleDomain → Δ} {I₀ J₀ : Finset CoordSlot}
    (hWDepends2 : DependsOn W₀ (I₀ : Set CoordSlot)) (hZDepends2 : DependsOn Z (J₀ : Set CoordSlot)) (hIJ : Disjoint I₀ J₀)
    {y f S : h.W.M.F} (hy : FinitelySupported y) (hf : FinitelySupported f) (hS : FinitelySupported S) :
    ∃ (g g' : RenamingGroup) (I J : Finset CoordSlot), Disjoint I J ∧ rename2 g W₀ = W₀ ∧ rename2 g' Z = Z ∧
      SupportedOn I (g • y) ∧ SupportedOn I (g • f) ∧ SupportedOn J (g' • S) := by
  classical
  obtain ⟨setY, hyProp⟩ := hy
  obtain ⟨setF, hKf⟩ := hf
  obtain ⟨setS, hKS⟩ := hS
  obtain ⟨g, I₁, hI₁, hg⟩ := exists_involutive_swap_disjoint ((setY ∪ setF) \ I₀) (I₀ ∪ J₀)
  obtain ⟨g', J₁, hJ₁, hg'⟩ := exists_involutive_swap_disjoint (setS \ J₀) (J₀ ∪ ((setY ∪ setF) ∩ I₀ ∪ I₁))
  have hK : (setY ∪ setF) ∩ I₀ ∪ (setY ∪ setF) \ I₀ = setY ∪ setF := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hSplitJ : setS ∩ J₀ ∪ setS \ J₀ = setS := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hd : Disjoint ((setY ∪ setF) ∩ I₀) ((setY ∪ setF) \ I₀ ∪ I₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  have hd' : Disjoint (setS ∩ J₀) (setS \ J₀ ∪ J₁) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1
    tauto
  refine ⟨g, g', (setY ∪ setF) ∩ I₀ ∪ I₁, setS ∩ J₀ ∪ J₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    have h2 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    have h3 := fun (hm : x ∈ I₀) => Finset.disjoint_left.mp hIJ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx hx' h1 h2
    tauto
  · refine PrimeCoordinates.Renaming.rename_eq_of_disjoint hg.renaming.1 ?_ hWDepends2
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ I₁) => Finset.disjoint_left.mp hI₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · refine PrimeCoordinates.Renaming.rename_eq_of_disjoint hg'.renaming.1 ?_ hZDepends2
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := fun (hm : x ∈ J₁) => Finset.disjoint_left.mp hJ₁ hm
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hx h1
    tauto
  · exact (hyProp.mono (by rw [hK]; exact Finset.subset_union_left)).swap_action hg hd
  · exact (hKf.mono (by rw [hK]; exact Finset.subset_union_right)).swap_action hg hd
  · exact (hKS.mono hSplitJ.symm.le).swap_action hg' hd'

theorem is_rat_smul {y : h.W.M.F} {R B : ℝ} (hy : h.IsRat y R B) (g : RenamingGroup) : h.IsRat (g • y) R B := by
  rw [EquivariantModel.smul_eq_actOn]
  exact hy.modularAction g

theorem adjusted_d_smul_of_fixed (ν : h.LocalPointData) (t : Place2 L → h.W.M.F) (ht : ∀ p ∈ ν.supp, ν.n p = (h.stageFactor p).nu2 (t p))
    (g : RenamingGroup) (hg : ∀ p ∈ ν.supp, g • t p = t p) {y : h.W.M.F} (hy : h.isFiniteBasic y) :
    h.adjustedD ν (g • y) = h.adjustedD ν y := by
  have hs : ∑ p ∈ ν.supp, h.logPrimeWeight p * (h.stageFactor p).b (g • y) (ν.n p) =
      ∑ p ∈ ν.supp, h.logPrimeWeight p * (h.stageFactor p).b y (ν.n p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have key : (h.localAction p).actOnChains g ((h.stageFactor p).nu2 (t p)) = (h.stageFactor p).nu2 (t p) := by
      rw [← LocalExpansionData.nu_action, ← EquivariantModel.smul_eq_actOn, hg p hp]
    have hb : (h.stageFactor p).b (g • y) (ν.n p) = (h.stageFactor p).b y (ν.n p) := by
      rw [ht p hp, EquivariantModel.smul_eq_actOn]
      conv_lhs => rw [← key]
      exact LocalExpansionData.pairing_action_invariant h p g y _
    rw [hb]
  have hh : h.negativeDegreeIntegral (g • y) = h.negativeDegreeIntegral y := by
    rw [EquivariantModel.smul_eq_actOn]
    exact h.toExt.height_modularAction g hy
  unfold LocalExpansionData.adjustedD
  rw [hh, hs]

end ZeroEstimates.Field.Quantitative2.admissibleDefect
