/- Reading edition
Constructs maps into independent submodule families of total mass one that make two scaled
atomless degree-zero filtrations small while controlling matrix evaluation bounds.
-/

module

public import P.Auxiliary.G.GluingFiltrationsAlongChains

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u
open SubmoduleModel SubmoduleModel.Sub MetricCone

namespace FiniteRankModel
section Classes
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {𝒲 secondSubmoduleFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def StepsIn (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

theorem StepsIn.topPath (c : SubmoduleModel.Closed2 𝒲) : StepsIn 𝒲 0 := fun a => by
  rw [Filtration2.zero_step]
  split_ifs
  exacts [c.top_mem2 Unit, c.bot Unit]
theorem StepsIn.smul (c : SubmoduleModel.Closed2 𝒲) {y : M.F} (hy : StepsIn 𝒲 y) (t : ℝ≥0) : StepsIn 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.zero_smul2]; exact StepsIn.topPath c
  · exact fun a => Filtration2.smul_step_of_ne_zero ht y a ▸ hy _
theorem StepsIn.shift2 (C : M.DescendingFlag) (c : Fin C.n → ℝ) {y : M.F} (hy : StepsIn 𝒲 y) :
    StepsIn (C.gradedFamilies 𝒲) (C.shift2 c y) := fun _ => ⟨_, fun _ => hy _, rfl⟩
theorem StepsIn.gradedFiltration (C : M.DescendingFlag) {y : M.F} (hy : StepsIn 𝒲 y) : StepsIn (C.gradedImages 𝒲) (C.gradedFiltration y) :=
  fun _ => ⟨_, hy _, rfl⟩

def DescendingFlag.UsesStepsOf (C : M.DescendingFlag) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem DescendingFlag.UsesStepsOf.mem_hom_iff_intertwines {C : M.DescendingFlag} {z : M.F} (hC : C.UsesStepsOf z) (c : SubmoduleModel.Closed2 𝒲) (hz : StepsIn 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.top_mem2 Unit, c.bot Unit, hz a]
theorem exists_step_chain_small_transform (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.DescendingFlag) (c : Fin C.n → ℝ), C.UsesStepsOf T ∧ norm2 (C.shift2 c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hc⟩ := exists_chain_shiftedGlue_norm_le (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hc⟩
  rcases hC j with e | e | ⟨a, e⟩
  exacts [.inl e, .inr (.inl e), by
    rcases eq_or_ne ϱ 0 with rfl | h
    · rw [e, MetricCone.zero_smul2, Filtration2.zero_step]
      split_ifs <;> simp
    · exact .inr (.inr ⟨_, e.trans (Filtration2.smul_step_of_ne_zero h T a)⟩)]

variable (h : M.Indep 𝒲 secondSubmoduleFamily) (c : SubmoduleModel.Closed2 𝒲) (c' : SubmoduleModel.Closed2 secondSubmoduleFamily)
include h c c'
theorem Indep.box_assoc_of_compatible {x y z : M.F} (hx : StepsIn 𝒲 x) (hy : StepsIn 𝒲 y) (hz : StepsIn secondSubmoduleFamily z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine Filtration2.box_assoc_of_inf_sup_distrib fun s a t => ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    have mem : (s.sup fun b => x.step b ⊓ y.step (a - b)) ∈ 𝒲 Unit :=
      Finset.sup_induction (c.bot Unit) c.sup fun _ _ => c.inf _ (hx _) _ (hy _)
    have e := h.sup_inf_pow_distrib c c' (c.inf _ (hx b) _ (hy (a - b))) mem (hz t)
    rw [pow_unit] at e
    rw [Finset.sup_cons, Finset.sup_cons, e]
    exact sup_le_sup_left ih _

variable {C : M.DescendingFlag} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem DescendingFlag.transform_box_of_indep (l : Fin C.n → ℝ) {y z : M.F} (hy : StepsIn 𝒲 y) (hz : StepsIn secondSubmoduleFamily z) :
    C.shift2 l (y ⊞₂ z) = C.shift2 l y ⊞₂ C.gradedFiltration z := by
  rw [← C.zero_eq_flag_filtration, C.shiftedGlue_add_of_inf_le l 0 fun j a b => DescendingFlag.inf_leading_le_leading_inf h c c' hC j (hy a) (hz b), add_zero]
theorem DescendingFlag.induced_map_box_of_indep {y z : M.F} (hy : StepsIn secondSubmoduleFamily y) (hz : StepsIn secondSubmoduleFamily z) :
    C.gradedFiltration (y ⊞₂ z) = C.gradedFiltration y ⊞₂ C.gradedFiltration z := by
  refine (Filtration2.box_eq_of_step_and_firstMoment_le (fun a b => ?_) (by simp only [C.degree_embed, Filtration2.degree_box, le_refl])).symm
  rw [C.step_embed, C.step_embed, C.step_embed, ← DescendingFlag.gradedMap_inf h c c' hC (hy a) (hz b)]
  exact (C.gradedMap Unit).monotone (Filtration2.inf_step_le_box_step_add y z a b)
end Classes

section Degree
variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.mass2 = 1) (hWitness : HasStandardBasisColumns v) (C : M.DescendingFlag) (l : Fin C.n → ℝ)
include hm

theorem DescendingFlag.abs_offset_le_transform_norm {V : M.F} (hV : V.mean2 = 0) : |C.importedProjectiveLevelBound l| ≤ norm2 (C.shift2 l V) := by
  have := Filtration2.abs_firstMoment_le_norm_of_mass_one (L := C.inducedMap.Sub Unit) (C.graded_mass_eq.trans hm) (C.shift2 l V)
  rwa [C.degree_shiftedGlue, hV, zero_sub, abs_neg] at this

include hWitness
theorem DescendingFlag.matrix_value_transform_eq_sub (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v (fun i => C.shift2 l (y i)) β = integratedStepDimension v (fun i => C.gradedFiltration (y i)) β - Fintype.card ρ * C.importedProjectiveLevelBound l := by
  have h₁ := profileIntegral_add_left_le (C.graded_mass_eq.trans hm) hWitness (C.shift2 l 0) (fun i => C.shift2 0 (y i)) β
  have h₂ := profileIntegral_add_left_le (C.graded_mass_eq.trans hm) hWitness (C.shift2 (-l) 0) (fun i => C.shift2 l (y i)) β
  have e : C.importedProjectiveLevelBound (-l) = -C.importedProjectiveLevelBound l := by simp [DescendingFlag.importedProjectiveLevelBound]
  simp only [C.shiftedGlue_zero_add, add_zero, neg_add_cancel, C.degree_shiftedGlue, Filtration2.first_moment_eq_zero2, e] at h₁ h₂
  simp only [C.zero_eq_flag_filtration] at h₁ h₂
  linarith

variable {η : ℝ} (hη : |C.importedProjectiveLevelBound l| ≤ η)
include hη
theorem DescendingFlag.matrix_value_transform_le (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v (fun i => C.shift2 l (y i)) β ≤ integratedStepDimension v y β + Fintype.card ρ * η := by
  have h₁ : integratedStepDimension v (fun i => C.gradedFiltration (y i)) β ≤ integratedStepDimension v y β := profileIntegral_toFiltration_le hm hWitness C.gradedTransformation y β
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.matrix_value_transform_eq_sub hm hWitness]
  linarith
theorem DescendingFlag.matrix_value_transform_lower_bound {T : M.F} (hT : T.mean2 = 0) (hAtom : ∀ a, T.extendedGroupLaw {a} = 0) (hC : C.UsesStepsOf T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ integratedStepDimension v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ integratedStepDimension v (fun i => C.shift2 l (y i)) β := by
  have h₁ : L ≤ integratedStepDimension v (fun i => C.gradedFiltration (y i)) β := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨τ, hτ⟩ := (eventually_scaled_le_graded hm hWitness hT hAtom C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.matrix_value_transform_eq_sub hm hWitness]
  linarith
end Degree

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {𝒲 secondSubmoduleFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure IndependentTransfer (𝒲 secondSubmoduleFamily : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : FiniteRankModel.{u} K
  mass : N.mass2 = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  hMem3 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : SubmoduleModel.Closed2 𝒱
  closed' : SubmoduleModel.Closed2 hMem3
  indep : N.Indep 𝒱 hMem3
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, StepsIn 𝒲 y → StepsIn 𝒱 (G y)
  steps' : ∀ y, StepsIn secondSubmoduleFamily y → StepsIn hMem3 (G' y)
  small : norm2 (G (ϱ • T)) ≤ η
  exists_uniform_valuation_bound : norm2 (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, HasStandardBasisColumns v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepsIn 𝒲 (y i)) → (∀ i, StepsIn secondSubmoduleFamily (y' i)) →
      integratedStepDimension v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ integratedStepDimension v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, HasStandardBasisColumns v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepsIn 𝒲 (y i)) → (∀ i, StepsIn secondSubmoduleFamily (y' i)) →
      (∀ (σ : ℝ≥0) i, StepsIn secondSubmoduleFamily (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ integratedStepDimension v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ integratedStepDimension v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem nonempty_independentTransfer (hm : M.mass2 = 1) (h : M.Indep 𝒲 secondSubmoduleFamily) (c : SubmoduleModel.Closed2 𝒲) (c' : SubmoduleModel.Closed2 secondSubmoduleFamily) {T T' : M.F}
    (hT : StepsIn 𝒲 T) (hT' : StepsIn secondSubmoduleFamily T') (m₀ : T.mean2 = 0) (m₀' : T'.mean2 = 0) (hAtom : ∀ a, T.extendedGroupLaw {a} = 0)
    (na' : ∀ a, T'.extendedGroupLaw {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (IndependentTransfer 𝒲 secondSubmoduleFamily T T' ϱ η) := by
  obtain ⟨C, l, hC, hl⟩ := exists_step_chain_small_transform T ϱ hη
  obtain ⟨C', l', hC', hl'⟩ := exists_step_chain_small_transform (C.gradedFiltration T') ϱ hη
  have hTransformAtC := hC.mem_hom_iff_intertwines c hT
  have hm₁ := C.graded_mass_eq.trans hm
  have h₁ : C.inducedMap.Indep (C.gradedImages secondSubmoduleFamily) (C.gradedFamilies 𝒲) := Indep.symm (DescendingFlag.indep_gradedFamilies_gradedImages h c hTransformAtC)
  have c₁ := DescendingFlag.closed_gradedFamilies c hTransformAtC
  have c₁' := DescendingFlag.closed_gradedImages h c c' hTransformAtC
  have hTransformAtCPrime := hC'.mem_hom_iff_intertwines c₁' (hT'.gradedFiltration C)
  have hAbsLevelLeEta : |C.importedProjectiveLevelBound l| ≤ η := (C.abs_offset_le_transform_norm hm l (by rw [Filtration2.degree_smul, m₀, mul_zero])).trans hl
  have hAbsLevelPrimeLeEta : |C'.importedProjectiveLevelBound l'| ≤ η :=
    (C'.abs_offset_le_transform_norm hm₁ l' (by rw [Filtration2.degree_smul, C.degree_embed, m₀', mul_zero])).trans hl'
  have split : ∀ {y y' : M.F}, StepsIn 𝒲 y → StepsIn secondSubmoduleFamily y' →
      C'.gradedFiltration (C.shift2 l y) ⊞₂ C'.shift2 l' (C.gradedFiltration y') = C'.shift2 l' (C.shift2 l (y ⊞₂ y')) := fun hy hy' => by
    rw [DescendingFlag.transform_box_of_indep h c c' hTransformAtC l hy hy', box_comm (C.shift2 l _),
      DescendingFlag.transform_box_of_indep h₁ c₁' c₁ hTransformAtCPrime l' (hy'.gradedFiltration C) (hy.shift2 C l), box_comm]
  refine ⟨{
    N := C'.inducedMap
    mass := C'.graded_mass_eq.trans hm₁
    𝒱 := C'.gradedImages (C.gradedFamilies 𝒲)
    hMem3 := C'.gradedFamilies (C.gradedImages secondSubmoduleFamily)
    closed := DescendingFlag.closed_gradedImages h₁ c₁' c₁ hTransformAtCPrime
    closed' := DescendingFlag.closed_gradedFamilies c₁' hTransformAtCPrime
    indep := Indep.symm (DescendingFlag.indep_gradedFamilies_gradedImages h₁ c₁' hTransformAtCPrime)
    G y := C'.gradedFiltration (C.shift2 l y)
    G' y := C'.shift2 l' (C.gradedFiltration y)
    steps y hy := (hy.shift2 C l).gradedFiltration C'
    steps' y hy := (hy.gradedFiltration C).shift2 C' l'
    small := (C'.norm_embed _).trans_le hl
    exists_uniform_valuation_bound := by rwa [C.embed_smul]
    upper := fun hWitness y y' β hy hy' => ?_
    lower := fun hWitness y y' β hy hy' hs L hL => ?_ }⟩
  · simp only [fun i => split (hy i) (hy' i)]
    linarith [C'.matrix_value_transform_le hm₁ hWitness l' hAbsLevelPrimeLeEta (fun i => C.shift2 l (y i ⊞₂ y' i)) β,
      C.matrix_value_transform_le hm hWitness l hAbsLevelLeEta (fun i => y i ⊞₂ y' i) β]
  · simp only [fun i => split (hy i) (hy' i)]
    rw [two_mul, ← sub_sub]
    refine C'.matrix_value_transform_lower_bound hm₁ hWitness l' hAbsLevelPrimeLeEta ((C.degree_embed T').trans m₀') (fun a => by rw [C.embed_extendedGroupLaw, na']) hC' _ β
      fun σ => ?_
    have e : ∀ i, σ • C.gradedFiltration T' ⊞₂ C.shift2 l (y i ⊞₂ y' i) = C.shift2 l (y i ⊞₂ (σ • T' ⊞₂ y' i)) := fun i => by
      rw [DescendingFlag.transform_box_of_indep h c c' hTransformAtC l (hy i) (hy' i), DescendingFlag.transform_box_of_indep h c c' hTransformAtC l (hy i) (hs σ i),
        DescendingFlag.induced_map_box_of_indep h c c' hTransformAtC (hT'.smul c' σ) (hy' i), C.embed_smul, box_comm (C.shift2 l _),
        box_comm (C.shift2 l _),
        h₁.box_assoc_of_compatible c₁' c₁ ((hT'.gradedFiltration C).smul c₁' σ) ((hy' i).gradedFiltration C) ((hy i).shift2 C l)]
    simp only [e]
    refine C.matrix_value_transform_lower_bound hm hWitness l hAbsLevelLeEta m₀ hAtom hC _ β fun τ => ?_
    simp only [fun i => (h.box_assoc_of_compatible c c' (hT.smul c τ) (hy i) (hs σ i)).symm]
    exact hL τ σ

end FiniteRankModel
end AuxiliaryTheory
