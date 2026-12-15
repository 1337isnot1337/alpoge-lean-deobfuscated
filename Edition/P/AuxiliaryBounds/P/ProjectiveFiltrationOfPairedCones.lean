/- Reading edition
Computes Gram values, squared norms, local pairings and degree of the projective
filtration built from paired cones of layered prefix profiles, using elementary
inequalities about reciprocal cardinalities.
-/

module
public import P.AuxiliaryBounds.C.ConeWindowAveraging
public import P.AuxiliaryBounds.C.ConeFibreInterpolationInequalities
public import P.AuxiliaryBounds.S.StepProfilesOnIndicatorWeights
public import P.Auxiliary.M.MetricConeGramBasics

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.StepProfiles
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {N : Finset (OnePoint (ZMod p))}

theorem inv_card_mul_card (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ * N.card = 1 :=
  inv_mul_cancel₀ (by exact_mod_cast (show N.card ≠ 0 by omega))

theorem inv_card_le_one (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ≥0) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  calc (N.card : ℝ≥0)⁻¹ = (N.card : ℝ≥0)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
    _ = 1 := inv_card_mul_card hk

theorem inv_card_le_one_sub (hk : 3 ≤ N.card) : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h3 : (3 : ℝ≥0) ≤ N.card := by exact_mod_cast hk
  have h : (N.card : ℝ≥0)⁻¹ * 3 ≤ 1 := by
    calc (N.card : ℝ≥0)⁻¹ * 3 ≤ (N.card : ℝ≥0)⁻¹ * N.card := by gcongr
      _ = 1 := inv_card_mul_card hk
  apply le_tsub_of_add_le_right
  calc (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ (N.card : ℝ≥0)⁻¹ * 3 := by
        rw [mul_comm, show (3 : ℝ≥0) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
        exact le_add_of_nonneg_right zero_le'
    _ ≤ 1 := h

theorem two_step_indicator_mono {m : ℕ} {f g : ℕ → ℝ → ℝ≥0} {x₀ x₁ y₀ y₁ : ℝ≥0}
    (hf : ∀ i, f i = (if i < m then x₀ else if i = m then x₁ else 0 : ℝ≥0) • indicatorWeight U)
    (hg : ∀ i, g i = (if i < m then y₀ else if i = m then y₁ else 0 : ℝ≥0) • indicatorWeight U) (h₀ : x₀ ≤ y₀) (h₁ : x₁ ≤ y₁) :
    ∀ i μ, f i μ ≤ g i μ := by
  intro i μ
  rw [hf, hg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  split_ifs
  · exact h₀
  · exact h₁
  · exact le_rfl

variable {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n m : ℕ} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem gram_pairedCone_layer_eq (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    pairing2 (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v)
             (pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) =
      (2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  have hkAux4 := inv_card_le_one hk
  have hb := isDecreasingProfile_step hU hUI hm 1 le_rfl (prefixProfile_succ_apply (U := U) m)
  have he := isDecreasingProfile_step hU hUI hm 0 (zero_le') (prefixProfile_apply (U := U) m)
  have hB := isDecreasingProfile_step hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (complementaryLayerProfile_apply (U := U) m _)
  have hRenamed := isDecreasingProfile_step hU hUI hm (N.card : ℝ≥0)⁻¹ hkAux4 (partialLayerProfile_apply (U := U) m _)
  have h1 := two_step_indicator_mono (prefixProfile_apply (U := U) m) (prefixProfile_succ_apply (U := U) m) le_rfl (zero_le')
  have h2 := two_step_indicator_mono (partialLayerProfile_apply (U := U) m (N.card : ℝ≥0)⁻¹) (complementaryLayerProfile_apply (U := U) m _) le_rfl (inv_card_le_one_sub hk)
  rw [gram_projectiveForm_same S hb hB he hRenamed (fun i μ _ => h1 i μ) (fun i μ _ => h2 i μ) hE,
    blockGram_smul_smul hUI n _ _ (prefixProfile_succ_apply m) (complementaryLayerProfile_apply m _), blockGram_smul_smul hUI n _ _ (prefixProfile_apply m) (partialLayerProfile_apply m _),
    sum_range_step_mul hm, sum_range_step_mul hm, NNReal.coe_sub hkAux4]
  push_cast
  ring

theorem norm_sq_partial_cone_eq (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm2 (pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 =
      (2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * weightInner p (indicatorWeight U) (indicatorWeight U) := by
  have hkAux4 := inv_card_le_one hk
  have hB := isDecreasingProfile_step hU hUI hm (1 - (N.card : ℝ≥0)⁻¹) tsub_le_self (complementaryLayerProfile_apply (U := U) m _)
  have hRenamed := isDecreasingProfile_step hU hUI hm (N.card : ℝ≥0)⁻¹ hkAux4 (partialLayerProfile_apply (U := U) m _)
  have h2 := two_step_indicator_mono (partialLayerProfile_apply (U := U) m (N.card : ℝ≥0)⁻¹) (complementaryLayerProfile_apply (U := U) m _) le_rfl (inv_card_le_one_sub hk)
  rw [← inner_self, gram_projectiveForm_same S hB hB hRenamed hRenamed (fun i μ _ => h2 i μ) (fun i μ _ => h2 i μ) hE,
    blockGram_smul_smul hUI n _ _ (complementaryLayerProfile_apply m _) (complementaryLayerProfile_apply m _), blockGram_smul_smul hUI n _ _ (partialLayerProfile_apply m _) (partialLayerProfile_apply m _),
    sum_range_step_mul hm, sum_range_step_mul hm, NNReal.coe_sub hkAux4]
  push_cast
  ring

theorem genericFiber_projFiltration_eq (hW : StandardWindowConventions) (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    (hEval6 N fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v).eval2 (embed2 (K := PrimeFieldClosure p) p v) = (N.card : ℝ≥0) • pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v := by
  rw [filtration_generic_fiber_eq, cone_sum_window_eq_scaled S hW hU hUI hm hk hE v]

theorem norm_sq_projFiltration_eq (hW : StandardWindowConventions) (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : Uniform2 (pair2 E₁ E₂)) :
    norm2 (hEval6 N fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) ^ 2 = (N.card : ℝ) ^ 2 *
      ((2 * m + 1 - 2 * (N.card : ℝ)⁻¹ + 2 * (N.card : ℝ)⁻¹ ^ 2) * weightInner p (indicatorWeight U) (indicatorWeight U)) := by
  rw [← ProjectiveFiltration.normFromZero_genericFiber _ (embed2 (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p))), genericFiber_projFiltration_eq S hW hU hUI hm hk hE,
    normOf_smul, mul_pow, norm_sq_partial_cone_eq S hU hUI hm hk hE]
  push_cast
  ring

theorem localPairing_projFiltration_eq (hW : StandardWindowConventions) (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) (hEval6 N fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) ≤
      (N.card : ℝ) * ((2 * m + 1 - (N.card : ℝ)⁻¹) * weightInner p (indicatorWeight U) (indicatorWeight U)) := by
  refine (ProjectiveFiltration.local_pairing_le_fiber_gram _ _ _).trans (le_of_eq ?_)
  rw [genericFiber_projFiltration_eq S hW hU hUI hm hk hE, inner_smul_right2, gram_pairedCone_layer_eq S hU hUI hm hk hE]
  push_cast
  ring

theorem degree_projFiltration_eq_sum :
    (hEval6 N fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v).degree4 = ∑ v ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) (hEval6 N fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) - norm2 (hEval6 N fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v) ^ 2 := by
  have h := (projective_filtration_supporting N fun v => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂ v).eq
  unfold ProjectiveFiltration.filtrationScore at h
  rw [Finset.sum_map] at h
  simp only [ImportedGap.invFun_projective_embedding] at h
  linarith

end ZeroEstimates.Cone.StepProfiles
