/- Reading edition
Proves centering commutes with positive scaling, truncated normalization moves rescaled
integer steps by at most one, generic fiber norms are uniform and bounded, and saturated
families have growth rate at most one.
-/

module

public import P.AuxiliaryBounds.F.FrobeniusDefectShiftSums
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.G.GenericFiberLimitsAndJetPairings
public import P.Auxiliary.S.SymmetricPowerGenericFiber

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

theorem centered_smul {L : Type*} [CompleteValuedLattice L] {t : ℝ≥0} (ht : t ≠ 0) (x : Filtration2 L) : (t • x).center2 = t • x.center2 := by
  apply Filtration2.ext
  funext a
  simp only [Filtration2.center2, Filtration2.step_translate, Filtration2.smul_step_of_ne_zero ht, Filtration2.degree_smul]
  congr 1
  field_simp

variable {A : ArithmeticModel}

theorem dist_normalizeTrunc_le_one {h : A.M.F} {degree2 R₀ k : ℕ} (hk : 1 ≤ k) (hh : IsIntegerStep h degree2) (hRadiusLe12 : degree2 ≤ k * R₀) :
    dist (normalizeTrunc (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
  have hInvKNeZero : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (show k ≠ 0 by omega))
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hCastLeKR : (degree2 : ℝ) ≤ k * R₀ := by exact_mod_cast hRadiusLe12
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hTruncateInvKSmul : ((k : ℝ≥0)⁻¹ • h).truncate2 ((R₀ + 1 : ℕ) : ℝ≥0) = (k : ℝ≥0)⁻¹ • h := by
    apply Filtration2.ext
    funext a
    rw [Filtration2.step_truncate]
    have hs : ((k : ℝ≥0)⁻¹ • h).step a = h.step (a * k) := by
      rw [Filtration2.smul_step_of_ne_zero hInvKNeZero]
      congr 1
      simp [div_eq_mul_inv]
    split_ifs with h1 h2
    · rw [hs]
      refine (top_le_iff.1 ?_).symm
      rw [← hh.2.1]
      apply h.anti
      have : a ≤ -((R₀ : ℝ) + 1) := by have hCastBound := h1; push_cast at hCastBound; linarith
      nlinarith
    · rfl
    · rw [hs]
      refine (le_bot_iff.1 ?_).symm
      rw [← hh.2.2]
      apply h.anti
      have : ((R₀ : ℝ) + 1) < a := by have h2' := h2; push_neg at h2'; push_cast at h2'; linarith
      nlinarith
  unfold normalizeTrunc
  rw [hTruncateInvKSmul, dist_comm]
  refine (Filtration2.dist_discretize_le one_pos _).trans ?_
  rw [PrimeCoordinates.mass_sub_eq_one A]
  simp

theorem norm_centered_generic_fiber_eq {k : ℕ} (D : Data2 A.M k) {p p' : ℚ × ℚ} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm2 (D.supportFiltration.eval2 p).center2 = norm2 (D.supportFiltration.eval2 p').center2 := by
  have hm : mass2 (A.M.Sub Unit) = 1 := PrimeCoordinates.mass_sub_eq_one A
  have h1 := Filtration2.normOf_truncation_sq hm (D.supportFiltration.eval2 p)
  have h2 := Filtration2.normOf_truncation_sq hm (D.supportFiltration.eval2 p')
  rw [D.supportFiltration.norm_genericFiber_eq_sqrt_pairing hp, D.supportFiltration_degree_eq_sum hp] at h1
  rw [D.supportFiltration.norm_genericFiber_eq_sqrt_pairing hp', D.supportFiltration_degree_eq_sum hp'] at h2
  exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 (h1.trans h2.symm)

theorem norm_centered_genericFiber_le {k : ℕ} (D : Data2 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) : norm2 (D.supportFiltration.eval2 p).center2 ≤ D.degree2 :=
  IntegralEvaluation.norm_truncation_le (D.supportFiltration_eval_boundedBy hp)

theorem totalRadius_le_mul {k : ℕ} (D : Data2 A.M k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) : D.degree2 ≤ k * R₀ := by
  unfold Data2.degree2
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
    _ = k * R₀ := by simp

theorem step_eq_top_of_le_neg3 {k : ℕ} (D : Data2 A.M k) {a : ℝ} (ha : a ≤ -(D.degree2 : ℝ)) : D.supportFiltration.step a = SaturatedFamily.const ⊤ := by
  show D.generatedFamily (D.stepIndex a) = SaturatedFamily.const ⊤
  have hc : ⌈a⌉ ≤ -(D.degree2 : ℤ) := Int.ceil_le.2 (by exact_mod_cast ha)
  have hi : 2 * D.degree2 < D.stepIndex a := by unfold Data2.stepIndex; omega
  apply SaturatedFamily.ext
  funext e'
  rw [SaturatedFamily.const_top_apply]
  exact D.saturatedFamily_eq_top_of_large hi e'

theorem step_eq_bot_of_lt {k : ℕ} (D : Data2 A.M k) {a : ℝ} (ha : (D.degree2 : ℝ) < a) : D.supportFiltration.step a = SaturatedFamily.const ⊥ := by
  show D.generatedFamily (D.stepIndex a) = SaturatedFamily.const ⊥
  have hc : (D.degree2 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have hi : D.stepIndex a = 0 := by unfold Data2.stepIndex; omega
  rw [hi]
  apply SaturatedFamily.ext
  funext e'
  rw [SaturatedFamily.const_bot_apply]
  exact D.saturatedFamily_zero_eq_bot e'

theorem growthRate_le_one (𝔟 : SaturatedFamily A.M) : 𝔟.growthRate ≤ 1 := by
  rw [← 𝔟.dim_eval_eq_growthRate (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc FiniteRankModel.size2 (𝔟.eval2 (1, 0)) ≤ FiniteRankModel.size2 (⊤ : A.M.Sub Unit) := FiniteRankModel.dim_strictMono.monotone le_top
    _ = 1 := by rw [FiniteRankModel.dim_top, A.mass]; simp

end ZeroEstimates
