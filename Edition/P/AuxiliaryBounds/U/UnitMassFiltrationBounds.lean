/- Reading edition
Under a unit mass hypothesis, proves truncated normalization of rescaled steps moves by at
most one, generic fiber norms agree across nonzero points, and are bounded by the total
radius.
-/

module
public import P.AuxiliaryBounds.F.FiltrationCenteringAndStepBounds
public import P.AuxiliaryBounds.C.CenteredIntegerStepNormBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : FiniteRankModel.{0} 𝔽}

theorem dist_normalizeTrunc_le_one (hM : M.mass2 = 1) {h : M.F} {degree2 R₀ k : ℕ} (hk : 1 ≤ k) (hh : IsIntegerStep h degree2)
    (hRadiusLe12 : degree2 ≤ k * R₀) : dist (normalizeTrunc (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
  have hm : mass2 (M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact hM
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
      have : ((R₀ : ℝ) + 1) < a := by have h2' := h2; push Not at h2'; push_cast at h2'; linarith
      nlinarith
  unfold normalizeTrunc
  rw [hTruncateInvKSmul, dist_comm]
  refine (Filtration2.dist_discretize_le one_pos _).trans ?_
  rw [hm]
  simp

theorem norm_centered_generic_fiber_eq (hM : M.mass2 = 1) {k : ℕ} (D : Data2 M k) {p p' : 𝔽 × 𝔽} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm2 (D.supportFiltration.eval2 p).center2 = norm2 (D.supportFiltration.eval2 p').center2 := by
  have hm : mass2 (M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact hM
  have h1 := Filtration2.normOf_truncation_sq hm (D.supportFiltration.eval2 p)
  have h2 := Filtration2.normOf_truncation_sq hm (D.supportFiltration.eval2 p')
  rw [D.supportFiltration.norm_genericFiber_eq_sqrt_pairing hp, D.supportFiltration_degree_eq_sum hp] at h1
  rw [D.supportFiltration.norm_genericFiber_eq_sqrt_pairing hp', D.supportFiltration_degree_eq_sum hp'] at h2
  exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 (h1.trans h2.symm)

theorem norm_centered_genericFiber_le (hM : M.mass2 = 1) {k : ℕ} (D : Data2 M k) {p : 𝔽 × 𝔽} (hp : p ≠ 0) :
    norm2 (D.supportFiltration.eval2 p).center2 ≤ D.degree2 :=
  norm_centered_le_of_integer_step hM (D.supportFiltration_eval_boundedBy hp)

theorem totalRadius_le_mul {k : ℕ} (D : Data2 M k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) : D.degree2 ≤ k * R₀ := by
  unfold Data2.degree2
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
    _ = k * R₀ := by simp

end ZeroEstimates.Field
