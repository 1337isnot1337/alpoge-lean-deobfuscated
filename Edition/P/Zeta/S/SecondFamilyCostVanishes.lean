/- Reading edition
Shows that for a normalized second data family at an adapted kernel point, the square-root
pairing cost term of the rescaled generic fiber is exactly zero.
-/

module

public import P.Auxiliary.G.GenericFiberFrobeniusScaling

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.MassBound

open AuxiliaryTheory AuxiliaryTheory.LocalModels MetricCone

theorem pairing_discriminant_term_zero {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (hM : M.mass2 = 1) {k' : ℕ} (D' : LocalModels.Data2 M k')
    (hk' : 2 ≤ k') {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D'.IsAdapted (kernelVector g)) :
    √(norm2 (((k' : NNReal))⁻¹ • D'.supportFiltration.eval2 (kernelVector g)) ^ 2 + D'.supportFiltration.genericInner D'.supportFiltration / (k' : ℝ) ^ 2 -
        2 * D'.supportFiltration.localPairing g (((k' : NNReal))⁻¹ • D'.supportFiltration.eval2 (kernelVector g)) / (k' : ℝ)) = 0 := by
  have hkPos : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hp : kernelVector g ≠ 0 := by
    intro h
    apply hg
    simp only [kernelVector, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2]
    ring
  have h1 := LocalModels.degree_div_le_eval D' hk' hg hoff (k' : NNReal) (by simp) (by positivity) D'.supportFiltration
  have h3 : D'.supportFiltration.genericInner D'.supportFiltration = norm2 (D'.supportFiltration.eval2 (kernelVector g)) ^ 2 := SaturatedFiltration.generic_self_eq_fiber_norm_sq D'.supportFiltration hp
  have h2 : norm2 (((k' : NNReal))⁻¹ • D'.supportFiltration.eval2 (kernelVector g)) =
      (k' : ℝ)⁻¹ * norm2 (D'.supportFiltration.eval2 (kernelVector g)) := by
    rw [normOf_smul]
    simp
  rw [Real.sqrt_eq_zero']
  rw [h2]
  rw [h3] at h1 ⊢
  simp only [NNReal.coe_natCast] at h1
  set N := norm2 (D'.supportFiltration.eval2 (kernelVector g))
  set C := D'.supportFiltration.localPairing g (((k' : NNReal))⁻¹ • D'.supportFiltration.eval2 (kernelVector g))
  have h4 : N ^ 2 / (k' : ℝ) ^ 2 ≤ C / k' := by
    rw [show N ^ 2 / (k' : ℝ) ^ 2 = N ^ 2 / k' / k' by ring]
    exact div_le_div_of_nonneg_right h1 hkPos.le
  have h5 : ((k' : ℝ)⁻¹ * N) ^ 2 = N ^ 2 / (k' : ℝ) ^ 2 := by
    field_simp
  rw [h5]
  have : 2 * C / k' = 2 * (C / k') := by ring
  rw [this]
  linarith

end ZetaTheory.Probabilistic.MassBound
