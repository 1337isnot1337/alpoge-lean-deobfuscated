/- Reading edition
Rewrites the Gram defect `gramDefect` at any nonzero point `p` using pairings of shifted
node filtrations with the shifted generic fiber, minus a shifted fiber norm term, plus
half the sum of squared node norms.
-/

module

public import P.Zeta.U.UniformRadiusIntegralNodeData
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.S.SaturatedFiltrationLocalPairing

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace UniformNodeData

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem balance_term_eq_shifted {p : ℚ × ℚ} (hp : p ≠ 0) :
    F.gramDefect = (1 - 1 / (k : ℝ)) * ∑ v, pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2) -
      (1 - 1 / (2 * k : ℝ)) * norm2 ((F.E.supportFiltration.eval2 p).translate2 F.E.degree2) ^ 2 + 1 / 2 * ∑ v, norm2 (F.nodeFiltrationAtRadius v) ^ 2 := by
  have hk : (k : ℝ) ≠ 0 := by
    have := F.two_le
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    exact this.ne'
  have hTotalRadiusEq : (F.E.degree2 : ℝ) = k * F.radius8 := by
    have h : F.E.degree2 = ∑ v, F.E.R v := rfl
    rw [h]
    simp [F.radius_eq]
  have hFiberMeanEq : ∀ v, (F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).mean2 = ∑ v, (F.E.z v).mean2 :=
    fun v => F.E.supportFiltration_degree_eq_sum (by simp)
  have hmp : (F.E.supportFiltration.eval2 p).mean2 = ∑ v, (F.E.z v).mean2 := F.E.supportFiltration_degree_eq_sum hp
  have hShiftNormSq : ∀ (x : A.M.F) (c : ℝ),
      norm2 (x.translate2 c) ^ 2 = norm2 x ^ 2 + 2 * c * x.mean2 + c ^ 2 * AuxiliaryTheory.mass2 (A.M.Sub Unit) := by
    intro x c
    rw [← inner_self, Filtration2.inner_translate_left, Filtration2.inner_translate_right, Filtration2.degree_translate, inner_self]
    ring
  have hSelfEqFiberNormSq : F.E.supportFiltration.genericInner F.E.supportFiltration = norm2 (F.E.supportFiltration.eval2 p) ^ 2 := LocalModels.SaturatedFiltration.generic_self_eq_fiber_norm_sq _ hp
  have h1 : ∑ v, pairing2 (F.nodeFiltrationAtRadius v) ((F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)).translate2 F.E.degree2) =
      ∑ v, pairing2 (F.E.z v) (F.E.supportFiltration.eval2 ((F.node v : ℚ), 1)) + (F.E.degree2 : ℝ) * ∑ v, (F.E.z v).mean2 +
        k * (F.radius8 * (∑ v, (F.E.z v).mean2 + F.E.degree2 * AuxiliaryTheory.mass2 (A.M.Sub Unit))) := by
    simp only [nodeFiltrationAtRadius, Filtration2.inner_translate_left, Filtration2.inner_translate_right, Filtration2.degree_translate, hFiberMeanEq,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h2 : ∑ v, norm2 (F.nodeFiltrationAtRadius v) ^ 2 = ∑ v, norm2 (F.E.z v) ^ 2 + 2 * F.radius8 * ∑ v, (F.E.z v).mean2 +
      k * ((F.radius8 : ℝ) ^ 2 * AuxiliaryTheory.mass2 (A.M.Sub Unit)) := by
    simp only [nodeFiltrationAtRadius, hShiftNormSq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h3 := hShiftNormSq (F.E.supportFiltration.eval2 p) F.E.degree2
  rw [hmp] at h3
  rw [h1, h2, h3, gramDefect, hSelfEqFiberNormSq, hTotalRadiusEq]
  field_simp
  ring

end UniformNodeData

end ZetaTheory.Probabilistic
