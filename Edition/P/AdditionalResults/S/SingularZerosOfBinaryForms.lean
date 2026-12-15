/- Reading edition
Studies singular zeros of binary forms over algebraic numbers, showing linear forms have
none, products are singular exactly under expected conditions, and scaling by constants
preserves singularity.
-/

import P.AdditionalResults.U.UltraproductCurveChainReduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.TraceForms.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 SpecializationProperty)
open scoped Classical
open Projectivization (mk)
def ratio_scalar_descends (t : Fin 2 → Qbar) : ArithmeticCompatibleForms Qbar 1 := C (t 1) * X 0 - C (t 0) * X 1
theorem line_isHomogeneous (t) : (ratio_scalar_descends t).IsHomogeneous 1 := ((isHomogeneous_X _ _).C_mul _).sub ((isHomogeneous_X _ _).C_mul _)
theorem eval_line_eq_zero_iff {t u : Fin 2 → Qbar} (h : t ≠ 0) (k : u ≠ 0) : eval u (ratio_scalar_descends t) = 0 ↔ mk Qbar u k = mk Qbar t h := by
  rw [Projectivization.mk_eq_mk_iff']
  simp only [ratio_scalar_descends, map_sub, map_mul, eval_C, eval_X, sub_eq_zero]
  refine ⟨fun e => ?_, fun ⟨a, e⟩ => by simp [← e]; ring⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨u i / t i, funext fun j => (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff hi).2 ?_)⟩
  fin_cases i <;> fin_cases j
  exacts [rfl, (mul_comm _ _).trans (e.trans (mul_comm _ _)), (mul_comm _ _).trans (e.symm.trans (mul_comm _ _)), rfl]
theorem linearForm_not_singular {t u : Fin 2 → Qbar} (h : t ≠ 0) : ¬ IsSingularPoint (ratio_scalar_descends t) u := fun d => h (funext fun i => by
  have a := d.2 0
  have b := d.2 1
  fin_cases i <;> simp_all [ratio_scalar_descends])
theorem mul_iff2 {A B : ArithmeticCompatibleForms Qbar 1} {t} : IsSingularPoint (A * B) t ↔ IsSingularPoint A t ∨ IsSingularPoint B t ∨ eval t A = 0 ∧ eval t B = 0 := by
  by_cases a : eval t A = 0 <;> by_cases b : eval t B = 0 <;> simp [IsSingularPoint, pderiv_mul, a, b]
theorem smul_iff2 {G : ArithmeticCompatibleForms Qbar 1} {d : ℕ} (h : G.IsHomogeneous d) {c : Qbar} (c0 : c ≠ 0) {t} : IsSingularPoint G (c • t) ↔ IsSingularPoint G t := by
  simp only [IsSingularPoint, eval_smul_of_isHomogeneous2 h, fun i => eval_smul_of_isHomogeneous2 (h.pderiv (i := i)), mul_eq_zero, pow_eq_zero_iff', c0, false_and, false_or]
def toD {N e : ℕ} (Ψ : SupplementaryConditions.HomogeneousSelfMap Qbar N e) (e0 : 0 < e) : ArithmeticBackground.HomogeneousSelfMap Qbar N :=
  ⟨Ψ.F, e, e0, Ψ.hom, fun _ h => by_contra fun n => Ψ.arithmeticAction_ne_zero n (funext h)⟩
theorem singular_C_mul_iff {c : Qbar} (h : c ≠ 0) {G : ArithmeticCompatibleForms Qbar 1} {t} : IsSingularPoint (C c * G) t ↔ IsSingularPoint G t := by simp [IsSingularPoint, pderiv_C_mul, h]

end SupplementaryConditions.TraceForms.U
