/- Reading edition
Proves the finite place frame reduction by choosing a suitable valuation from the initial
data of a frame and verifying the required local bounds.
-/

import P.SurfaceInequalities.F.FrameReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

theorem finite_place_reduction : NonarchimedeanEvaluationBoundReduction := by
  intro T h1 h2 h3 K _ _ _ X s b hb v N m hm hN φ hφ hL Q hQ ρ hρ hd
  obtain ⟨β, hβ⟩ := T.init3 Qbar v fun n => hm.apply_natCast_le_one (by simp) (by simp)
  obtain ⟨-, e, e0, e1, e2⟩ := h2 K X s b hb m φ hφ Q hQ (by
    rintro ⟨j, hj⟩
    simpa [hj, hρ.not_ge] using hd j)
  obtain ⟨μ, m1, hMu⟩ := T.above2 Qbar K X s b hb β m φ hφ (Q.val X.x) ρ hρ
  obtain ⟨l1, -, hl1Spec⟩ := h3 K X s b hb v β N hβ hN _ ρ hρ μ m1
  have hMemL := (hl1Spec m φ).1 (hL _ l1)
  rw [auxiliaryImage] at hMu
  obtain ⟨t, ht⟩ : ∃ t, t = ⨆ i : Fin (indexWeight X),
    taylorGaussNorm (valuationReal β) (translateWitt X ((φ * exists_conjugating X b ^ m) ^ (i.1 + 1))) (Q.val X.x) ρ ^ (1 / (i.1 + 1 : ℝ)) := ⟨_, rfl⟩
  have hEvalBound : ∀ p, v (p.eval (Q.val X.x)) ≤ taylorGaussNorm (valuationReal β) p (Q.val X.x) ρ := fun p => by
    simpa [hβ] using (T.poly Qbar β _ ρ hρ).coeff p 0
  have t0 : 0 ≤ t := ht ▸ Real.iSup_nonneg fun i => Real.rpow_nonneg ((v.nonneg _).trans (hEvalBound _)) _
  have k := (h1 v e (fun i => (translateWitt X ((φ * exists_conjugating X b ^ m) ^ i)).eval (Q.val X.x)) _ _ t t0 e0 e1 e2 fun i hi => by
    have := (le_ciSup (Finite.bddAbove_range _) (⟨i, hi⟩ : Fin (indexWeight X))).trans ht.ge
    rw [one_div, Real.rpow_inv_le_iff_of_pos ((v.nonneg _).trans (hEvalBound _)) t0 (by positivity)] at this
    exact (hEvalBound _).trans (mod_cast this)).2 hm
  obtain ⟨j, hj⟩ := Nat.factorial_dvd_factorial hN
  have hFactorialLe : v N.factorial ≤ v (indexWeight X).factorial := by
    rw [hj, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (hm.apply_natCast_le_one (by simp) (by simp))
  have p1 : ∏ j, max ρ (valuationReal β (Q.val X.x - b j)) = v (∏ j, (Q.val X.x - b j)) := by
    rw [map_prod, ← hβ]
    exact Finset.prod_congr rfl fun j _ => max_eq_right (hd j)
  have p0 : 0 < v (∏ j, (Q.val X.x - b j)) := p1 ▸ Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  rw [← ht, p1] at hMu
  rw [map_mul, map_pow] at k
  rw [pow_succ, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ hMu) (by positivity)) hMemL
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hFactorialLe (by positivity)).trans k)
    (by positivity))
  rw [div_pow]
  field_simp

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
