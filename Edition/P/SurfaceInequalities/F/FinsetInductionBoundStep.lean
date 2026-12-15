/- Reading edition
Proves an assembled bound for nonzero section tuples by induction over a finite set, using
the arithmetic inputs together with the graded family and two auxiliary hypotheses.
-/

import P.SurfaceInequalities.M.MeanValueClosureProperties

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem bound_of_finset_induction : RemovePointsStep := by
  intro k hF hA hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 n Y
  have hC := k.saturated_of_lift_base
  induction Y using Finset.induction_on with
  | empty => simp
  | insert y Y hy ih =>
  obtain ⟨f1, -, -, hf1Spec, -, hf1Last⟩ := (hF L Ω F t ht ι s hs0).1 y
  rw [Finset.sum_insert hy, Finset.sum_insert hy, add_comm (Finsupp.single y 1), ← sub_sub]
  have hE : (n • poleDivisor Ω s - ∑ y ∈ Y, Finsupp.single y 1 : Divisor2 Ω F) y = -(n * low s y) := by
    rw [Finsupp.sub_apply, Finset.sum_apply', Finset.sum_eq_zero (s := Y) fun y' h => Finsupp.single_eq_of_ne (a := y') (a' := y)
      (by rintro rfl; exact hy h)]
    simp [f1]
  have hle : riemannRochSpace2 Ω (n • poleDivisor Ω s - ∑ y ∈ Y, Finsupp.single y 1 : Divisor2 Ω F) ≤ riemannRochSpace2 Ω (n • poleDivisor Ω s) :=
    riemann_roch_space_mono hC.spaceMono (sub_le_self _ (Finset.sum_nonneg fun _ _ => by simp))
  generalize (n • poleDivisor Ω s - ∑ y ∈ Y, Finsupp.single y 1 : Divisor2 Ω F) = E at *
  have hp := zpow_ne_zero (n * low s y) (y.uniformizer_ne_zero4 hC.valNeZero)
  have ho : ∀ j φ, y.OrderAtLeast3 j (φ / y.uniformizer5 ^ (n * low s y)) ↔ y.OrderAtLeast3 (j - E y) φ := fun j φ => by
    rcases eq_or_ne φ 0 with rfl | h
    · simp [Place5.OrderAtLeast3]
    rw [y.upperTail_iff_of_ne_zero h, y.upperTail_iff_of_ne_zero (div_ne_zero h hp), y.order_div9 hC.existence3 h hp,
      y.order_zpow2 hC.existence3 (y.uniformizer_ne_zero4 hC.valNeZero), y.order_uniformizer hC.valNeZero, hE]
    omega
  have hr : ∀ φ ∈ riemannRochSpace2 Ω E, y.OrderAtLeast3 0 (φ / y.uniformizer5 ^ (n * low s y)) := fun φ h =>
    (ho 0 φ).2 (by simpa using (hC.spaceMono Ω F _ _).1 h y)
  let μ₀ : riemannRochSpace2 Ω E →ₗ[Ω] Ω :=
    { toFun := fun φ => y.val (φ / y.uniformizer5 ^ (n * low s y))
      map_add' := fun a a' => by
        rw [Submodule.coe_add, add_div, y.val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (hr _ a.2) (hr _ a'.2)]
      map_smul' := fun c a => by
        rw [Submodule.coe_smul, smul_div_assoc, y.val_smul2 hC c (hr _ a.2)]
        rfl }
  obtain ⟨μ, hμ⟩ := μ₀.exists_extend
  have hμ' : ∀ φ ∈ riemannRochSpace2 Ω E, μ φ = y.val (φ / y.uniformizer5 ^ (n * low s y)) := fun φ h => LinearMap.congr_fun hμ ⟨φ, h⟩
  have hk : riemannRochSpace2 Ω E ⊓ LinearMap.ker μ = riemannRochSpace2 Ω (E - Finsupp.single y 1) := by
    ext φ
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hμ' φ h1, y.val_eq_zero_iff hC (hr φ h1), ho] at h2
      refine (hC.spaceMono Ω F _ _).2 fun x => ?_
      rcases eq_or_ne x y with rfl | h
      · simpa using h2
      · simpa [h] using (hC.spaceMono Ω F _ _).1 h1 x
    · intro h
      have h1 := riemann_roch_space_mono hC.spaceMono (sub_le_self E (b := Finsupp.single y 1) (by simp)) h
      rw [hμ' φ h1, y.val_eq_zero_iff hC (hr φ h1), ho]
      exact ⟨h1, by simpa using (hC.spaceMono Ω F _ _).1 h y⟩
  rw [← hk]
  by_cases h : ∃ v ∈ riemannRochSpace2 Ω E, μ v ≠ 0
  · have hm := (mean_compare_eq_neg_affine_height hF ht hs0 y).const_mul2 (k.hMoment3 ht) (-n)
    have e : (fun b : NormalizedPlace L t => size2 (localizationAt s y b.1 ^ n)⁻¹) = fun b => -n * size2 (localizationAt s y b.1) :=
      funext fun b => by rw [neg_log_inv, neg_log_pow, neg_mul]
    have := ((k.heightSum4 L Ω t ht F _ _ μ (fun b => (localizationAt s y b.1 ^ n)⁻¹)
      ((k.degreeSub.degree L Ω t ht F F F).sub _ _ _ (hN L Ω F t ht ι s hs0 n) hle) h
      fun b => inv_ne_zero (pow_ne_zero n (hf1Spec b))).2 (e ▸ hm.1)).1 fun b v hWitness => by
        rw [hμ' v hWitness, mul_inv_le_iff₀ (pos_iff_ne_zero.2 (pow_ne_zero n (hf1Spec b)))]
        exact (((hA L Ω F t ht ι s hs0 b).2 n).2 v (hle hWitness)).2.1 y
    rw [e, hm.2] at this
    linarith
  · rw [inf_eq_left.2 fun v hWitness => by_contra fun h' => h ⟨v, hWitness, h'⟩]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hf1Last
    linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
