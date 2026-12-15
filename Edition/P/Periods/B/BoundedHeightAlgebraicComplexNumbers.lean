/- Reading edition
Studies complex numbers that are embeddings of number field elements with logarithmic
height at most B times the degree, proving monotonicity, Galois invariance, algebraicity,
and explicit height bounds for sums, products and power sums.
-/

import P.Periods.T.ThetaCoversAndHeightBoundedValues
import P.Arithmetic.A.AbsoluteHeightsAndLegendreJBounds

namespace PeriodLatticeRealization

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open StatementData ArithmeticCore.GoodReduction2 in
private theorem log_height_one_le_iff_ht_le {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem exists_common_numberField2 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (i : K →+* ℂ)
    (j : L →+* ℂ) : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y => (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem LowHeight.exists_common_field (h : LowHeight B z) (h' : LowHeight B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := exists_common_numberField2 i j
  rw [log_height_one_le_iff_ht_le] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y, log_height_one_le_iff_ht_le.2 ((ArithmeticCore.GoodReduction2.ht_map3 φ x).trans_le hx),
    log_height_one_le_iff_ht_le.2 ((ArithmeticCore.GoodReduction2.ht_map3 ψ y).trans_le hy)⟩

theorem LowHeight.mono (h : LowHeight B z) (hB : B ≤ B') : LowHeight B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem LowHeight.map (h : LowHeight B z) (σ : RingAut ℂ) : LowHeight B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem LowHeight.isAlgebraic2 (h : LowHeight B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem LowHeight.logHeight_le2 {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K} (h : LowHeight B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := exists_common_numberField2 i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [log_height_one_le_iff_ht_le] at hy ⊢
  rwa [← ArithmeticCore.GoodReduction2.ht_map3 φ, hxy, ArithmeticCore.GoodReduction2.ht_map3]

theorem LowHeight.mul (h : LowHeight B z) (h' : LowHeight B' w) : LowHeight (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.exists_common_field h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem LowHeight.add (h : LowHeight B z) (h' : LowHeight B' w) : LowHeight (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.exists_common_field h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem height_bound_nat_cast (t : ℕ) : LowHeight t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t, log_height_one_le_iff_ht_le.2 (ArithmeticCore.GoodReduction2.ht_natCast_le5 t)⟩

theorem LowHeight.abelianProd {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, LowHeight B (z j)) : LowHeight (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem LowHeight.sum2 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, LowHeight B (z j)) : LowHeight (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using height_bound_nat_cast 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem LowHeight.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j, LowHeight B (ω j))
    (h' : ∀ j, LowHeight B' (z j)) : LowHeight (nestedBound3 B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : LowHeight (B * B + B') (ω j ^ i * z j) := by
    have p := LowHeight.abelianProd (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (LowHeight.sum2 term).mono ?_
  rw [nestedBound3]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem log_height_le_of_coord_bounds {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ} {x : ι → K}
    (h : ∀ l, LowHeight B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := PolyIntegerPoints.log_height_uncurry_le_sum (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ => (logHeight₁_eq_logHeight _).symm.trans_le (h l).logHeight_le2

end PeriodLatticeRealization
