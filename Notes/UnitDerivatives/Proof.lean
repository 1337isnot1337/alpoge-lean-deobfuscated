import P.Vojta.L.LocalLogarithmicDerivativeBounds

open ArithmeticCore.V.LogJacobianBounds

namespace UnitDerivatives

abbrev Value := WithZero (Multiplicative ℤ)

-- Project 01 · P.M36050 · lines 186–237 · adapted
-- Replace iteration by taking the greatest exponent realized above 1.
theorem boundedAscent {S : Set Value} (bounded : BddAbove S)
    (step : ∀ t ∈ S, 1 < t → ∃ s ∈ S, t < s) : ∀ t ∈ S, t ≤ 1 := by
  intro t ht
  by_contra! large
  obtain ⟨N, hN⟩ := bounded
  obtain ⟨cap, rfl⟩ := WithZero.ne_zero_iff_exists.mp
    ((zero_lt_one.trans large).trans_le (hN ht)).ne'
  let realized (j : ℤ) := ((Multiplicative.ofAdd j : Multiplicative ℤ) : Value) ∈ S
  have upper : ∀ j, realized j → j ≤ Multiplicative.toAdd cap :=
    fun _ hj => WithZero.coe_le_coe.mp (hN hj)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp (zero_lt_one.trans large).ne'
  obtain ⟨j, hj, greatest⟩ := Int.exists_greatest_of_bdd (P := realized)
    ⟨_, upper⟩ ⟨Multiplicative.toAdd a, ht⟩
  have le : (a : Value) ≤ (Multiplicative.ofAdd j : Multiplicative ℤ) :=
    WithZero.coe_le_coe.mpr (greatest _ ht)
  obtain ⟨s, hs, bigger⟩ := step _ hj (large.trans_le le)
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp ((WithZero.zero_lt_coe _).trans bigger).ne'
  exact bigger.not_ge (WithZero.coe_le_coe.mpr (greatest (Multiplicative.toAdd b) hs))

-- Project 01 · P.M36050 · lines 196–237 · adapted
-- The two inputs are the reduction to units and the strict increase lemma.
theorem localBound : LocalLogDerivativeBound := by
  intro K _ _ v R B sub small integral units d base bounded q hq qsmall constant x
  let S := {t | ∃ u ∈ B, v u = 1 ∧ v (d u) = t}
  have cap : BddAbove S := by
    obtain ⟨N, hN⟩ := bounded
    exact ⟨N, by rintro _ ⟨u, hu, _, rfl⟩; exact hN u hu⟩
  have step : ∀ t ∈ S, 1 < t → ∃ s ∈ S, t < s := by
    rintro _ ⟨u, hu, vu, rfl⟩ large
    obtain ⟨w, hw, vw, larger⟩ := exists_unit_with_larger_deriv v R B sub small integral
      units d base hq qsmall constant hu vu large
    exact ⟨_, ⟨w, hw, vw, rfl⟩, larger⟩
  have bound := boundedAscent cap step
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨a, ha, b, hb, va, vb, le⟩ :=
    log_deriv_le_max_unit_derivs v B small units d hq qsmall constant hx
  exact le.trans (max_le (bound _ ⟨a, ha, va, rfl⟩) (bound _ ⟨b, hb, vb, rfl⟩))

variable {K : Type} [Field K] [CharZero K] (v : Valuation K Value)
    (B : Subalgebra ℚ K) (d : Derivation ℚ K K)

-- An explicit bound from a finite set of algebra generators.
theorem generatorBound (small : ∀ b ∈ B, v b ≤ 1) (s : Finset K)
    (gen : Algebra.adjoin ℚ (s : Set K) = B) :
    ∀ b ∈ B, v (d b) ≤ s.sup (fun a => v (d a)) := by
  intro b hb
  rw [← gen] at hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact Finset.le_sup (f := fun a => v (d a)) hx
  | algebraMap r => rw [d.map_algebraMap, map_zero]; exact zero_le
  | add x y _ _ hx hy =>
    rw [map_add]
    exact v.map_add_le hx hy
  | mul x y mx my hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply v.map_add_le
    · rw [map_mul]
      exact (mul_le_of_le_one_left' (small x (gen ▸ mx))).trans hy
    · rw [map_mul]
      exact (mul_le_of_le_one_left' (small y (gen ▸ my))).trans hx

theorem ofFiniteGeneration (R : Subalgebra ℚ K) (sub : R ≤ B)
    (small : ∀ b ∈ B, v b ≤ 1) (integral : ∀ b ∈ B, IsIntegral R b)
    (units : ∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a)
    (base : ∀ r ∈ R, v (d r) ≤ 1) (fg : B.FG)
    (q : K) (hq : q ≠ 0) (qsmall : v q < 1) (constant : d q = 0) :
    ∀ x, v (d x / x) ≤ 1 := by
  obtain ⟨s, gen⟩ := fg
  exact localBound K v R B sub small integral units d base
    ⟨_, generatorBound v B d small s gen⟩ q hq qsmall constant

end UnitDerivatives
