/- Reading edition
Shows that a p-adic quadratic with unit leading coefficient and discriminant divisible by
p has a root modulo p that is also a root of its derivative, via residue field reduction.
-/

module
public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

private lemma dvd_p_iff_toZMod_eq_zero {p : ℕ} [Fact p.Prime] (y : ℤ_[p]) :
    (p : ℤ_[p]) ∣ y ↔ PadicInt.toZMod y = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private lemma double_root_of_disc_zero {p : ℕ} [Fact p.Prime] (a b c : ZMod p) (ha : a ≠ 0)
    (hd : b ^ 2 - 4 * a * c = 0) :
    ∃ x : ZMod p, 2 * a * x + b = 0 ∧ a * x ^ 2 + b * x + c = 0 := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨c, ?_⟩
    decide +revert
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  have hArith2 : 2 * a ≠ 0 := mul_ne_zero h2 ha
  refine ⟨-b / (2 * a), by field_simp; ring, ?_⟩
  have hRoot5 : 2 * a * (-b / (2 * a)) + b = 0 := by field_simp; ring
  have key : 4 * a * (a * (-b / (2 * a)) ^ 2 + b * (-b / (2 * a)) + c) =
      (2 * a * (-b / (2 * a)) + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
  rw [hRoot5, hd] at key
  have hFactBound : 4 * a ≠ 0 := by
    rw [show (4 : ZMod p) * a = 2 * (2 * a) by ring]
    exact mul_ne_zero h2 hArith2
  simpa [hFactBound] using key

theorem padic_double_root_of_disc_dvd : QuadraticRepeatedRootModP := by
  intro p _ a b c ha hd
  simp only [dvd_p_iff_toZMod_eq_zero, map_sub, map_mul, map_pow, map_add,
    map_ofNat] at ha hd ⊢
  obtain ⟨x, h1, h2⟩ := double_root_of_disc_zero _ _ _ ha hd
  obtain ⟨y, rfl⟩ := ZMod.ringHom_surjective PadicInt.toZMod x
  exact ⟨y, h1, h2⟩

end ArithmeticResults.ConductorCount2
