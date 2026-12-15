/- Reading edition
Counts pairs (a,b) over finite rings where a is a unit and 4a³+27b² vanishes, matching the
unit count, and uses this for local singular densities modulo prime powers.
-/

module
public import P.Consequences.L.LatticeCountsAndLocalDensityStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

private theorem card_singular_unit_pairs_eq_units {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    (Finset.univ.filter fun q : R × R => IsUnit q.1 ∧ 4 * q.1 ^ 3 + 27 * q.2 ^ 2 = 0).card =
      Fintype.card Rˣ := by
  classical
  obtain ⟨u, hu⟩ := h2
  obtain ⟨v, hWitness⟩ := h3
  have hu' : (2 : R) * ↑u⁻¹ = 1 := by rw [← hu]; simp
  have hv' : (3 : R) * ↑v⁻¹ = 1 := by rw [← hWitness]; simp
  symm
  rw [← Finset.card_univ]
  refine Finset.card_bij (fun t _ => (-3 * (t : R) ^ 2, 2 * (t : R) ^ 3)) ?_ ?_ ?_
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨-v * t ^ 2, by simp [hWitness]⟩, by ring⟩
  · intro s _ t _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have e₁ : (s : R) ^ 2 = (t : R) ^ 2 := by
      linear_combination (-(↑v⁻¹ : R)) * h₁ - ((s : R) ^ 2 - (t : R) ^ 2) * hv'
    have e₂ : (s : R) ^ 3 = (t : R) ^ 3 := by
      linear_combination (↑u⁻¹ : R) * h₂ - ((s : R) ^ 3 - (t : R) ^ 3) * hu'
    have f₁ : s ^ 2 = t ^ 2 := Units.ext (by simpa using e₁)
    have f₂ : s ^ 3 = t ^ 3 := Units.ext (by simpa using e₂)
    rw [pow_succ, pow_succ t, f₁] at f₂
    exact mul_left_cancel f₂
  · rintro ⟨A, B⟩ hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    obtain ⟨⟨a, rfl⟩, hD⟩ := hq
    have ha : (a : R) * ↑a⁻¹ = 1 := by simp
    set t : R := -3 * B * ↑u⁻¹ * ↑a⁻¹ with ht
    have hA : -3 * t ^ 2 = (a : R) := by
      have : -3 * t ^ 2 = (a : R) * ((2 : R) * ↑u⁻¹) ^ 2 * ((a : R) * ↑a⁻¹) ^ 2 := by
        rw [ht]; linear_combination (-((↑u⁻¹ : R) * ↑a⁻¹) ^ 2) * hD
      rw [this, hu', ha]; ring
    have hB : 2 * t ^ 3 = B := by
      have h₁ : t ^ 2 = -(a : R) * ↑v⁻¹ := by
        linear_combination (-(↑v⁻¹ : R)) * hA - t ^ 2 * hv'
      have : 2 * t ^ 3 = B * ((2 : R) * ↑u⁻¹) * ((a : R) * ↑a⁻¹) * ((3 : R) * ↑v⁻¹) := by
        rw [pow_succ, h₁, ht]; ring
      rw [this, hu', ha, hv']; ring
    have htu : IsUnit t := by
      refine isUnit_of_mul_isUnit_left (y := -3 * t) ?_
      rw [show t * (-3 * t) = -3 * t ^ 2 by ring, hA]
      exact a.isUnit
    obtain ⟨w, hw⟩ := htu
    exact ⟨w, Finset.mem_univ _, by rw [hw, hA, hB]⟩

private theorem sum_range_eq_sum_zmod {m : ℕ} [NeZero m] (g : ZMod m → ℝ) :
    ∑ a ∈ Finset.range m, g a = ∑ x : ZMod m, g x := by
  refine Finset.sum_bij' (fun a _ => (a : ZMod m)) (fun x _ => x.val) (by simp)
    (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
    (fun a ha => ZMod.val_cast_of_lt (Finset.mem_range.mp ha)) (by simp) (by simp)

theorem singular_density_mod_prime_pow : UnitADensityFromPeriodicSums := by
  classical
  intro hper p hp h5 n M hn hM
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hunit : ∀ a : ℕ, IsUnit (a : ZMod (p ^ n)) ↔ ¬ p ∣ a := fun a => by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hn, Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
  have hind : ∀ A B : ℤ, HasUnitAAndDiscriminantDivisibility p n A B ↔
      IsUnit (A : ZMod (p ^ n)) ∧ 4 * (A : ZMod (p ^ n)) ^ 3 + 27 * (B : ZMod (p ^ n)) ^ 2 = 0 := by
    intro A B
    have h₁ : IsUnit (A : ZMod (p ^ n)) ↔ ¬ (p : ℤ) ∣ A := by
      rw [Int.natCast_dvd, ← hunit]
      rcases Int.natAbs_eq A with h | h <;> (conv_lhs => rw [h]) <;> simp
    have h₂ : (p : ℤ) ^ n ∣ discriminantForm A B ↔ ((discriminantForm A B : ℤ) : ZMod (p ^ n)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
    rw [HasUnitAAndDiscriminantDivisibility, h₁, h₂, discriminantForm]
    push_cast
    rfl
  have hP : IsPeriodicMod (p ^ n) fun A B => realIndicator (HasUnitAAndDiscriminantDivisibility p n A B) := by
    intro A B A' B' hA hB
    have hA' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hA
    have hB' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hB
    simp only [hind, hA', hB']
  have hcard := card_singular_unit_pairs_eq_units (R := ZMod (p ^ n))
    (by exact_mod_cast (hunit 2).mpr fun h => by have := Nat.le_of_dvd two_pos h; omega)
    (by exact_mod_cast (hunit 3).mpr fun h => by have := Nat.le_of_dvd three_pos h; omega)
  rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hn] at hcard
  have hsum : ∑ a ∈ Finset.range (p ^ n), ∑ b ∈ Finset.range (p ^ n),
      realIndicator (HasUnitAAndDiscriminantDivisibility p n a b) = ((p ^ (n - 1) * (p - 1) : ℕ) : ℝ) := by
    simp only [hind, Int.cast_natCast]
    rw [sum_range_eq_sum_zmod fun x => ∑ b ∈ Finset.range (p ^ n),
      realIndicator (IsUnit x ∧ 4 * x ^ 3 + 27 * (b : ZMod (p ^ n)) ^ 2 = 0)]
    simp only [fun x : ZMod (p ^ n) =>
      sum_range_eq_sum_zmod fun y => realIndicator (IsUnit x ∧ 4 * x ^ 3 + 27 * y ^ 2 = 0)]
    rw [← hcard, ← Fintype.sum_prod_type', Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun q _ => by unfold realIndicator; congr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [residuePairAverage, pow_add p (1 + m), hper _ _ _ _ hP, hsum, Nat.add_sub_cancel_left]
  push_cast [Nat.cast_sub hp.one_le]
  field_simp
  ring

end ArithmeticResults.ConductorCount2
