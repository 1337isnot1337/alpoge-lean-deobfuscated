/- Reading edition
Rules out Fermat solutions above K 0 + 7 via coprime reduction, then combines gcd
reduction and the n-term abc step to prove uniqueness of two-power sums above the
threshold.
-/

module
public import P.Arithmetic.E.EqualPowerSumsExplicitThreshold

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults

namespace EqualPowerSumsUniqueFromSteps

private lemma fermat_false_above_threshold (hR : FermatReducesToCoprime) (hT : FermatExponentBoundFromRadical)
    (K : ℕ → ℕ) (hK : naturalInequalityFamily K) (N x y z : ℕ) (hN : K 0 + 7 ≤ N) (hx : 0 < x) (hy : 0 < y)
    (h : x ^ N + y ^ N = z ^ N) : False := by
  obtain ⟨X, Y, Z, hX, hY, hXY, hProductAux14⟩ := hR N x y z (by omega) hx hy h
  exact hT K hK N X Y Z hX hY hXY hProductAux14 hN

end EqualPowerSumsUniqueFromSteps

open EqualPowerSumsUniqueFromSteps in
theorem equal_power_sums_unique_proof : EqualPowerSumsUniqueFromSteps := by
  intro hRAux3 hTCube hRFour hV4 hGFourth hFourLe K κ C hK hC N hN a b a' b' hab hab' heq
  unfold equalPowerSumThreshold at hN
  have hNBound : N ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos b with hb | hb
  · obtain rfl : a = 0 := by omega
    subst hb
    have h0 : b' ^ N = 0 := by
      rw [zero_pow hNBound, add_zero] at heq
      omega
    have : b' = 0 := (pow_eq_zero_iff hNBound).mp h0
    omega
  rcases Nat.eq_zero_or_pos b' with hb' | hb'
  · obtain rfl : a' = 0 := by omega
    subst hb'
    have h0 : b ^ N = 0 := by
      rw [zero_pow hNBound, add_zero] at heq
      omega
    have : b = 0 := (pow_eq_zero_iff hNBound).mp h0
    omega
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos a' with ha' | ha'
  · subst ha ha'
    rw [zero_pow hNBound, zero_add, zero_add] at heq
    exact ⟨rfl, Nat.pow_left_injective hNBound heq⟩
  · subst ha
    rw [zero_pow hNBound, zero_add] at heq
    exact (fermat_false_above_threshold hRAux3 hTCube K hK N a' b' b (by omega) ha' hb' heq.symm).elim
  · subst ha'
    rw [zero_pow hNBound, zero_add] at heq
    exact (fermat_false_above_threshold hRAux3 hTCube K hK N a b b' (by omega) ha hb heq).elim
  · by_cases h1 : a = a'
    · subst h1
      exact ⟨rfl, Nat.pow_left_injective hNBound (Nat.add_left_cancel heq)⟩
    by_cases h2 : a = b'
    · subst h2
      have hbSq : b ^ N = a' ^ N := by omega
      have : b = a' := Nat.pow_left_injective hNBound hbSq
      omega
    exfalso
    obtain ⟨g, A, B, A', B', hg, rfl, rfl, rfl, rfl, hcop, hE⟩ :=
      hRFour N a b a' b' (by omega) ha hb ha' hb' heq
    have hA : 0 < A := Nat.pos_of_mul_pos_left ha
    have hB : 0 < B := Nat.pos_of_mul_pos_left hb
    have hA' : 0 < A' := Nat.pos_of_mul_pos_left ha'
    have hB' : 0 < B' := Nat.pos_of_mul_pos_left hb'
    have hAPrime : A ≠ A' := fun h => h1 (by rw [h])
    have hAB' : A ≠ B' := fun h => h2 (by rw [h])
    exact hFourLe κ C hC N A B A' B' hA hB hA' hB' hAPrime hE (hGFourth N A B A' B' hcop)
      (hV4 N A B A' B' (by omega) hA hB hA' hB' hAPrime hAB' hE) (by omega)

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
