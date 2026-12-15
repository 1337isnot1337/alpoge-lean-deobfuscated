/- Reading edition
Uses equality of prime factor sets and monotonicity of radicals to derive the
equal-radical bound from the natural abc inequality.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

private theorem prime_factors_eq_of_radical_eq {m n : ℕ} (h : abcRadical m = abcRadical n) :
    m.primeFactors = n.primeFactors := by
  rw [← Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (n := m) hp,
    ← Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (n := n) hp]
  exact congrArg Nat.primeFactors h

private theorem radical_le_of_prime_factors_subset {m n : ℕ} (h : m.primeFactors ⊆ n.primeFactors) :
    abcRadical m ≤ abcRadical n :=
  Nat.le_of_dvd (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)
    (Finset.prod_dvd_prod_of_subset _ _ _ h)

theorem equal_radical_bound_of_natural_abc : EqualRadicalBoundOfNaturalAbc := by
  intro hRadicalProperties ε K hε habc a b ha hb hABCondition
  obtain ⟨hmul, -, hle, -⟩ := hRadicalProperties
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  set g := Nat.gcd a b
  set a' := a / g
  set b' := b / g
  have ha' : a = a' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
  have hb' : b = b' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
  have hReducedAPos : 0 < a' := Nat.div_pos (Nat.gcd_le_left b ha) hg
  have hReducedBPos : 0 < b' := Nat.div_pos (Nat.gcd_le_right a hb) hg
  have hsum : a + b = (a' + b') * g := by rw [add_mul, ← ha', ← hb']
  have hpf := prime_factors_eq_of_radical_eq hABCondition
  have hRadALeG : abcRadical a ≤ g := by
    refine (radical_le_of_prime_factors_subset fun p hp => ?_).trans (hle g hg)
    have hpc : p ∈ (a + b).primeFactors := hpf ▸ hp
    rw [Nat.mem_primeFactors] at hp hpc ⊢
    exact ⟨hp.1, Nat.dvd_gcd hp.2.1 ((Nat.dvd_add_right hp.2.1).mp hpc.2.1), hg.ne'⟩
  have hReducedRadicalBound : abcRadical (a' * b' * (a' + b')) ≤ abcRadical a * b' := by
    have hsub : (a' * (a' + b')).primeFactors ⊆ a.primeFactors := by
      rw [Nat.primeFactors_mul hReducedAPos.ne' (by omega)]
      refine Finset.union_subset (Nat.primeFactors_mono (Nat.div_dvd_of_dvd ?_) ha.ne') ?_
      · exact Nat.gcd_dvd_left a b
      · rw [hpf]
        exact Nat.primeFactors_mono (Dvd.intro _ hsum.symm) (by omega)
    calc abcRadical (a' * b' * (a' + b')) = abcRadical (a' * (a' + b') * b') := by rw [mul_right_comm]
      _ ≤ abcRadical (a' * (a' + b')) * abcRadical b' := hmul _ _
      _ ≤ abcRadical a * b' := Nat.mul_le_mul (radical_le_of_prime_factors_subset hsub) (hle                b' hReducedBPos)
  have hRb : abcRadical (a' * b' * (a' + b')) ≤ b := by
    calc _ ≤ abcRadical a * b' := hReducedRadicalBound
      _ ≤ g * b' := Nat.mul_le_mul_right _ hRadALeG
      _ = b := by rw [hb', mul_comm]
  have hAbcReduced := habc a' b' (a' + b') hReducedAPos hReducedBPos (Nat.coprime_div_gcd_div_gcd hg) rfl
  set R := abcRadical (a' * b' * (a' + b'))
  have hK : 0 ≤ K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hK).le
      (Real.rpow_nonneg (Nat.cast_nonneg R) (1 + ε))
    have : (0 : ℝ) < ((a' + b' : ℕ) : ℝ) := by positivity
    linarith
  have hgb : (g : ℝ) ≤ b := by exact_mod_cast Nat.gcd_le_right a hb
  calc ((a + b : ℕ) : ℝ) = g * ((a' + b' : ℕ) : ℝ) := by rw [hsum]; push_cast; ring_nf
    _ ≤ g * (K * (R : ℝ) ^ (1 + ε)) := mul_le_mul_of_nonneg_left hAbcReduced (by positivity)
    _ ≤ b * (K * (b : ℝ) ^ (1 + ε)) := by
      gcongr
    _ = K * (b : ℝ) ^ (2 + ε) := by
      rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add (z := 1 + ε) (by positivity),
        Real.rpow_one]
      ring

end ArithmeticResults
