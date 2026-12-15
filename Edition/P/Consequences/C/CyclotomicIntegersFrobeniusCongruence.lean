/- Reading edition
Let p and ℓ be primes. Suppose a ring automorphism σ of ℂ sends the chosen pth root of unity
ζ to ζ^ℓ. For every c in R = ℤ[ζ], cyclotomic_frobenius_congruence constructs a witness r ∈
R for σ(c) = c^ℓ + ℓr.

The generator, zero and one have witness zero. In the addition step the mixed binomial terms
contribute ℓt with t ∈ R. Two witnesses r and s therefore give r + s − t. Applying the same
identity to x + (−x) gives the witness for negation. Expanding the product of two witness
equations handles multiplication, completing induction on the generated subring.
-/

module
public import P.Consequences.F.FrickeSeriesAndCoefficientSubgroups

@[expose] public section
namespace ArithmeticResults



variable {p l : ℕ} [Fact p.Prime] {σ : ℂ ≃+* ℂ}

private lemma add_prime_pow_eq_add_pow_add_mul {S : Subring ℂ} (hl : l.Prime) {a b : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) : ∃ r ∈ S, (a + b) ^ l = a ^ l + b ^ l + l * r := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl (⟨a, ha⟩ : S) ⟨b, hb⟩
  refine ⟨a * b * r, S.mul_mem (S.mul_mem ha hb) r.2, ?_⟩
  have h := congrArg Subtype.val hr
  push_cast at h
  rw [h]
  ring

private lemma root_of_unity_eq_std_add_char : rootOfUnity p = (ZMod.stdAddChar (1 : ZMod p) : ℂ) := rfl


theorem cyclotomic_frobenius_congruence (hl : l.Prime) (hσ : σ (rootOfUnity p) = rootOfUnity p ^ l) {c : ℂ}
    (hc : c ∈ cyclotomicIntegers p) : σ c - c ^ l ∈ multipleSubgroup (cyclotomicIntegers p) l := by
  set R := cyclotomicIntegers p
  have hlNe : l ≠ 0 := hl.ne_zero
  suffices h : ∃ r ∈ R, σ c = c ^ l + l * r by
    obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, by rw [h]; ring⟩
  induction hc using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, R.zero_mem, by rw [← root_of_unity_eq_std_add_char, hσ]; ring⟩
  | zero => exact ⟨0, R.zero_mem, by simp [hlNe]⟩
  | one => exact ⟨0, R.zero_mem, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨r, hr, hr'⟩ := ihx
    obtain ⟨s, hs, hs'⟩ := ihy
    obtain ⟨t, ht, ht'⟩ := add_prime_pow_eq_add_pow_add_mul hl hx hy
    refine ⟨r + s - t, R.sub_mem (R.add_mem hr hs) ht, ?_⟩
    rw [map_add, hr', hs', ht']
    ring
  | neg x hx ihx =>
    obtain ⟨r, hr, hr'⟩ := ihx
    obtain ⟨t, ht, ht'⟩ := add_prime_pow_eq_add_pow_add_mul hl hx (R.neg_mem hx)
    refine ⟨t - r, R.sub_mem ht hr, ?_⟩
    rw [add_neg_cancel, zero_pow hlNe] at ht'
    rw [map_neg, hr']
    linear_combination ht'
  | mul x y hx hy ihx ihy =>
    obtain ⟨r, hr, hr'⟩ := ihx
    obtain ⟨s, hs, hs'⟩ := ihy
    refine ⟨r * y ^ l + s * x ^ l + l * r * s, ?_, ?_⟩
    · refine R.add_mem (R.add_mem (R.mul_mem hr (R.pow_mem hy _))
        (R.mul_mem hs (R.pow_mem hx _))) (R.mul_mem (R.mul_mem ?_ hr) hs)
      exact natCast_mem R l
    · rw [map_mul, hr', hs']
      ring

end ArithmeticResults
