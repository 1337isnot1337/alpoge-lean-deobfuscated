/- Reading edition
Selects a subproduct between X and BX from bounded nonnegative factors and obtains a
product of qualifying primes in (Z, 4Z] between X and 4ZX.
-/

module
public import P.ZeroEstimates.C.ChebyshevThetaDyadicDifferenceBounds
public import P.ZeroEstimates.F.FieldReductionBasics

@[expose] public section

noncomputable section

namespace ZeroEstimates.Field.Quantitative2.BoundedSubproducts

theorem exists_subset_prod_between {α : Type*} [DecidableEq α] (f : α → ℝ) (B X : ℝ) (hB : 1 ≤ B)
    (hX : 1 ≤ X) (s : Finset α) (hf : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ B) (h : X ≤ ∏ a ∈ s, f a) :
    ∃ t ⊆ s, X ≤ ∏ a ∈ t, f a ∧ ∏ a ∈ t, f a ≤ B * X := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, subset_refl _, h, ?_⟩
    simp only [Finset.prod_empty] at h ⊢
    nlinarith
  | insert a s ha ih =>
    have hf' : ∀ b ∈ s, 0 ≤ f b ∧ f b ≤ B := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    by_cases hs : X ≤ ∏ b ∈ s, f b
    · obtain ⟨t, htSpec, h1, h2⟩ := ih hf' hs
      exact ⟨t, htSpec.trans (Finset.subset_insert a s), h1, h2⟩
    · push_neg at hs
      refine ⟨insert a s, subset_refl _, h, ?_⟩
      rw [Finset.prod_insert ha]
      have ha0 := hf a (Finset.mem_insert_self a s)
      have hp : 0 ≤ ∏ b ∈ s, f b := Finset.prod_nonneg fun b hb => (hf' b hb).1
      nlinarith [ha0.1, ha0.2]

end ZeroEstimates.Field.Quantitative2.BoundedSubproducts

namespace ZeroEstimates.Field.Quantitative2
open ZeroEstimates.Field

theorem exists_prime_product_between (L : Type) [Field L] [NumberField L] :
    ∃ Z₀ : ℝ, ∀ Z X : ℝ, Z₀ ≤ Z → 1 ≤ X → Real.log X ≤ Z →
      ∃ Qs : Finset Nat.Primes, (∀ Q ∈ Qs, Good L Q ∧ Z < (Q : ℝ) ∧ (Q : ℝ) ≤ 4 * Z) ∧
        X ≤ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ∧ ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ≤ 4 * Z * X := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ZeroEstimates.eventually_le_theta_four_mul_sub
  refine ⟨max a (max ((NumberField.discr L).natAbs : ℝ) 1), ?_⟩
  intro Z X hMaxLeZ hX hXZCond
  have haLeZ : a ≤ Z := le_of_max_le_left hMaxLeZ
  have hAbsDiscrLeZ : ((NumberField.discr L).natAbs : ℝ) ≤ Z :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hMaxLeZ)
  have hOneLeZ : 1 ≤ Z := (le_max_right _ _).trans ((le_max_right _ _).trans hMaxLeZ)
  have hZNonneg : 0 ≤ Z := by linarith
  set s : Finset Nat.Primes := (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).subtype Nat.Prime with hsDef2
  have hmem : ∀ Q ∈ s, Z < ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ 4 * Z := by
    intro Q hQ
    have hQ' := Finset.mem_Ioc.1 (Finset.mem_subtype.1 (hsDef2 ▸ hQ :
      Q ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).subtype Nat.Prime))
    exact ⟨(Nat.floor_lt hZNonneg).1 hQ'.1, (Nat.le_floor_iff (by linarith)).1 hQ'.2⟩
  have hPrimesInS : ∀ Q ∈ s, Good L Q := by
    intro Q hQ
    unfold Good
    intro hdvd
    have hDiscrNeZero : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : (Q : ℕ) ∣ (NumberField.discr L).natAbs := Int.ofNat_dvd_left.1 hdvd
    have h2 : (Q : ℕ) ≤ (NumberField.discr L).natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hDiscrNeZero) h1
    have h3 : ((Q : ℕ) : ℝ) ≤ ((NumberField.discr L).natAbs : ℝ) := by exact_mod_cast h2
    linarith [(hmem Q hQ).1]
  have hPrimeProdEq : ∏ Q ∈ s, ((Q : ℕ) : ℝ) =
      ∏ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (p : ℝ) := by
    rw [hsDef2]
    exact Finset.prod_subtype_eq_prod_filter _
  have hXPos : 0 < X := by linarith
  have hXLeProdPrimes : X ≤ ∏ Q ∈ s, ((Q : ℕ) : ℝ) := by
    rw [hPrimeProdEq]
    have hpos : ∀ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (0 : ℝ) < p := fun p hp => by
      exact_mod_cast (Finset.mem_filter.1 hp).2.pos
    have hP : 0 < ∏ p ∈ (Finset.Ioc ⌊Z⌋₊ ⌊4 * Z⌋₊).filter Nat.Prime, (p : ℝ) := Finset.prod_pos hpos
    rw [← Real.log_le_log_iff hXPos hP, Real.log_prod (fun p hp => (hpos p hp).ne'),
      sum_prime_log_Ioc_eq_theta_sub Z hZNonneg]
    linarith [ha Z haLeZ]
  obtain ⟨t, htSpec, h1, h2⟩ := BoundedSubproducts.exists_subset_prod_between (fun Q : Nat.Primes => ((Q : ℕ) : ℝ))
    (4 * Z) X (by linarith) hX s (fun Q hQ => ⟨by positivity, (hmem Q hQ).2⟩) hXLeProdPrimes
  refine ⟨t, fun Q hQ => ⟨hPrimesInS Q (htSpec hQ), hmem Q (htSpec hQ)⟩, ?_, ?_⟩
  · push_cast
    exact h1
  · push_cast
    exact h2

end ZeroEstimates.Field.Quantitative2
