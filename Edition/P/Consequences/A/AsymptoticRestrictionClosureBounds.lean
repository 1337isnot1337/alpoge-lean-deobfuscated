/- Reading edition
Derives explicit asymptotic restriction bounds for finite sums, integer casts, finite
products and determinants from the defining closure properties.
-/

module
public import P.Consequences.A.AsymptoticRestrictionStatements

@[expose] public section

namespace ArithmeticResults.Curves2

open Finset

variable {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ}

private theorem LeveledWeightedFiltration.sum_mem_of_card_le_pow_two (S : LeveledWeightedFiltration R M L) {ι : Type} (f : ι → R)
    (α : M → ℤ) (ρ : ℝ) (l k : ℕ) :
    ∀ s : Finset ι, #s ≤ 2 ^ k → (∀ i ∈ s, f i ∈ S.V α ρ l) →
      ∑ i ∈ s, f i ∈ S.V α ρ (l + k) := by
  classical
  induction k with
  | zero =>
    intro s hs hf
    rw [pow_zero] at hs
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h | h
    · rw [Finset.card_eq_zero.mp h, Finset.sum_empty]
      exact S.zero_mem α ρ _
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
      rw [Finset.sum_singleton, Nat.add_zero]
      exact hf a (Finset.mem_singleton_self a)
  | succ k ih =>
    intro s hs hf
    obtain ⟨t, htSpec, htc⟩ := Finset.exists_subset_card_eq (min_le_left #s (2 ^ k))
    have hst : #(s \ t) ≤ 2 ^ k := by
      rw [Finset.card_sdiff_of_subset htSpec, htc]
      rw [pow_succ] at hs
      omega
    rw [← Finset.sum_sdiff htSpec, ← Nat.add_assoc]
    exact S.add_mem α ρ (l + k) _ _
      (ih _ hst fun i hi => hf i (Finset.mem_sdiff.mp hi).1)
      (ih _ (htc ▸ min_le_right _ _) fun i hi => hf i (htSpec hi))

private theorem LeveledWeightedFiltration.int_cast_mem_of_natAbs_le_pow_two (S : LeveledWeightedFiltration R M L) (m : ℤ) (k : ℕ) (hm : m.natAbs ≤ 2 ^ k) :
    (m : R) ∈ S.V 0 0 k := by
  have hn : ((m.natAbs : ℕ) : R) ∈ S.V 0 0 k := by
    have h := S.sum_mem_of_card_le_pow_two (fun _ : ℕ => (1 : R)) 0 0 0 k (range m.natAbs)
      (by rwa [Finset.card_range]) fun _ _ => S.one_mem
    simpa using h
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]
    exact hn
  · rw [h, Int.cast_neg, Int.cast_natCast]
    exact S.neg_mem _ _ _ _ hn

private theorem LeveledWeightedFiltration.prod_mem2 (S : LeveledWeightedFiltration R M L) {ι : Type} (g : ι → R)
    (a : ι → M → ℤ) (r : ι → ℝ) (l : ℕ) (s : Finset ι)
    (hg : ∀ i ∈ s, g i ∈ S.V (a i) (r i) l) :
    ∏ i ∈ s, g i ∈ S.V (∑ i ∈ s, a i) (∑ i ∈ s, r i) (#s * l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.one_mem
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj,
      Finset.card_insert_of_notMem hj, Nat.succ_mul, Nat.add_comm (#s * l)]
    exact S.mul_mem _ _ _ _ _ _ _ _ (hg j (mem_insert_self j s))
      (ih fun i hi => hg i (mem_insert_of_mem hi))

private theorem LeveledWeightedFiltration.det_mem (S : LeveledWeightedFiltration R M L) {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Matrix ι ι R) (α β : ι → M → ℤ) (ρ σ : ι → ℝ) (l : ℕ)
    (hDataZ : ∀ i j, Z i j ∈ S.V (α i + β j) (ρ i + σ j) l) :
    Z.det ∈ S.V (∑ i, (α i + β i)) (∑ i, (ρ i + σ i))
      (Fintype.card ι * (l + Fintype.card ι)) := by
  have hPointwise : ∀ τ : Equiv.Perm ι, Equiv.Perm.sign τ • ∏ i, Z (τ i) i ∈
      S.V (∑ i, (α i + β i)) (∑ i, (ρ i + σ i)) (Fintype.card ι * l) := by
    intro τ
    have e1 : ∑ i, (α (τ i) + β i) = ∑ i, (α i + β i) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp τ α]
    have e2 : ∑ i, (ρ (τ i) + σ i) = ∑ i, (ρ i + σ i) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp τ ρ]
    have hp : ∏ i, Z (τ i) i ∈
        S.V (∑ i, (α i + β i)) (∑ i, (ρ i + σ i)) (Fintype.card ι * l) := by
      rw [← e1, ← e2, ← Finset.card_univ]
      exact S.prod_mem2 (fun i => Z (τ i) i) (fun i => α (τ i) + β i)
        (fun i => ρ (τ i) + σ i) l univ fun i _ => hDataZ (τ i) i
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
    · rw [h, one_smul]
      exact hp
    · rw [h, Units.neg_smul, one_smul]
      exact S.neg_mem _ _ _ _ hp
  rw [Matrix.det_apply, Nat.mul_add]
  refine S.sum_mem_of_card_le_pow_two (fun τ : Equiv.Perm ι => Equiv.Perm.sign τ • ∏ i, Z (τ i) i)
    _ _ _ (Fintype.card ι * Fintype.card ι) univ ?_ fun τ _ => hPointwise τ
  rw [Finset.card_univ, Fintype.card_perm, pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem asymp_restriction_closure_bounds : SumIntDetClosure := by
  intro R M _ _ L S
  exact ⟨fun ι s f α ρ l k hs hf => S.sum_mem_of_card_le_pow_two f α ρ l k s hs hf,
    fun m k hm => S.int_cast_mem_of_natAbs_le_pow_two m k hm,
    fun ι _ _ Z α β ρ σ l hDataZ => S.det_mem Z α β ρ σ l hDataZ⟩

end ArithmeticResults.Curves2
