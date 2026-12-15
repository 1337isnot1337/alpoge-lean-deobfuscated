/- Reading edition
Selects one least input per squarefree polynomial value and bounds the resulting loss by
the degree, using equality of squarefree integers whose product is square.
-/

module
public import P.Consequences.S.SquarefreeValuesAndSquareClasses

@[expose] public section

namespace ArithmeticResults

open Polynomial PolynomialSieveBounds

private lemma nat_abs_squarefree_of_two_free {a : ℤ} (ha : IsPowerFree 2 a) :
    Squarefree a.natAbs := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  apply ha.2 x hx
  have : ((x * x : ℕ) : ℤ) ∣ a := Int.ofNat_dvd_left.mpr hdvd
  simpa [pow_two] using this

private lemma eq_of_two_free_mul_is_square {a b : ℤ} (ha : IsPowerFree 2 a)
    (hb : IsPowerFree 2 b) (hab : IsSquare (a * b)) : a = b := by
  obtain ⟨r, hr⟩ := hab
  have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha.1
  have hNatAbsBNeZero : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb.1
  have hr0 : r.natAbs ≠ 0 := by
    intro h
    rw [Int.natAbs_eq_zero.mp h, mul_zero] at hr
    exact mul_ne_zero ha.1 hb.1 hr
  have hNatAbsMulEqSquare : a.natAbs * b.natAbs = r.natAbs * r.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, hr]
  have hsa := nat_abs_squarefree_of_two_free ha
  have hBSpec := nat_abs_squarefree_of_two_free hb
  have habs : a.natAbs = b.natAbs := by
    apply Nat.eq_of_factorization_eq ha0 hNatAbsBNeZero
    intro p
    have h := congrArg (fun n : ℕ => n.factorization p) hNatAbsMulEqSquare
    simp only [Nat.factorization_mul ha0 hNatAbsBNeZero, Nat.factorization_mul hr0 hr0,
      Finsupp.add_apply] at h
    have h1 := hsa.natFactorization_le_one p
    have h2 := hBSpec.natFactorization_le_one p
    omega
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact h
  · exfalso
    have hABNonneg : 0 ≤ a * b := hr ▸ mul_self_nonneg r
    have hpos : 0 < b * b := mul_self_pos.mpr hb.1
    rw [h] at hABNonneg
    linarith [neg_mul b b]

private lemma eval_fiber_card_le_nat_degree {f : ℤ[X]} (hDegPos25 : 1 ≤ f.natDegree)
    (A : Finset ℕ) (v : ℤ) :
    (A.filter fun m : ℕ => f.eval (m : ℤ) = v).card ≤ f.natDegree := by
  classical
  have hSubConstNeZero : f - C v ≠ 0 := by
    intro h
    have : (f - C v).natDegree = f.natDegree := natDegree_sub_C
    rw [h, natDegree_zero] at this
    omega
  calc (A.filter fun m : ℕ => f.eval (m : ℤ) = v).card
      = ((A.filter fun m : ℕ => f.eval (m : ℤ) = v).image (fun m : ℕ => (m : ℤ))).card :=
        (Finset.card_image_of_injective _ Nat.cast_injective).symm
    _ ≤ (f - C v).roots.toFinset.card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
        have hEvalMEqV := (Finset.mem_filter.mp hm).2
        rw [Multiset.mem_toFinset, mem_roots hSubConstNeZero, IsRoot.def, eval_sub, eval_C, hEvalMEqV, sub_self]
    _ ≤ (f - C v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f - C v).natDegree := card_roots' _
    _ = f.natDegree := natDegree_sub_C

private lemma card_le_mul_least_representatives {T : Finset ℕ} {g : ℕ → ℤ} {D : ℕ}
    (hFiberCard9 : ∀ v : ℤ, (T.filter fun m => g m = v).card ≤ D) :
    T.card ≤ D * (T.filter fun n => ∀ m ∈ T, g m = g n → n ≤ m).card := by
  classical
  set s := T.filter fun n => ∀ m ∈ T, g m = g n → n ≤ m
  have hsub : T ⊆ s.biUnion fun n => T.filter fun m => g m = g n := by
    intro m hm
    set F := T.filter fun k => g k = g m
    have hF : F.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
    have hk := Finset.min'_mem F hF
    have hKMemBase := (Finset.mem_filter.mp hk).1
    have hKFilterCondition := (Finset.mem_filter.mp hk).2
    refine Finset.mem_biUnion.mpr ⟨F.min' hF, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨hKMemBase, fun m' hm' hg => ?_⟩
      exact Finset.min'_le F m' (Finset.mem_filter.mpr ⟨hm', hg.trans hKFilterCondition⟩)
    · exact Finset.mem_filter.mpr ⟨hm, hKFilterCondition.symm⟩
  calc T.card ≤ (s.biUnion fun n => T.filter fun m => g m = g n).card :=
        Finset.card_le_card hsub
    _ ≤ s.card * D := Finset.card_biUnion_le_card_mul _ _ _ fun n _ => hFiberCard9 (g n)
    _ = D * s.card := Nat.mul_comm _ _

open scoped Classical in
theorem square_class_count_of_two_free_count : SquarefreeCountToSquareClassCount := by
  intro N₀ D hL f hsep hDegPos25 H hH hfix N hN₀
  set T := (Finset.Icc 1 N).filter fun n : ℕ => IsPowerFree 2 (f.eval (n : ℤ))
  set s : Finset ℕ :=
    T.filter fun n : ℕ => ∀ m : ℕ, m ∈ T → f.eval (m : ℤ) = f.eval (n : ℤ) → n ≤ m
  have hSSubsetT : s ⊆ T := Finset.filter_subset _ _
  have hTSubsetIcc : T ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hEvalPropertyOnS : ∀ n : ℕ, n ∈ s → IsPowerFree 2 (f.eval (n : ℤ)) := fun n hn =>
    (Finset.mem_filter.mp (hSSubsetT hn)).2
  have hcard : T.card ≤ f.natDegree * s.card :=
    card_le_mul_least_representatives fun v => eval_fiber_card_le_nat_degree hDegPos25 T v
  refine ⟨s, hSSubsetT.trans hTSubsetIcc, ?_, fun n hn => (hEvalPropertyOnS n hn).1, ?_⟩
  · have hd : (0 : ℝ) < f.natDegree := by exact_mod_cast hDegPos25
    have h1 : (N : ℝ) / D f.natDegree H ≤ T.card := hL f hsep H hH hfix N hN₀
    have h2 : (T.card : ℝ) ≤ f.natDegree * s.card := by exact_mod_cast hcard
    change ((N : ℝ) / ((f.natDegree * D f.natDegree H : ℕ) : ℝ)) ≤ s.card
    rw [Nat.cast_mul, mul_comm, ← div_div, div_le_iff₀ hd]
    linarith
  · intro m hm n hn hmn hsq
    have heq := eq_of_two_free_mul_is_square (hEvalPropertyOnS m hm) (hEvalPropertyOnS n hn) hsq
    have hMFilterCondition := (Finset.mem_filter.mp hm).2
    have hnMinimal := (Finset.mem_filter.mp hn).2
    exact hmn (le_antisymm (hMFilterCondition n (hSSubsetT hn) heq.symm) (hnMinimal m (hSSubsetT hm) heq))

end ArithmeticResults
