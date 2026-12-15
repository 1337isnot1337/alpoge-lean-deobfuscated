/- Reading edition
Combines witnesses involving distinct prime squares with congruence counts and reciprocal
square estimates to bound long squarefree gaps starting in a dyadic interval.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults

namespace DyadicGapTailReduction

def squarefreeGapStarts (x t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc x (2 * x)).filter
    (fun m => Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i))

theorem mem_squarefreeGapStarts {x t m : ℕ} :
    m ∈ squarefreeGapStarts x t ↔
      x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i) := by
  unfold squarefreeGapStarts
  simp only [Finset.mem_filter, Finset.mem_Icc, and_assoc]

theorem gap_starts_ncard_eq_card (x t : ℕ) :
    {m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard = (squarefreeGapStarts x t).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_squarefreeGapStarts]

theorem gap_starts_card_le_twice (x t : ℕ) (hx : 1 ≤ x) : (squarefreeGapStarts x t).card ≤ 2 * x := by
  have h : squarefreeGapStarts x t ⊆ Finset.Icc x (2 * x) := fun m hm => by
    rw [mem_squarefreeGapStarts] at hm
    exact Finset.mem_Icc.2 ⟨hm.1, hm.2.1⟩
  have := Finset.card_le_card h
  rw [Nat.card_Icc] at this
  omega

theorem add_lt_of_lt_of_mem_squarefree_gap_starts {x t m m' : ℕ} (hm : m ∈ squarefreeGapStarts x t) (hm' : m' ∈ squarefreeGapStarts x t)
    (h : m < m') : m + t < m' := by
  rw [mem_squarefreeGapStarts] at hm hm'
  by_contra hc
  exact hm.2.2.2 (m' - m) (by omega) (by omega) (by rw [Nat.add_sub_cancel' h.le]; exact hm'.2.2.1)

theorem prime_le_prod_prime_squares {k : ℕ} (p : Fin k → ℕ) (hp : ∀ j, (p j).Prime) (j : Fin k) :
    p j ≤ ∏ i, p i ^ 2 :=
  (Nat.le_self_pow two_ne_zero (p j)).trans
    (Finset.single_le_prod (fun i _ => Nat.one_le_pow _ _ (hp i).pos) (Finset.mem_univ j))

theorem gap_starts_card_le_of_witnesses (hBaseCondition : SquarefreeGapLengthBound) (hAuxiliaryBound : PrimeSquareCongruenceCount)
    (hInv : ReciprocalSquareTailBound) (k x₀ t₀ : ℕ)
    (hB : ∀ x t m : ℕ, x₀ ≤ x → t₀ ≤ t → x ≤ m → m ≤ 2 * x →
      (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
        ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
          (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
          ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j)
    (x t : ℕ) (hx₀ : x₀ ≤ x) (hx : 1 ≤ x) (ht₀ : t₀ ≤ t) (ht : 10 ≤ t) :
    ((squarefreeGapStarts x t).card : ℝ) ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k := by
  classical
  set S := squarefreeGapStarts x t
  have hRepresentation10 : ∀ m : ℕ, ∃ (n : ℕ) (a p : Fin k → ℕ), m ∈ S →
      m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j := by
    intro m
    by_cases hm : m ∈ S
    · have hm' := mem_squarefreeGapStarts.1 hm
      obtain ⟨n, a, p, h⟩ := hB x t m hx₀ ht₀ hm'.1 hm'.2.1 hm'.2.2.2
      exact ⟨n, a, p, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hm⟩
  choose n a p hDistinct4 using hRepresentation10
  let T : Finset ℕ := (Finset.Icc 1 x).filter (fun q => t < 10 * q)
  let A : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ => Finset.range (60 * k))
  let P : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ => T)
  have hmaps : ∀ m ∈ S, (a m, p m) ∈ A ×ˢ P := by
    intro m hm
    obtain ⟨-, -, ha, hp, -, htp, hProductSqBound, -⟩ := hDistinct4 m hm
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (ha j),
      Fintype.mem_piFinset.2 fun j => Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(hp j).pos, ?_⟩, htp j⟩⟩
    exact (prime_le_prod_prime_squares (p m) hp j).trans hProductSqBound
  have hFiberSum : ∀ ap ∈ A ×ˢ P,
      ((S.filter (fun m => (a m, p m) = ap)).card : ℝ) ≤ 5 * x / ∏ j, (ap.2 j : ℝ) ^ 2 := by
    rintro ⟨a₀, p₀⟩ -
    set F := S.filter (fun m => (a m, p m) = (a₀, p₀))
    rcases F.eq_empty_or_nonempty with hE | ⟨m₀, hm₀⟩
    · rw [hE, Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨hMZeroMem, hFilterProp⟩ := Finset.mem_filter.1 hm₀
    obtain ⟨-, -, -, hp, hinj, -, hProductSqBound, -⟩ := hDistinct4 m₀ hMZeroMem
    simp only [Prod.mk.injEq] at hFilterProp
    rw [hFilterProp.2] at hp hinj hProductSqBound
    have hQ : 1 ≤ ∏ j, p₀ j ^ 2 := Finset.one_le_prod fun j _ => Nat.one_le_pow _ _ (hp j).pos
    have hCount : F.card ≤
        {n' : ℕ | x ≤ n' ∧ n' ≤ x + 3 * x ∧ ∀ i, p₀ i ^ 2 ∣ n' + a₀ i}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn n ?_ ?_
        ((Set.finite_Icc x (x + 3 * x)).subset fun n' hn' => ⟨hn'.1, hn'.2.1⟩)
      · intro m hm
        obtain ⟨hPowLeS, hmError⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
        simp only [Prod.mk.injEq] at hmError
        obtain ⟨hlt, hle, -, -, -, -, -, hdvd⟩ := hDistinct4 m hPowLeS
        have hm' := mem_squarefreeGapStarts.1 hPowLeS
        have htm := hBaseCondition m t (hx.trans hm'.1) hm'.2.2.2
        refine ⟨by omega, by omega, fun i => ?_⟩
        rw [← hmError.1, ← hmError.2]
        exact hdvd i
      · intro m hm m' hm' hnn
        have hPowLeS := (Finset.mem_filter.1 (Finset.mem_coe.1 hm)).1
        have hMemRange9 := (Finset.mem_filter.1 (Finset.mem_coe.1 hm')).1
        have h1 := hDistinct4 m hPowLeS
        have h2 := hDistinct4 m' hMemRange9
        rcases lt_trichotomy m m' with hlt | heq | hgt
        · have := add_lt_of_lt_of_mem_squarefree_gap_starts hPowLeS hMemRange9 hlt
          omega
        · exact heq
        · have := add_lt_of_lt_of_mem_squarefree_gap_starts hMemRange9 hPowLeS hgt
          omega
    have hComponents := hAuxiliaryBound k p₀ a₀ x (3 * x) hp hinj
    have hQx : ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) ≤ x := by exact_mod_cast hProductSqBound
    have hQLower : (1 : ℝ) ≤ ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) := by exact_mod_cast hQ
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have hQPos : (0 : ℝ) < ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) := by linarith
    have hMainBound : ((3 * x : ℕ) + 1 : ℝ) / ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) + 1 ≤
        5 * x / ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) := by
      rw [div_add_one hQPos.ne', div_le_div_iff_of_pos_right hQPos]
      push_cast at hQx ⊢
      linarith
    calc (F.card : ℝ) ≤ _ := by exact_mod_cast hCount
      _ ≤ _ := hComponents
      _ ≤ _ := hMainBound
      _ = 5 * x / ∏ j, (p₀ j : ℝ) ^ 2 := by push_cast; rfl
  have hT : ∑ q ∈ T, 1 / (q : ℝ) ^ 2 ≤ 20 / (t : ℝ) := by
    have htLower : (1 : ℝ) ≤ (t : ℝ) / 10 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : 1 * 10 ≤ t)
    have := hInv ((t : ℝ) / 10) htLower T fun q hq => by
      have := (Finset.mem_filter.1 hq).2
      rw [div_lt_iff₀ (by norm_num)]
      exact_mod_cast (by omega : t < q * 10)
    calc _ ≤ 2 / ((t : ℝ) / 10) := this
      _ = 20 / (t : ℝ) := by field_simp; ring
  have hSumNonnegPrime2 : 0 ≤ ∑ q ∈ T, 1 / (q : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ∑ ap ∈ A ×ˢ P, 5 * (x : ℝ) / ∏ j, (ap.2 j : ℝ) ^ 2 =
      (60 * k : ℝ) ^ k * (5 * x * (∑ q ∈ T, 1 / (q : ℝ) ^ 2) ^ k) := by
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_const]
    simp only [A, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    congr 1
    simp only [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.mul_sum]
    congr 1
    simp only [P]
    rw [← Finset.prod_univ_sum (t := fun _ => T) (f := fun _ q => ((q : ℝ) ^ 2)⁻¹),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul]
  have hPos12 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  calc ((S.card : ℕ) : ℝ) = ∑ ap ∈ A ×ˢ P, ((S.filter (fun m => (a m, p m) = ap)).card : ℝ) := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        push_cast
        rfl
    _ ≤ ∑ ap ∈ A ×ˢ P, 5 * (x : ℝ) / ∏ j, (ap.2 j : ℝ) ^ 2 := Finset.sum_le_sum hFiberSum
    _ = (60 * k : ℝ) ^ k * (5 * x * (∑ q ∈ T, 1 / (q : ℝ) ^ 2) ^ k) := hsum
    _ ≤ (60 * k : ℝ) ^ k * (5 * x * (20 / t) ^ k) := by gcongr
    _ = 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k := by
        rw [div_pow, mul_pow (20 : ℝ)]
        field_simp

end DyadicGapTailReduction

open DyadicGapTailReduction in
theorem dyadic_gap_bound_of_prime_witnesses : DyadicGapTailReduction := by
  intro hB hBaseCondition hAuxiliaryBound hInv k hk
  obtain ⟨x₀, t₀, hB⟩ := hB k hk
  refine ⟨max (2 * ((max t₀ 10 : ℕ) : ℝ) ^ k) (5 * (20 * (60 * k : ℝ)) ^ k), max x₀ 1, ?_⟩
  intro x t hx ht
  have hx1 : 1 ≤ x := le_of_max_le_right hx
  rw [gap_starts_ncard_eq_card]
  have htPos : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  have hxNonneg : (0 : ℝ) ≤ x := by positivity
  by_cases hTMul : max t₀ 10 ≤ t
  · calc _ ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k :=
          gap_starts_card_le_of_witnesses hBaseCondition hAuxiliaryBound hInv k x₀ t₀ hB x t (le_of_max_le_left hx) hx1
            (le_of_max_le_left hTMul) (le_of_max_le_right hTMul)
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hc : ((squarefreeGapStarts x t).card : ℝ) ≤ 2 * x := by
      exact_mod_cast gap_starts_card_le_twice x t hx1
    have hStrictAtK : (t : ℝ) ^ k ≤ ((max t₀ 10 : ℕ) : ℝ) ^ k := by
      gcongr
      exact_mod_cast (by omega : t ≤ max t₀ 10)
    calc _ ≤ (2 * x : ℝ) := hc
      _ ≤ 2 * ((max t₀ 10 : ℕ) : ℝ) ^ k * x / (t : ℝ) ^ k := by
          rw [le_div_iff₀ htPos]
          nlinarith
      _ ≤ _ := by gcongr; exact le_max_left _ _

end ArithmeticCore.ExplicitTowerInstances
