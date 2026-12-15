/- Reading edition
P.M90788 · Counting a set through its hits along arithmetic progressions

Let a be an integer and let H, J, j and l be natural numbers with l positive. The numbers H, J
and j may be zero. Let S be a finite set of integers in the interval a < s ≤ a + H. For each
integer m count the hits

  c(m) = number of i with 0 ≤ i < J and m + i l ∈ S.

Let E be the number of m with a − J l < m ≤ a + H and c(m) > j. Then

  J |S| ≤ j (H + J l) + J E.

For each i < J, every s in S is hit from exactly one starting point, m = s − i l, and this m
lies in the interval a − J l < m ≤ a + H (lines 10–24). Summing over i shows that the c(m) with
m in this interval add up to at least J |S| (lines 30–36). The interval contains H + J l
integers (lines 37–40). Starting points with c(m) ≤ j contribute at most j each, and the other
E starting points contribute at most J each (lines 41–54).

For J > 0, dividing by J gives |S| ≤ (j/J) H + j l + E. The first term is small compared with H
when J is large compared with j, and the second when H is large compared with j l. P.M50122
takes for S the integers m in an interval with f(m) divisible by the square of a large prime.
There the threshold for N, together with P.M82597, shows that c(m) > j happens only when some
f(m + i l) with i < J is zero. This bounds E.
-/

module
public import P.Consequences.P.PowerFreeDensityImplicationChain

@[expose] public section

namespace ArithmeticResults.PolynomialSieveBounds

open Finset

private theorem card_le_card_shifted_hits (S : Finset ℤ) (a : ℤ) (H l J i : ℕ) (hi : i < J)
    (hS : S ⊆ Ioc a (a + H)) :
    #S ≤
      #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) | m + ((i * l : ℕ) : ℤ) ∈ S} := by
  refine card_le_card_of_injOn (fun s => s - ((i * l : ℕ) : ℤ)) ?_ ?_
  · intro s hs
    have h := hS hs
    rw [mem_Ioc] at h
    have hShiftLe : ((i * l : ℕ) : ℤ) ≤ ((J * l : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right l hi.le
    have h0 : (0 : ℤ) ≤ ((i * l : ℕ) : ℤ) := Int.natCast_nonneg _
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc, sub_add_cancel]
    exact ⟨⟨by linarith, by linarith⟩, hs⟩
  · intro x _ y _ h
    simpa using h

theorem shift_hit_double_count_bound : ArithmeticProgressionCountingBound := by
  intro S a H l J j _ hS
  set M := Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) with hMDef
  set c : ℤ → ℕ := fun m => #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} with hc
  have hJCardLe : J * #S ≤ ∑ m ∈ M, c m := by
    calc J * #S = ∑ _i ∈ range J, #S := by simp
      _ ≤ ∑ i ∈ range J, #{m ∈ M | m + ((i * l : ℕ) : ℤ) ∈ S} :=
        sum_le_sum fun i hi => card_le_card_shifted_hits S a H l J i (mem_range.mp hi) hS
      _ = ∑ m ∈ M, c m := by
        simp only [hc, card_filter]
        exact sum_comm
  have hM : #M = H + J * l := by
    have h : a + (H : ℤ) - (a - ((J * l : ℕ) : ℤ)) = ((H + J * l : ℕ) : ℤ) := by
      push_cast; ring
    rw [hMDef, Int.card_Ioc, h, Int.toNat_natCast]
  have hsplit := (sum_filter_add_sum_filter_not M (fun m => j < c m) c).symm
  have hLargeSum : ∑ m ∈ M with j < c m, c m ≤ #{m ∈ M | j < c m} * J := by
    have := sum_le_card_nsmul (M.filter fun m => j < c m) c J fun m _ =>
      (card_filter_le _ _).trans (card_range J).le
    simpa [smul_eq_mul] using this
  have hSmallSum : ∑ m ∈ M with ¬ j < c m, c m ≤ #M * j := by
    have := sum_le_card_nsmul (M.filter fun m => ¬ j < c m) c j fun m hm =>
      Nat.le_of_not_lt (mem_filter.mp hm).2
    calc _ ≤ #{m ∈ M | ¬ j < c m} * j := by simpa [smul_eq_mul] using this
      _ ≤ #M * j := Nat.mul_le_mul_right _ (card_filter_le _ _)
  rw [hM] at hSmallSum
  have hLargeSumLe : ∑ m ∈ M with j < c m, c m ≤
      #{m ∈ M | j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} * J := hLargeSum
  nlinarith [hJCardLe, hsplit, hLargeSumLe, hSmallSum]

end ArithmeticResults.PolynomialSieveBounds
