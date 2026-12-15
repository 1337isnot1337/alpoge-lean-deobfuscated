/- Reading edition
Combines a bound for small starting points with counts for each exact squarefree gap and
an inverse square estimate to control the moment tail.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentStatements

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace LargeGapTailFromHyps

theorem gap_power_ratio_le_inv_sq (a : ℕ) {g : ℝ} (hg : 2 ≤ g) :
    g ^ a / (g - 1) ^ (a + 2) ≤ 2 ^ (a + 2) / g ^ 2 := by
  rw [div_le_div_iff₀ (pow_pos (by linarith) _) (pow_pos (by linarith) _)]
  calc g ^ a * g ^ 2 = g ^ (a + 2) := by ring
    _ ≤ (2 * (g - 1)) ^ (a + 2) := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = 2 ^ (a + 2) * (g - 1) ^ (a + 2) := mul_pow _ _ _

theorem small_start_gap_moment_le (hb : SquarefreeGapBounds) {a x₀ : ℕ} {A : ℝ} (hNonneg : 0 < A) (hA : A ≤ a)
    (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m ∧ m < x₀) :
    ∑ m ∈ s, (nextSquarefreeGap m : ℝ) ^ A ≤ (x₀ : ℝ) ^ (a + 1) := by
  have hPointwise : ∀ m ∈ s, (nextSquarefreeGap m : ℝ) ^ A ≤ (x₀ : ℝ) ^ a := by
    intro m hm
    obtain ⟨h1, hlt⟩ := hs m hm
    have hx : (1 : ℝ) ≤ x₀ := by exact_mod_cast (show 1 ≤ x₀ by omega)
    have hg : (nextSquarefreeGap m : ℝ) ≤ x₀ := by exact_mod_cast (hb m h1).2.trans hlt.le
    calc (nextSquarefreeGap m : ℝ) ^ A ≤ (x₀ : ℝ) ^ A := Real.rpow_le_rpow (Nat.cast_nonneg _) hg hNonneg.le
      _ ≤ (x₀ : ℝ) ^ (a : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hA
      _ = (x₀ : ℝ) ^ a := Real.rpow_natCast _ _
  have hcard : s.card ≤ x₀ := by
    calc s.card ≤ (Finset.range x₀).card :=
          Finset.card_le_card fun m hm => Finset.mem_range.mpr (hs m hm).2
      _ = x₀ := Finset.card_range _
  calc ∑ m ∈ s, (nextSquarefreeGap m : ℝ) ^ A ≤ s.card • (x₀ : ℝ) ^ a := Finset.sum_le_card_nsmul _ _ _ hPointwise
    _ = (s.card : ℝ) * (x₀ : ℝ) ^ a := nsmul_eq_mul _ _
    _ ≤ (x₀ : ℝ) * (x₀ : ℝ) ^ a := by gcongr
    _ = (x₀ : ℝ) ^ (a + 1) := (pow_succ' _ _).symm

theorem exact_gap_card_le {c : ℕ → ℕ → ℕ} (parameter_bound : LongRunCountBound c)
    (hiff : NextSquarefreeGapCharacterization) {a N g : ℕ} (hg : 2 ≤ g) (s : Finset ℕ)
    (hs : ∀ m ∈ s, gapBaseConstant c (a + 2) ≤ m ∧ m ≤ N ∧ Squarefree m ∧ nextSquarefreeGap m = g) :
    (s.card : ℝ) ≤ 2 * (gapMomentFactor (a + 2) : ℝ) * N / ((g : ℝ) - 1) ^ (a + 2) := by
  have key := parameter_bound (a + 2) (by omega) N (g - 1) (by omega)
  have hsub : (s : Set ℕ) ⊆ {m : ℕ | gapBaseConstant c (a + 2) ≤ m ∧ m ≤ N ∧ Squarefree m ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ g - 1 → ¬ Squarefree (m + i)} := by
    intro m hm
    obtain ⟨h1, h2, h3, h4⟩ := hs m hm
    exact ⟨h1, h2, h3, fun i hi1 hDivUpper => ((hiff m g (by omega)).mp h4).2 i hi1 (by omega)⟩
  have hfin : {m : ℕ | gapBaseConstant c (a + 2) ≤ m ∧ m ≤ N ∧ Squarefree m ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ g - 1 → ¬ Squarefree (m + i)}.Finite :=
    (Set.finite_Iic N).subset fun m hm => hm.2.1
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at hle
  have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
  rw [hcast] at key
  exact (Nat.cast_le.mpr hle).trans key

end LargeGapTailFromHyps

open LargeGapTailFromHyps in
theorem gap_moment_tail_of_gap_count : LargeGapTailFromHyps := by
  intro c parameter_bound hiff hb hinv a A hNonneg hA G N hG
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun m => m < gapBaseConstant c (a + 2))]
  apply add_le_add
  · refine small_start_gap_moment_le hb hNonneg hA _ fun m hm => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.1.1.1, hm.2⟩
  set L := ((Finset.Icc 1 N).filter fun m => Squarefree m ∧ G < nextSquarefreeGap m).filter
    fun m => ¬ m < gapBaseConstant c (a + 2) with hL
  have hmem : ∀ m ∈ L, 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ G < nextSquarefreeGap m ∧
      gapBaseConstant c (a + 2) ≤ m := by
    intro m hm
    simp only [hL, Finset.mem_filter, Finset.mem_Icc, not_lt] at hm
    exact ⟨hm.1.1.1, hm.1.1.2, hm.1.2.1, hm.1.2.2, hm.2⟩
  have hmaps : ∀ m ∈ L, nextSquarefreeGap m ∈ Finset.Ioc G N := by
    intro m hm
    obtain ⟨h1, h2, -, h4, -⟩ := hmem m hm
    exact Finset.mem_Ioc.mpr ⟨h4, (hb m h1).2.trans h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set K : ℝ := 2 * (gapMomentFactor (a + 2) : ℝ) * N with hK
  have hK0 : 0 ≤ K := by positivity
  have hFiberCard3 : ∀ g ∈ Finset.Ioc G N,
      ∑ m ∈ L with nextSquarefreeGap m = g, (nextSquarefreeGap m : ℝ) ^ A ≤ 2 ^ (a + 2) * K * (1 / (g : ℝ) ^ 2) := by
    intro g hg
    have hg2 : 2 ≤ g := by have := (Finset.mem_Ioc.mp hg).1; omega
    have hgAux : (2 : ℝ) ≤ g := by exact_mod_cast hg2
    rw [Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2], Finset.sum_const,
      nsmul_eq_mul]
    have hcard := exact_gap_card_le parameter_bound hiff (a := a) (N := N) hg2
      (L.filter fun m => nextSquarefreeGap m = g) fun m hm => by
        obtain ⟨hLogQLe, hProductBound3⟩ := Finset.mem_filter.mp hm
        obtain ⟨-, h2, h3, -, h5⟩ := hmem m hLogQLe
        exact ⟨h5, h2, h3, hProductBound3⟩
    have hPowBound8 : (g : ℝ) ^ A ≤ (g : ℝ) ^ a := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hA
    calc ((L.filter fun m => nextSquarefreeGap m = g).card : ℝ) * (g : ℝ) ^ A
        ≤ K / ((g : ℝ) - 1) ^ (a + 2) * (g : ℝ) ^ a :=
          mul_le_mul hcard hPowBound8 (by positivity) (div_nonneg hK0 (pow_nonneg (by linarith) _))
      _ = K * ((g : ℝ) ^ a / ((g : ℝ) - 1) ^ (a + 2)) := by ring
      _ ≤ K * (2 ^ (a + 2) / (g : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (gap_power_ratio_le_inv_sq a hgAux) hK0
      _ = 2 ^ (a + 2) * K * (1 / (g : ℝ) ^ 2) := by ring
  have hGBound4 : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have htail := hinv G hGBound4 (Finset.Ioc G N) fun g hg => by
    exact_mod_cast (Finset.mem_Ioc.mp hg).1
  calc ∑ g ∈ Finset.Ioc G N, ∑ m ∈ L with nextSquarefreeGap m = g, (nextSquarefreeGap m : ℝ) ^ A
      ≤ ∑ g ∈ Finset.Ioc G N, 2 ^ (a + 2) * K * (1 / (g : ℝ) ^ 2) := Finset.sum_le_sum hFiberCard3
    _ = 2 ^ (a + 2) * K * ∑ g ∈ Finset.Ioc G N, 1 / (g : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 ^ (a + 2) * K * (2 / G) := mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 2 ^ (a + 3) * (2 * (gapMomentFactor (a + 2) : ℝ)) * N / G := by rw [hK]; ring

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
