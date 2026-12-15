/- Reading edition
Shows that finitely many k-free values bound every interval count, then deduces by
contradiction that positive power-free density yields infinitely many k-free polynomial
values.
-/

module

public import P.Consequences.P.PowerFreeValueDensityReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults

open Polynomial Finset

open scoped Classical in
private lemma powerFreeIntervalCount_le_card_of_finite {f : ℤ[X]} {k : ℕ}
    (hfin : {m : ℤ | IsPowerFree k (f.eval m)}.Finite) (N H : ℕ) :
    powerFreeIntervalCount f k N H ≤ hfin.toFinset.card := by
  unfold powerFreeIntervalCount
  apply Finset.card_le_card
  intro m hm
  rw [Finset.mem_filter] at hm
  simpa using hm.2

theorem infinite_powerFree_of_positive_density : InfinitePowerFreeOfPositiveDensity := by
  intro hLatticeNorm hpos f hf k hk hloc
  have hc : 0 < univariatePowerFreeDensity f k := (hpos f hf k hk).2 hloc
  by_contra hinf
  have hfin : {m : ℤ | IsPowerFree k (f.eval m)}.Finite := Set.not_infinite.mp hinf
  obtain ⟨N₀, hN₀⟩ := hLatticeNorm f hf k hk 1 one_pos (univariatePowerFreeDensity f k / 2) (half_pos hc)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * (hfin.toFinset.card : ℝ) / univariatePowerFreeDensity f k)
  set N := max N₀ M with hN
  have hbound := hN₀ N N (le_max_left _ _) (by rw [Real.rpow_one]) le_rfl
  have hCount : (powerFreeIntervalCount f k N N : ℝ) ≤ hfin.toFinset.card := by
    exact_mod_cast powerFreeIntervalCount_le_card_of_finite hfin N N
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast le_max_right N₀ M
  have hLow4 := (abs_le.mp hbound).1
  rw [div_lt_iff₀ hc] at hM
  nlinarith

end ArithmeticResults
