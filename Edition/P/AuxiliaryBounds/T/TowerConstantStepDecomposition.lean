/- Reading edition
Telescopes interval indicators, proves monotonicity and bounds for binomial tower terms,
finds threshold indices, and writes tower sums as step functions over monotone exponential
breakpoints.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridLevelScales

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates

namespace TowerStepFunctions

theorem sum_Ioc_indicator_telescope {x : ℕ → ℝ} (hx : Monotone x) {a b : ℕ} (hab : a ≤ b) (μ : ℝ) :
    ∑ i ∈ Finset.Ico a b, (Set.Ioc (x i) (x (i + 1))).indicator (1 : ℝ → ℝ≥0) μ =
      (Set.Ioc (x a) (x b)).indicator (1 : ℝ → ℝ≥0) μ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih, ← Set.Ioc_union_Ioc_eq_Ioc (hx hab) (hx b.le_succ),
      Set.indicator_union_of_disjoint (Set.Ioc_disjoint_Ioc_of_le le_rfl)]

end TowerStepFunctions

namespace TowerConstants2
variable {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L)

theorem tensorPowBinomTerm_mono {i j : ℕ} (hij : i ≤ j) (hj : j < L) : t.tensorPowBinomTerm i ≤ t.tensorPowBinomTerm j := by
  unfold tensorPowBinomTerm
  rw [t.flat i (lt_of_le_of_lt hij hj), t.flat j hj]
  exact Nat.sub_le_sub_left (t.anti (by omega)) _

theorem tensorPowBinomTerm_le_n (i : ℕ) : t.tensorPowBinomTerm i ≤ t.n :=
  (Nat.sub_le _ _).trans (t.anti (Nat.zero_le i))

theorem exists_threshold_index (d : ℕ) : ∃ a ≤ L, ∀ i < L, (d < t.tensorPowBinomTerm i ↔ a ≤ i) := by
  classical
  have h : ∃ i, L ≤ i ∨ d < t.tensorPowBinomTerm i := ⟨L, Or.inl le_rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h (Or.inl le_rfl), fun i hi => ⟨fun hd => Nat.find_min' h (Or.inr hd),
    fun hai => ?_⟩⟩
  rcases Nat.find_spec h with hL | hd
  · omega
  · exact lt_of_lt_of_le hd (t.tensorPowBinomTerm_mono hai hi)

end TowerConstants2

theorem TowerConstants2.exists_monotone_breakpoints {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) {n' : ℕ} (hn : t.n ≤ n')
    (hL : L ≤ g.K) :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, ∃ i ≤ L, p d = g.β * Real.exp (i * g.η)) ∧
      p n' = g.scaledLevel2 L ∧
      t.truncatedDifferenceProfile L = ∑ d ∈ Finset.range n', glue2 (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  classical
  choose a hALe9 ha using t.exists_threshold_index
  set x : ℕ → ℝ := fun i => g.β * Real.exp (i * g.η) with hxDef
  have hx : Monotone x := fun i j hij =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) g.eta_pos.le)) g.beta_pos.le
  have haMonotone : Monotone a := by
    intro d d' hdd'
    by_cases h : a d' < L
    · exact (ha d (a d') h).mp (lt_of_le_of_lt hdd' ((ha d' (a d') h).mpr le_rfl))
    · exact (hALe9 d).trans (not_lt.mp h)
  have haAtNPrimeEqL : a n' = L := by
    refine le_antisymm (hALe9 n') (not_lt.mp fun h => ?_)
    have h1 := (ha n' (a n') h).mpr le_rfl
    have h2 := t.tensorPowBinomTerm_le_n (a n')
    omega
  have hXCompAMonotone : Monotone fun d => x (a d) := hx.comp haMonotone
  have hTensorEqIoc : ∀ i, g.windowBand i = Set.Ioc (x i) (x (i + 1)) := fun i => by
    simp [ExtendedGridPoint.windowBand, x]
  refine ⟨fun d => x (a d), hXCompAMonotone, fun d => ?_, fun d => ⟨a d, hALe9 d, rfl⟩, ?_, ?_⟩
  · simpa [x] using hx (Nat.zero_le (a d))
  · show x (a n') = _
    rw [haAtNPrimeEqL]
    rfl
  · funext m μ
    have hL' : t.truncatedDifferenceProfile L m μ = (Set.Ioc (x (a m)) (x L)).indicator (1 : ℝ → ℝ≥0) μ := by
      simp only [TowerConstants2.truncatedDifferenceProfile]
      rw [← Finset.sum_filter]
      have hs : (Finset.range L).filter (fun i => m < t.tensorPowBinomTerm i) = Finset.Ico (a m) L := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hi, hm⟩
          exact ⟨(ha m i hi).mp hm, hi⟩
        · rintro ⟨hai, hi⟩
          exact ⟨hi, (ha m i hi).mpr hai⟩
      rw [hs]
      simp only [hTensorEqIoc]
      exact TowerStepFunctions.sum_Ioc_indicator_telescope hx (hALe9 m) μ
    rw [hL']
    simp only [Finset.sum_apply, glue2, ite_apply, Pi.zero_apply]
    rw [← Finset.sum_filter]
    have hs : (Finset.range n').filter (fun d => m < d + 1) = Finset.Ico m n' := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hs]
    by_cases hmn : m ≤ n'
    · rw [TowerStepFunctions.sum_Ioc_indicator_telescope hXCompAMonotone hmn μ, haAtNPrimeEqL]
    · have ham : a m = L := le_antisymm (hALe9 m) (haAtNPrimeEqL ▸ haMonotone (by omega))
      rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, ham]
      simp

end ZeroEstimates
