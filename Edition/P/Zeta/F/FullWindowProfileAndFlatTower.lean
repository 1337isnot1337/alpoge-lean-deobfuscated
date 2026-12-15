/- Reading edition
Defines the profile summing all shell indicators, computes its self-energy and total
weight as depth times total ratio, and realises it from a flat constant tower.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.G.GridLayerStepIntegrals
public import P.ZeroEstimates.A.AdmissibleScaleHypotheses

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.FullWindowProfiles

open ZeroEstimates ZeroEstimates.ShiftedStep

abbrev fullWindowProfile (g : ExtendedGridPoint) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  ZeroEstimates.Cone.prefixProfile n fun μ => ∑ i ∈ Finset.range g.K, (g.schemeTensor i).indicator 1 μ

theorem coe_sum_shell_indicator (g : ExtendedGridPoint) (μ : ℝ) :
    ((∑ i ∈ Finset.range g.K, (g.schemeTensor i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = shellStep g (fun _ => 1) μ := by
  unfold shellStep
  rw [NNReal.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_indicator_one_nnreal, one_mul]

theorem shellStep_mul_self (g : ExtendedGridPoint) (μ : ℝ) :
    shellStep g (fun _ => 1) μ * shellStep g (fun _ => 1) μ = shellStep g (fun _ => 1) μ := by
  unfold shellStep
  by_cases h : ∃ j ∈ Finset.range g.K, μ ∈ g.schemeTensor j
  · obtain ⟨j, hj, hμ⟩ := h
    have h1 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.schemeTensor i).indicator 1 μ = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [hμ]
      · intro i _ hij
        have : μ ∉ g.schemeTensor i := Set.disjoint_left.1 (grid_intervals_disjoint g (Ne.symm hij)) hμ
        simp [this]
      · intro hj'; exact absurd hj hj'
    rw [h1]; ring
  · push_neg at h
    have h0 : ∑ i ∈ Finset.range g.K, (1 : ℝ) * (g.schemeTensor i).indicator 1 μ = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [h i hi]
    rw [h0]; ring

theorem crossEnergy_fullWindowProfile (g : ExtendedGridPoint) (n : ℕ) :
    crossEnergy n (fullWindowProfile g n) (fullWindowProfile g n) = n * (g.K * g.η) := by
  unfold crossEnergy
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((fullWindowProfile g n m μ : ℝ≥0) : ℝ) * fullWindowProfile g n m μ / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((fullWindowProfile g n m μ : ℝ≥0) : ℝ) * fullWindowProfile g n m μ / μ) =
        fun μ => shellStep g (fun _ => 1) μ / μ := by
      funext μ
      simp only [fullWindowProfile, ZeroEstimates.Cone.prefixProfile, if_pos hm']
      rw [coe_sum_shell_indicator, shellStep_mul_self]
    rw [e, integral_shellStep_div]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

theorem totalWeight_fullWindowProfile (g : ExtendedGridPoint) (n : ℕ) : totalWeight5 n (fullWindowProfile g n) = n * (g.K * g.η) := by
  unfold totalWeight5
  have h : ∀ m ∈ Finset.range n,
      ∫ μ in Set.Ioi (0 : ℝ), ((fullWindowProfile g n m μ : ℝ≥0) : ℝ) / μ = g.K * g.η := by
    intro m hm
    have hm' : m < n := Finset.mem_range.1 hm
    have e : (fun μ => ((fullWindowProfile g n m μ : ℝ≥0) : ℝ) / μ) = fun μ => shellStep g (fun _ => 1) μ / μ := by
      funext μ
      simp only [fullWindowProfile, ZeroEstimates.Cone.prefixProfile, if_pos hm']
      rw [coe_sum_shell_indicator]
    rw [e, integral_shellStep_div]
    simp [mul_comm]
  rw [Finset.sum_congr rfl h]
  simp

def constantTower (g : ExtendedGridPoint) (n : ℕ) : TowerConstants2 g g.K where
  hConstants2 := fun i => if i < g.K then n else 0
  anti := by
    intro i j hij
    try dsimp only
    split_ifs <;> omega
  flat := by
    intro i hi
    try dsimp only
    split_ifs <;> omega
  zero := by
    intro i hi
    try dsimp only
    rw [if_neg (by omega)]

theorem constantTower_depth_le (g : ExtendedGridPoint) (n : ℕ) : (constantTower g n).n ≤ n := by
  unfold TowerConstants2.n constantTower
  try dsimp only
  split_ifs <;> omega

theorem constantTower_trunc_apply (g : ExtendedGridPoint) (n : ℕ) {i : ℕ} (hi : i < g.K) :
    ((constantTower g n).trunc (constantTower g n).n).f i = n := by
  have hK : 0 < g.K := by omega
  show min (if i < g.K then n else 0) (if 0 < g.K then n else 0) -
    min (if i + g.K < g.K then n else 0) (if 0 < g.K then n else 0) = n
  rw [if_pos hi, if_pos hK, if_neg (by omega)]
  simp

theorem constantTower_toBoundedStep (g : ExtendedGridPoint) (n : ℕ) :
    ((constantTower g n).trunc (constantTower g n).n).toBoundedStep = fullWindowProfile g n := by
  funext m μ
  rw [show ((constantTower g n).trunc (constantTower g n).n).toBoundedStep m μ = ∑ i ∈ Finset.range g.K,
      if m < ((constantTower g n).trunc (constantTower g n).n).f i then 1 * (g.schemeTensor i).indicator 1 μ else 0 from rfl]
  by_cases hmn : m < n
  · simp only [fullWindowProfile, ZeroEstimates.Cone.prefixProfile, if_pos hmn]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [constantTower_trunc_apply g n (Finset.mem_range.1 hi), if_pos hmn, one_mul]
  · simp only [fullWindowProfile, ZeroEstimates.Cone.prefixProfile, if_neg hmn, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [constantTower_trunc_apply g n (Finset.mem_range.1 hi), if_neg hmn]

end ZetaTheory.Filter.FullWindowProfiles
