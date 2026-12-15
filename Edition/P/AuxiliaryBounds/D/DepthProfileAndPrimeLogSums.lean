/- Reading edition
Shows shell membership is ordered by index, the depth profile equals the step value on
each shell, is antitone and bounded, vanishes past a threshold, and bounds prime logarithm
sums by Chebyshev-type estimates.
-/

module
public import P.AuxiliaryBounds.L.LogarithmicLengthBound
public import P.ZeroEstimates.C.ChebyshevPrimeLogSumBounds
public import P.ZeroEstimates.Q.QuarticKernelIntegralBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates.DepthProfileBounds2
open AuxiliaryTheory

private theorem shell_index_mono {g : ExtendedGridPoint} {i j : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.windowBand i) (hμ' : μ' ∈ g.windowBand j)
    (h : μ ≤ μ') : i ≤ j := by
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc] at hμ hμ'
  have h1 : g.β * Real.exp (i * g.η) < g.β * Real.exp ((j + 1) * g.η) := by linarith [hμ.1, hμ'.2]
  have h2 : Real.exp (i * g.η) < Real.exp ((j + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.beta_pos.le
  rw [Real.exp_lt_exp] at h2
  have h3 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right h2 g.eta_pos.le
  exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h3)

private theorem scaleAt_eq_level {g : ExtendedGridPoint} {μ : ℝ} (hμ : g.β < μ) : ∃ i : ℕ, μ ∈ g.windowBand i := by
  have hpos : 0 < Real.log (μ / g.β) / g.η :=
    div_pos (Real.log_pos ((one_lt_div g.beta_pos).mpr hμ)) g.eta_pos
  set x := Real.log (μ / g.β) / g.η with hx
  have hn : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨⌈x⌉₊ - 1, ?_⟩
  have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hlt : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one hpos.le]
  have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hLogEq : Real.log (μ / g.β) = x * g.η := by rw [hx]; field_simp [g.eta_pos.ne']
  have hMuEq : μ = g.β * Real.exp (x * g.η) := by
    rw [← hLogEq, Real.exp_log (div_pos (g.beta_pos.trans hμ) g.beta_pos)]; field_simp [g.beta_pos.ne']
  simp only [ExtendedGridPoint.windowBand, Set.mem_Ioc, hcast]
  constructor
  · rw [hMuEq]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt g.eta_pos)) g.beta_pos
  · rw [hMuEq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ g.eta_pos.le))
      g.beta_pos.le
    linarith

private theorem dyadicRange_mono {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) {i : ℕ} {μ : ℝ} (hβ : g.β < μ)
    (hμ : μ ∈ g.windowBand i) : t.depthProfile μ = t.hConstants2 i := by
  unfold TowerConstants2.depthProfile
  simp only [show ¬μ ≤ g.β from not_le.mpr hβ, ↓reduceIte]
  by_cases hi : i < g.K
  · rw [Finset.sum_eq_single i]
    · simp [Set.indicator_of_mem hμ]
    · intro j _ hji
      have : μ ∉ g.windowBand j := fun hj =>
        hji (le_antisymm (shell_index_mono hj hμ le_rfl) (shell_index_mono hμ hj le_rfl))
      simp [Set.indicator_of_notMem this]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  · rw [t.zero i (not_lt.mp hi), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : μ ∉ g.windowBand j := fun hmem => by
      have := le_antisymm (shell_index_mono hmem hμ le_rfl) (shell_index_mono hμ hmem le_rfl)
      exact hi (this ▸ Finset.mem_range.mp hj)
    simp [Set.indicator_of_notMem this]

private theorem exists_shell_index_eq {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) (μ : ℝ) :
    ∃ i : ℕ, t.depthProfile μ = t.hConstants2 i ∧ (g.β < μ → μ ∈ g.windowBand i) := by
  by_cases hβ : μ ≤ g.β
  · exact ⟨0, by simp [TowerConstants2.depthProfile, hβ], fun h => absurd hβ (not_le.mpr h)⟩
  · obtain ⟨i, hi⟩ := scaleAt_eq_level (not_le.mp hβ)
    exact ⟨i, dyadicRange_mono t (not_le.mp hβ) hi, fun _ => hi⟩

theorem antitone_depthProfile {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) : Antitone t.depthProfile := by
  intro μ μ' h
  obtain ⟨j, hj, hj'⟩ := exists_shell_index_eq t μ'
  rw [hj]
  by_cases hβ : μ ≤ g.β
  · rw [show t.depthProfile μ = t.hConstants2 0 by simp [TowerConstants2.depthProfile, hβ]]
    exact_mod_cast t.anti (Nat.zero_le j)
  · have hβ' : g.β < μ := not_le.mp hβ
    obtain ⟨i, hi⟩ := scaleAt_eq_level hβ'
    rw [dyadicRange_mono t hβ' hi]
    exact_mod_cast t.anti (shell_index_mono hi (hj' (hβ'.trans_le h)) h)

theorem depthProfile_nonneg_le {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) (μ : ℝ) :
    0 ≤ t.depthProfile μ ∧ t.depthProfile μ ≤ t.n := by
  obtain ⟨i, hi, -⟩ := exists_shell_index_eq t μ
  rw [hi]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast t.anti (Nat.zero_le i)⟩

theorem depthProfile_eq_zero_of_large {g : ExtendedGridPoint} {L : ℕ} (t : TowerConstants2 g L) {tA : ℕ} (htA : tA < g.K)
    (h0 : ∀ i, tA ≤ i → t.hConstants2 i = 0) {μ : ℝ} (hμ : g.β * Real.exp (g.K * g.η) ≤ μ) : t.depthProfile μ = 0 := by
  have hK : 1 ≤ g.K := by omega
  have hβ : g.β < μ := by
    refine lt_of_lt_of_le ?_ hμ
    have : 1 < Real.exp (g.K * g.η) :=
      by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (mul_pos (by exact_mod_cast hK) g.eta_pos)
    nlinarith [g.beta_pos]
  obtain ⟨i, hi⟩ := scaleAt_eq_level hβ
  rw [dyadicRange_mono t hβ hi]
  have hUpper2 := hi.2
  have h2 : g.β * Real.exp (g.K * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.trans hUpper2
  have h3 : Real.exp (g.K * g.η) ≤ Real.exp ((i + 1) * g.η) := le_of_mul_le_mul_left h2 g.beta_pos
  rw [Real.exp_le_exp] at h3
  have h4 : (g.K : ℝ) ≤ i + 1 := le_of_mul_le_mul_right h3 g.eta_pos
  have h5 : g.K ≤ i + 1 := by exact_mod_cast h4
  rw [h0 i (by omega), Nat.cast_zero]


theorem sum_log_primes_le2 (N : ℕ) {Z : ℝ} (hDataZ : 1 ≤ Z) :
    ∑ P ∈ (Finset.Icc N ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) ≤ 2 * Z ∧
      ∑ P ∈ (Finset.Icc N ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) / ((P : ℕ) : ℝ) ≤
        2 * Real.log Z + 2 := by
  have hsub : ((Finset.Icc N ⌊Z⌋₊).filter Nat.Prime) ⊆ (Finset.Ioc 0 ⌊Z⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.2.pos, hp.1.2⟩, hp.2⟩
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ)),
    Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))]
  constructor
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (sum_prime_log_le_two_mul (by linarith))
    intro p hp _
    exact Real.log_natCast_nonneg p
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (sum_prime_log_div_prime_le hDataZ)
    intro p hp _
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

theorem sum_prime_kernel_diff_le {c m vr Z : ℝ} (hc : 0 < c) (hm : 1 ≤ m) (hVrPos : 0 < vr) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (quarticKernelIntegral (m ^ 2 / p) / m ^ 2 - quarticKernelIntegral (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, Real.log ((P : ℕ) : ℝ) *
        (quarticKernelIntegral (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          quarticKernelIntegral (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := quarticKernelIntegral with hKappa4
  set N := ⌈8 * c * m⌉₊ with hN
  have hMSqPos : 0 < m ^ 2 := by positivity
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => Real.log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  have e1 : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Finset.Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    tauto
  rw [e1]
  have hAux := sum_prime_log_mul_kappa_div_sq_le (κ := κ)
    (fun y hy => ⟨quartic_kernel_integral_nonneg hy.le, quartic_integral_le_four_add_log_pos hy⟩) hc hm
  have hsub : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Finset.Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p),
      Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)) ≤
      ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (Real.log_natCast_nonneg p)
      exact div_nonneg (quartic_kernel_integral_nonneg (by positivity)) (by positivity)
    · intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (quartic_kernel_integral_nonneg (by positivity)) hMSqPos.le)
  linarith


end ZeroEstimates.DepthProfileBounds2
