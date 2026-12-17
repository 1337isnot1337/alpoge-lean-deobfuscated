/- Reading edition
Defines `bandWindow g lo hi` as a half-open geometric interval and proves it
is measurable. For a point already in a shell `g.schemeTensor i`, membership
in the band window is equivalent to `lo ≤ i ∧ i < hi`. A band window of length
`L` is contained in the union of the corresponding shells. The prefix profile
of the indicator of an arbitrary measurable set is a decreasing profile
bounded by `1`. The prefix profile of a band-window indicator is band-constant
when `lo ≤ hi ≤ g.K`. Warning: `g.schemeTensor i` is a shell set of reals in
this file. It is not a tensor.
-/

module

public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.BandWindows

open ZeroEstimates

def bandWindow (g : ExtendedGridPoint) (lo hi : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp ((lo : ℝ) * g.η)) (g.β * Real.exp ((hi : ℝ) * g.η))

theorem mem_bandWindow_iff {g : ExtendedGridPoint} {lo hi i : ℕ} {μ : ℝ} (hμ : μ ∈ g.schemeTensor i) :
    μ ∈ bandWindow g lo hi ↔ lo ≤ i ∧ i < hi := by
  unfold ExtendedGridPoint.schemeTensor at hμ
  unfold bandWindow
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.betaPos
  have hη := g.etaPos
  constructor
  · rintro ⟨h3, h4⟩
    constructor
    · by_contra hc
      have hc' : ((i : ℝ) + 1) ≤ lo := by exact_mod_cast (by omega : i + 1 ≤ lo)
      have : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((lo : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
    · by_contra hc
      have hc' : (hi : ℝ) ≤ i := by exact_mod_cast (by omega : hi ≤ i)
      have : Real.exp ((hi : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc' hη.le)
      nlinarith
  · rintro ⟨hlo, hhi⟩
    have hl : (lo : ℝ) ≤ i := by exact_mod_cast hlo
    have hh : (i : ℝ) + 1 ≤ hi := by exact_mod_cast (by omega : i + 1 ≤ hi)
    have e1 : Real.exp ((lo : ℝ) * g.η) ≤ Real.exp ((i : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hη.le)
    have e2 : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((hi : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hh hη.le)
    constructor <;> nlinarith

theorem bandWindow_subset_shells (g : ExtendedGridPoint) (lo L : ℕ) :
    bandWindow g lo (lo + L) ⊆ ⋃ k ∈ Finset.Ico lo (lo + L), g.schemeTensor k := by
  induction L with
  | zero =>
    intro μ hμ
    unfold bandWindow at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Nat.add_zero] at h2
    linarith
  | succ L ih =>
    intro μ hμ
    unfold bandWindow at hμ
    obtain ⟨h1, h2⟩ := hμ
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico]
    by_cases hMuLeBandEnd : μ ≤ g.β * Real.exp (((lo + L : ℕ) : ℝ) * g.η)
    · have := ih ⟨h1, hMuLeBandEnd⟩
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact ⟨k, ⟨hk.1, by omega⟩, hk'⟩
    · refine ⟨lo + L, ⟨by omega, by omega⟩, ?_⟩
      unfold ExtendedGridPoint.schemeTensor
      refine ⟨lt_of_not_ge hMuLeBandEnd, ?_⟩
      have : ((lo + (L + 1) : ℕ) : ℝ) = ((lo + L : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this] at h2
      exact h2

theorem measurableSet_bandWindow (g : ExtendedGridPoint) (lo hi : ℕ) : MeasurableSet (bandWindow g lo hi) := measurableSet_Ioc

theorem isDecreasingProfile_truncatedRamp {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    IsDecreasingProfile m (Cone.prefixProfile m (I.indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold Cone.prefixProfile
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold Cone.prefixProfile
    split_ifs
    · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
    · exact zero_le_one
  · unfold Cone.prefixProfile
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · unfold Cone.prefixProfile
    rw [if_neg (by omega)]

theorem prefixProfile_le_one (I : Set ℝ) (m : ℕ) : ∀ j μ, Cone.prefixProfile m (I.indicator fun _ => (1 : ℝ≥0)) j μ ≤ 1 := by
  intro j μ
  unfold Cone.prefixProfile
  split_ifs
  · exact Set.indicator_le_self' (fun _ _ => zero_le_one) μ
  · exact zero_le_one

theorem isBandConstant_bandWindow (g : ExtendedGridPoint) (m lo hi : ℕ) (hlh : lo ≤ hi) (hK : hi ≤ g.K) :
    g.IsBandConstant (Cone.prefixProfile m ((bandWindow g lo hi).indicator fun _ => (1 : ℝ≥0))) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · unfold Cone.prefixProfile
    split_ifs
    · by_cases h : lo ≤ i ∧ i < hi
      · rw [Set.indicator_of_mem ((mem_bandWindow_iff hμ).2 h), Set.indicator_of_mem ((mem_bandWindow_iff hμ').2 h)]
      · rw [Set.indicator_of_notMem (fun h' => h ((mem_bandWindow_iff hμ).1 h')),
          Set.indicator_of_notMem (fun h' => h ((mem_bandWindow_iff hμ').1 h'))]
    · rfl
  · unfold Cone.prefixProfile
    split_ifs
    · apply Set.indicator_of_notMem
      intro hMuMemBandWindow
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hlh
      have := bandWindow_subset_shells g lo L hMuMemBandWindow
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_Ico] at this
      obtain ⟨k, hk, hk'⟩ := this
      exact hμ k (by omega) hk'
    · rfl

end ZetaTheory.Filter.BandWindows
