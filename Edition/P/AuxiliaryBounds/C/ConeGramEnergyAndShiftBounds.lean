/- Reading edition
Identifies cone Gram pairings with cross energy for supported profiles and bounds
distances after adjoining a common partition by the entropy of a shifted difference.
-/

module
public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons
public import P.AuxiliaryBounds.L.LayeredDigitSumIdentities
public import P.AuxiliaryBounds.N.NondegenerateModApproxBasics
public import P.Auxiliary.B.BoxMidpointGramIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2)

theorem dist_eq_of_gram_and_norm_eq {X Y : Type*} [MetricSpace X] [MetricCone X] [MetricSpace Y] [MetricCone Y] {x x' : X} {y y' : Y}
    (h : pairing2 y y' = pairing2 x x') (h1 : norm2 y = norm2 x) (h2 : norm2 y' = norm2 x') : dist y y' = dist x x' := by
  have e1 : dist y y' ^ 2 = dist x x' ^ 2 := by
    unfold pairing2 at h
    rw [h1, h2] at h
    linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 e1

theorem Setup2.gram_cone_eq_block_min_gram (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    (hb : IsDecreasingProfile n b) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    pairing2 (w.cone2 P n a E) (w.cone2 P n b E) = Cone.blockMinGram P n a b := by
  unfold Setup2.cone2
  rw [dif_pos h7, dif_pos h7, ((w.core P).pushforward_gram_and_norm_from_zero _ _).1]
  exact Cone.gram_layered_digit_sum (w.sys P h7) ha hb hE

theorem cut_out_eq_self_of_support {p : ℕ} (hW : StandardWindowConventions) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : cut2 p γ = γ := by
  funext μ
  unfold cut2
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem integral_log_measure_eq_div_of_support {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂logMeasure p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold logMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem block_min_gram_eq_cross_energy {p : ℕ} [Fact p.Prime] (hW : StandardWindowConventions) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    Cone.blockMinGram p n a b = crossEnergy n a b := by
  unfold Cone.blockMinGram crossEnergy
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cut_out_eq_self_of_support hW hlo (ha m), cut_out_eq_self_of_support hW hlo (hb m)]
  unfold AuxiliaryTheory.CoordinateModels.weightInner
  refine integral_log_measure_eq_div_of_support fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

theorem Setup2.gram_cone_partition_nonneg2 (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) :
    0 ≤ pairing2 (w.cone2 P n a E) (partitionValue (w.A.res P) Z) := by
  unfold Setup2.cone2
  split_ifs with h
  · rw [← (w.core P).pushforward_partition_element hDataZ, ((w.core P).pushforward_gram_and_norm_from_zero _ _).1]
    exact ZeroEstimates.Cone.gram_layered_digit_sum_nonneg (w.sys P h) ha hE ((partitionElement_fixedByStabilizer hDataZ).fixed_by_finite_coord_stabilizer hDataZ)
  · simp

theorem Setup2.cross_energy_le_gram_cone_add_partition (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {lo : ℝ} (hlo : lo ≤ (P : ℕ)) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) (hsa : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (hSupportRange : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) {Γ : Type}
    {Z : SampleDomain → Γ} (hDataZ : Loc Z) :
    crossEnergy n b a ≤ pairing2 (w.cone2 P n b E) (w.cone2 P n a E ⊞₂ partitionValue (w.A.res P) Z) := by
  have h1 := MetricCone2.inner_box_left_of_compatible (w.cone2 P n b E) (w.cone2 P n a E) (partitionValue (w.A.res P) Z)
  have h2 := w.gram_cone_partition_nonneg2 P hb hE hDataZ
  have h3 : pairing2 (w.cone2 P n b E) (w.cone2 P n a E) = crossEnergy n b a := by
    rw [w.gram_cone_eq_block_min_gram P h7 hb ha hE, block_min_gram_eq_cross_energy w.uniform_zilber_pink_of_reduction hlo hSupportRange hsa]
  linarith

theorem Setup2.dist_cones_add_partition_le_shift_entropy (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : IsDecreasingProfile n a) (hLeOne7 : ∀ m μ, a m μ ≤ 1) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    (κ : Δ → ZMod ((P : ℕ) ^ n)) {E E' : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) (hIndepPairZ : Indep E Z)
    (hRenamed : Uniform2 E') (hShiftNondeg4 : Uniform2 fun ω => E ω + κ (Z ω)) :
    dist (w.cone2 P n a E ⊞₂ partitionValue (w.A.res P) Z) (w.cone2 P n a E' ⊞₂ partitionValue (w.A.res P) Z) ≤
      4 * √(H fun ω => E ω + κ (Z ω) - E' ω) := by
  have := (w.core P).dense
  have hs := Cone.layeredDigitSum_shift_absorbed (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => hLeOne7 0 μ) hE hIndepPairZ
  simp only [one_smul] at hs
  have hm := Cone.dist_layeredDigitSum_le_entropy (w.sys P h7) ha (ϱ := 1) (fun μ _ => hLeOne7 0 μ) hShiftNondeg4 hRenamed
  simp only [NNReal.coe_one, mul_one] at hm
  unfold Setup2.cone2
  rw [dif_pos h7, dif_pos h7, ← (w.core P).pushforward_partition_element hDataZ, ← (w.core P).shift_increment_box, ← (w.core P).shift_increment_box, ← hs]
  have hd : dist ((w.core P).shiftIncrement (layeredDigitSum (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ partitionValue (w.core P).W' Z))
      ((w.core P).shiftIncrement (layeredDigitSum (w.sys P h7) n a E' ⊞₂ partitionValue (w.core P).W' Z)) =
      dist (layeredDigitSum (w.sys P h7) n a (fun ω => E ω + κ (Z ω)) ⊞₂ partitionValue (w.core P).W' Z)
        (layeredDigitSum (w.sys P h7) n a E' ⊞₂ partitionValue (w.core P).W' Z) :=
    dist_eq_of_gram_and_norm_eq ((w.core P).pushforward_gram_and_norm_from_zero _ _).1 ((w.core P).pushforward_gram_and_norm_from_zero _ 0).2 ((w.core P).pushforward_gram_and_norm_from_zero _ 0).2
  rw [hd]
  calc _ ≤ dist (layeredDigitSum (w.sys P h7) n a (fun ω => E ω + κ (Z ω))) (layeredDigitSum (w.sys P h7) n a E') +
        dist (partitionValue (w.core P).W' Z) (partitionValue (w.core P).W' Z) := MetricCone2.dist_box_eq_of_compatible _ _ _ _
    _ ≤ _ := by rw [dist_self, add_zero]; exact hm

end ZeroEstimates
