/- Reading edition
Establishes monotonicity, shear invariance, entropy-based distance bounds, and exact Gram
identities for layered digit sums and their projective two-point combinations over
decreasing profiles.
-/

module
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.AuxiliaryBounds.P.ProjectiveFormChangeOfPoint

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

theorem weighted_sum_mono (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) (h : ∀ i, ∀ μ ∈ admissibleInterval p, a i μ ≤ b i μ) :
    Le (layeredDigitSum S n a) (layeredDigitSum S n b) := by
  have hs := Order.digit_relation_of_shifted_profile_le S ha hb 0 (fun m μ hμ => by simpa using h m μ hμ) 1
  simp only [Fin.val_zero, pow_zero, mul_one] at hs
  exact ExpansionData2.shift_compatible_one_iff_le.1 hs

theorem layeredDigitSum_le_const_smul (ha : IsDecreasingProfile n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ admissibleInterval p, a 0 μ ≤ ϱ) :
    Le (layeredDigitSum S n a) fun E => ϱ • partitionValue W E := by
  have hOrder := Order.isDecreasingProfile_truncatedRamp ha
  have hBounded : ∃ B : ℝ≥0, ∀ μ, a 0 μ ≤ B := by obtain ⟨B, hB⟩ := ha.2.1; exact ⟨B, hB 0⟩
  have hLoc : SupportedWeight p (ZeroEstimates.cut2 p (a 0)) := Order.is_window_weight_cut_out (ha.1 0) hBounded
  have h1 : Le (layeredDigitSum S n a) (layeredDigitSum S n (prefixProfile n (a 0))) := by
    refine weighted_sum_mono S ha hOrder fun i μ _ => ?_
    unfold prefixProfile
    split_ifs with hi
    · exact Order.profile_antitone ha μ (Nat.zero_le i)
    · simp [ha.2.2.2 i (not_lt.1 hi)]
  have h2 : Le (layeredDigitSum S n (prefixProfile n (a 0))) fun E => ϱ • partitionValue W E := by
    intro E E' hE
    have hsum : Uniform2 (fun ω => E ω + E' ω) := (Uniform2.pair_add_comp_left hE id).of_pair_left
    rw [layered_digit_sum_step_profile S (ha.1 0) hBounded le_rfl hsum, layered_digit_sum_step_profile S (ha.1 0) hBounded le_rfl hE.of_pair_left]
    refine S.level_le_smul_partition_element hLoc (fun μ => ?_) le_rfl E E' hE
    rw [Order.cut_out_weight_apply]
    split_ifs with hμ
    · exact h μ hμ
    · exact zero_le
  exact Le.trans (equivariant_polar_layered_digit_sum S ha).eqv (equivariant_polar_layered_digit_sum S hOrder) ((partition_equivariant_polar (W := W)).eqv.smul ϱ) h1 h2

theorem layeredDigitSum_shear_invariant (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (i : Fin 2) (h : ∀ m, ∀ μ ∈ admissibleInterval p, a (m + i) μ ≤ c m μ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) {E E' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) :
    layeredDigitSum S n a (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) ⊞₂ layeredDigitSum S n c E' =
      layeredDigitSum S n a E ⊞₂ layeredDigitSum S n c E' := by
  have hβ : (fun ω => β * E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) =
      fun ω => (β : ZMod (p ^ n)) * (E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * ((↑β⁻¹ : ZMod (p ^ n)) * χ) * E' ω) := by
    funext ω
    have hu : (β : ZMod (p ^ n)) * (↑β⁻¹ : ZMod (p ^ n)) = 1 := Units.mul_inv β
    linear_combination (-(p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω) * hu
  rw [hβ, layered_digit_sum_mul_unit S ha β (ExpansionData2.nondegenerate_pair_add_mul hE _).of_pair_left]
  exact Order.digit_relation_of_shifted_profile_le S ha hc i h _ E E' hE

theorem layeredDigitSum_shift_absorbed {Δ : Type} {Z : SampleDomain → Δ} (κ : Δ → ZMod (p ^ n)) (ha : IsDecreasingProfile n a) {ϱ : ℝ≥0}
    (h : ∀ μ ∈ admissibleInterval p, a 0 μ ≤ ϱ) (hE : Uniform2 E) (hi : Indep E Z) :
    layeredDigitSum S n a (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • partitionValue W Z = layeredDigitSum S n a E ⊞₂ ϱ • partitionValue W Z :=
  shift_eq_of_le_partition (equivariant_polar_layered_digit_sum S ha).eqv (layeredDigitSum_le_const_smul S ha h) hE hi κ

theorem dist_layeredDigitSum_le_entropy (ha : IsDecreasingProfile n a) {ϱ : ℝ≥0} (h : ∀ μ ∈ admissibleInterval p, a 0 μ ≤ ϱ) {E₁ E₂ : SampleDomain → ZMod (p ^ n)}
    (h₁ : Uniform2 E₁) (h₂ : Uniform2 E₂) :
    dist (layeredDigitSum S n a E₁) (layeredDigitSum S n a E₂) ≤ 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have hm := AsympMonotone (equivariant_polar_layered_digit_sum S ha).eqv (app_le_app_iff.1 (layeredDigitSum_le_const_smul S ha h)) h₁ h₂
  simpa using hm

theorem gram_projectiveForm_same (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) (hc : IsDecreasingProfile n c) (he : IsDecreasingProfile n e)
    (hca : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ) (hLowerLeUpper : ∀ i, ∀ μ ∈ admissibleInterval p, e i μ ≤ b i μ)
    {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    pairing2 (pairedCone S n a c E₁ E₂ v) (pairedCone S n b e E₁ E₂ v) = blockMinGram p n a b + blockMinGram p n c e := by
  obtain ⟨hL, -, -⟩ := nondegenerate_shear (p := p) hE v
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : SampleDomain → ZMod (p ^ n)}, IsDecreasingProfile n d → Uniform2 X →
      InFixedPolar (layeredDigitSum S n d X) ∧ Invariant2 X (layeredDigitSum S n d X) := fun hd hX => (S.generator_cone_flat_polar_and_fixed hX).2 _ (layered_digit_sum_mem_cone S hd)
  have hab : InFixedPolar (layeredDigitSum S n a (projectiveForm E₁ E₂ v) ⊞₂ layeredDigitSum S n b (projectiveForm E₁ E₂ v)) :=
    ((S.generator_cone_flat_polar_and_fixed hL.of_pair_left).2 _ (Cone.box (layered_digit_sum_mem_cone S ha) (layered_digit_sum_mem_cone S hb))).1
  unfold pairedCone component2
  rw [(indep_product_formulas hL.linear_independent_of_cover (fix ha hL.of_pair_left).1 (fix hb hL.of_pair_left).1 hab (fix ha hL.of_pair_left).2 (fix hb hL.of_pair_left).2
    (fix hc hL.snd).2 (fix he hL.snd).2).2.1, gram_layered_digit_sum S ha hb hL.of_pair_left, gram_layered_digit_sum S hc he hL.snd]

private theorem projectiveForm_distinct_decomp (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hca : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ)
    {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    pairedCone S n a c E₁ E₂ v = layeredDigitSum S n a (projectiveForm E₁ E₂ v) ⊞₂ layeredDigitSum S n c (projectiveForm E₁ E₂ w) ∧
      Uniform2 (pair2 (projectiveForm E₁ E₂ v) (projectiveForm E₁ E₂ w)) := by
  obtain ⟨hL, -, -⟩ := nondegenerate_shear (p := p) hE v
  obtain ⟨β, χ, hw⟩ := Order.exists_projectiveForm_change (E₁ := E₁) (E₂ := E₂) hvw
  have hs := layeredDigitSum_shear_invariant S hc ha 0 (fun m μ hμ => by simpa using hca m μ hμ) β χ hL.swap
  simp only [Fin.val_zero, pow_zero, one_mul] at hs
  refine ⟨?_, ?_⟩
  · unfold pairedCone component2
    rw [box_comm, ← hs, ← hw, box_comm]
  · rw [hw]
    exact (ExpansionData2.nondegenerate_update_unimodular hL.swap β χ).swap

theorem gram_projectiveForm_distinct (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) (hc : IsDecreasingProfile n c) (he : IsDecreasingProfile n e)
    (hca : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ ≤ a i μ) (hLowerLeUpper : ∀ i, ∀ μ ∈ admissibleInterval p, e i μ ≤ b i μ)
    {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) {v w : OnePoint (ZMod p)} (hvw : v ≠ w) :
    pairing2 (pairedCone S n a c E₁ E₂ v) (pairedCone S n b e E₁ E₂ w) = blockMinGram p n a e + blockMinGram p n c b := by
  obtain ⟨h₁, hU⟩ := projectiveForm_distinct_decomp S ha hc hca hE hvw
  obtain ⟨h₂, -⟩ := projectiveForm_distinct_decomp S hb he hLowerLeUpper hE (Ne.symm hvw)
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {X : SampleDomain → ZMod (p ^ n)}, IsDecreasingProfile n d → Uniform2 X →
      InFixedPolar (layeredDigitSum S n d X) ∧ Invariant2 X (layeredDigitSum S n d X) := fun hd hX => (S.generator_cone_flat_polar_and_fixed hX).2 _ (layered_digit_sum_mem_cone S hd)
  have hae : InFixedPolar (layeredDigitSum S n a (projectiveForm E₁ E₂ v) ⊞₂ layeredDigitSum S n e (projectiveForm E₁ E₂ v)) :=
    ((S.generator_cone_flat_polar_and_fixed hU.of_pair_left).2 _ (Cone.box (layered_digit_sum_mem_cone S ha) (layered_digit_sum_mem_cone S he))).1
  rw [h₁, h₂, box_comm (layeredDigitSum S n b _),
    (indep_product_formulas hU.linear_independent_of_cover (fix ha hU.of_pair_left).1 (fix he hU.of_pair_left).1 hae (fix ha hU.of_pair_left).2 (fix he hU.of_pair_left).2
      (fix hc hU.snd).2 (fix hb hU.snd).2).2.1, gram_layered_digit_sum S ha he hU.of_pair_left, gram_layered_digit_sum S hc hb hU.snd]

theorem projectiveForm_add_profiles (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) (hc : IsDecreasingProfile n c) (he : IsDecreasingProfile n e)
    {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    pairedCone S n (a + b) (c + e) E₁ E₂ v = pairedCone S n a c E₁ E₂ v ⊞₂ pairedCone S n b e E₁ E₂ v := by
  obtain ⟨hL, -, -⟩ := nondegenerate_shear (p := p) hE v
  obtain ⟨ℒ, hLMem, h₁, h₂⟩ := Order.paired_generators_mem_common_cone2 S hL
  unfold pairedCone component2
  rw [weighted_sum_add S ha hb hL.of_pair_left, weighted_sum_add S hc he hL.snd]
  exact DigitPartitions.FlatSubcone.box_box_comm hLMem (h₁ _ (layered_digit_sum_mem_cone S ha)) (h₁ _ (layered_digit_sum_mem_cone S hb)) (h₂ _ (layered_digit_sum_mem_cone S hc))
    (h₂ _ (layered_digit_sum_mem_cone S he))

theorem projectiveForm_diag_const (ha : IsDecreasingProfile n a) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    pairedCone S n a a E₁ E₂ v = pairedCone S n a a E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have h0 : projectiveForm (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₁ := by
    funext ω; simp [projectiveForm]
  have hEvalZero : projectiveCompanion (p := p) E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)) = E₂ := rfl
  unfold pairedCone component2
  rw [h0, hEvalZero]
  rcases v with _ | v
  · exact box_comm _ _
  · have hs := layeredDigitSum_shear_invariant S ha ha 0 (fun m μ _ => by simp) 1 (v.val : ZMod (p ^ n)) hE
    simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at hs
    simpa [projectiveForm, projectiveCompanion] using hs

theorem layeredDigitSum_shear_congr_mod (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (h : ∀ m, ∀ μ ∈ admissibleInterval p, a (m + 1) μ ≤ c m μ)
    {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) {v v' : ℤ} (hWitness : (v : ZMod p) = v') :
    layeredDigitSum S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ layeredDigitSum S n c E₂ =
      layeredDigitSum S n a (fun ω => E₁ ω + (v' : ZMod (p ^ n)) * E₂ ω) ⊞₂ layeredDigitSum S n c E₂ := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 hWitness
  have hs := layeredDigitSum_shear_invariant S ha hc 1 (by simpa using h) 1 (k : ZMod (p ^ n))
    (ExpansionData2.nondegenerate_pair_add_mul hE (v : ZMod (p ^ n)))
  rw [← hs]
  congr 2
  funext ω
  have hv' : v' = v + p * k := by linarith
  rw [hv']
  push_cast
  simp only [Fin.val_one, pow_one, Units.val_one, one_mul]
  ring

end ZeroEstimates.Cone
