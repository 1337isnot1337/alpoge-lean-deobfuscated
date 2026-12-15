/- Reading edition
Decomposes layered digit sums into common blocks to derive a Gram lower bound, attaining
equality for ordered profiles at a projective point distinct from the frame point.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.C.ConeDigitUnitLemmas
public import P.AuxiliaryBounds.L.LayeredDigitSumIdentities
public import P.AuxiliaryBounds.D.DecreasingProfileOverlapOrder
public import P.AuxiliaryBounds.O.OverlapDecompositionOfBlockGram
public import P.AuxiliaryBounds.P.ProjectiveFormChangeOfPoint

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZeroEstimates.OverlapDecomposition ZeroEstimates.Cone.Order

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

private theorem slot_zero_mul (hn : 0 < n) (x y : ZMod (p ^ n)) : slotCompression p 0 (x * y) = slotCompression p 0 x * slotCompression p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [slot_compression_zero_eq_val_cast2, ZMod.natCast_val]
  exact ZMod.cast_mul hd x y

private theorem slot_zero_add (hn : 0 < n) (x y : ZMod (p ^ n)) : slotCompression p 0 (x + y) = slotCompression p 0 x + slotCompression p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [slot_compression_zero_eq_val_cast2, ZMod.natCast_val]
  exact ZMod.cast_add hd x y

private theorem slot_zero_sub (hn : 0 < n) (x y : ZMod (p ^ n)) : slotCompression p 0 (x - y) = slotCompression p 0 x - slotCompression p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [slot_compression_zero_eq_val_cast2, ZMod.natCast_val]
  exact ZMod.cast_sub hd x y

private theorem slot_zero_ne_zero_of_isUnit (hn : 0 < n) {x : ZMod (p ^ n)} (hx : IsUnit x) : slotCompression p 0 x ≠ 0 := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  obtain ⟨u, rfl⟩ := hx
  intro h
  have h1 := slot_zero_mul hn (u : ZMod (p ^ n)) (↑u⁻¹)
  rw [Units.mul_inv, h, zero_mul, slot_compression_zero_eq_val_cast2, ZMod.natCast_val, ZMod.cast_one hd] at h1
  exact one_ne_zero h1

private theorem nondegenerate_pair_of_is_unit_det {X Y : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 X Y)) {α β γ δ : ZMod (p ^ n)}
    (hd : IsUnit (α * δ - β * γ)) :
    Uniform2 (pair2 (fun ω => α * X ω + β * Y ω) (fun ω => γ * X ω + δ * Y ω)) := by
  obtain ⟨u, hu⟩ := hd
  refine Uniform2.of_same_fibres h fun ω ω' => ?_
  simp only [pair2, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have e1 : (α * δ - β * γ) * X ω = (α * δ - β * γ) * X ω' := by linear_combination δ * h1 - β * h2
    have e2 : (α * δ - β * γ) * Y ω = (α * δ - β * γ) * Y ω' := by linear_combination α * h2 - γ * h1
    rw [← hu] at e1 e2
    exact ⟨(Units.mul_right_inj u).1 e1, (Units.mul_right_inj u).1 e2⟩

private theorem nondegenerate_pair_matrix_mul {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det) :
    Uniform2 (pair2 (ratio_scalar_descends (g 0) ![E₁, E₂]) (ratio_scalar_descends (g 1) ![E₁, E₂])) := by
  obtain ⟨α, β, γ, δ, hL, hL', hDetOne5⟩ := exists_unimodular_form_change g hg E₁ E₂ (0 : ZMod p)
  have h := nondegenerate_pair_of_is_unit_det (nondegenerate_shear (p := p) hE (0 : ZMod p)).1 hDetOne5
  rw [show ratio_scalar_descends (g 0) ![E₁, E₂] = _ from funext hL, show ratio_scalar_descends (g 1) ![E₁, E₂] = _ from funext hL']
  exact h

private theorem gram_projective_pair_eq_cross_block_sum (hn : 0 < n) {x y : ℕ → ℝ → ℝ≥0} (hx : IsDecreasingProfile n x) (hy : IsDecreasingProfile n y)
    (hyx : ∀ i, ∀ μ ∈ admissibleInterval p, y i μ ≤ x i μ) (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e)
    (hLowerLeUpper : ∀ i, ∀ μ ∈ admissibleInterval p, e i μ ≤ b i μ) {E₁ E₂ : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 (pair2 E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    {w : OnePoint (ZMod p)} (hw : ¬ IsAdaptedProjectiveBasis E₁ E₂ w (ratio_scalar_descends (g 0) ![E₁, E₂]) (ratio_scalar_descends (g 1) ![E₁, E₂])) :
    pairing2 (layeredDigitSum S n x (ratio_scalar_descends (g 0) ![E₁, E₂]) ⊞₂ layeredDigitSum S n y (ratio_scalar_descends (g 1) ![E₁, E₂])) (pairedCone S n b e E₁ E₂ w) =
      blockMinGram p n x e + blockMinGram p n y b := by
  obtain ⟨α, β, γ, δ, hL, hL', hDetOne5⟩ := exists_unimodular_form_change g hg E₁ E₂ w
  have hβ : IsUnit β := by
    apply isUnit_of_digit_ne_zero
    intro h0
    apply hw
    have hα : slotCompression p 0 α ≠ 0 := by
      intro hα0
      apply slot_zero_ne_zero_of_isUnit hn hDetOne5
      rw [slot_zero_sub hn, slot_zero_mul hn, slot_zero_mul hn, hα0, h0]
      simp
    refine ⟨g, hg, rfl, rfl, Units.mk0 _ hα, fun ω => ?_⟩
    rw [hL ω, slot_zero_add hn, slot_zero_mul hn, slot_zero_mul hn, h0, zero_mul, add_zero, Units.val_mk0]
  set X := projectiveForm E₁ E₂ w with hX
  set Y := projectiveCompanion E₁ E₂ w with hY
  have hXY : Uniform2 (pair2 X Y) := (nondegenerate_shear hE w).1
  obtain ⟨Δ, hΔ⟩ := hDetOne5
  rw [show ratio_scalar_descends (g 0) ![E₁, E₂] = _ from funext hL, show ratio_scalar_descends (g 1) ![E₁, E₂] = _ from funext hL']
  set Λ : SampleDomain → ZMod (p ^ n) := fun ω => α * X ω + β * Y ω with hΛ
  set Λ' : SampleDomain → ZMod (p ^ n) := fun ω => γ * X ω + δ * Y ω with hLambdaBound
  have hXLambdaNondeg : Uniform2 (pair2 X Λ) := by
    have h := nondegenerate_pair_of_is_unit_det hXY (α := 1) (β := 0) (γ := α) (δ := β) (by rw [one_mul, zero_mul, sub_zero]; exact hβ)
    have hXe : (fun ω => (1 : ZMod (p ^ n)) * X ω + 0 * Y ω) = X := by funext ω; ring
    rw [hXe] at h
    exact h
  have hLambdaPairNondeg : Uniform2 (pair2 Λ' Λ) := by
    refine nondegenerate_pair_of_is_unit_det hXY ?_
    have h : γ * β - δ * α = -(α * δ - β * γ) := by ring
    rw [h, ← hΔ]
    exact (Units.isUnit Δ).neg
  have hβ' : IsUnit (-(β * ↑Δ⁻¹)) := (hβ.mul (Units.isUnit _)).neg
  have hLambdaPrimeCombination : (fun ω => (hβ'.unit : ZMod (p ^ n)) * Λ' ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (δ * ↑Δ⁻¹) * Λ ω) = X := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ, Λ']
    have hInvDetMul : (↑Δ⁻¹ : ZMod (p ^ n)) * (α * δ - β * γ) = 1 := by rw [← hΔ]; exact Δ.inv_mul
    linear_combination (X ω) * hInvDetMul
  have s1 := layeredDigitSum_shear_invariant S hy hx 0 (fun m μ hμ => by simpa using hyx m μ hμ) hβ'.unit (δ * ↑Δ⁻¹) hLambdaPairNondeg
  rw [hLambdaPrimeCombination] at s1
  have hLambdaEq : (fun ω => (hβ.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * α * X ω) = Λ := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ]
    ring
  have s2 := layeredDigitSum_shear_invariant S he hb 0 (fun m μ hμ => by simpa using hLowerLeUpper m μ hμ) hβ.unit α hXY.swap
  rw [hLambdaEq] at s2
  have hPairDecomp : pairedCone S n b e E₁ E₂ w = layeredDigitSum S n e Λ ⊞₂ layeredDigitSum S n b X := by
    show layeredDigitSum S n b X ⊞₂ layeredDigitSum S n e Y = _
    rw [box_comm, s2]
  rw [hPairDecomp, box_comm (layeredDigitSum S n x Λ) (layeredDigitSum S n y Λ'), ← s1, box_comm (layeredDigitSum S n y X)]
  have hU : Uniform2 (pair2 Λ X) := hXLambdaNondeg.swap
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : SampleDomain → ZMod (p ^ n)}, IsDecreasingProfile n d → Uniform2 Z →
      InFixedPolar (layeredDigitSum S n d Z) ∧ Invariant2 Z (layeredDigitSum S n d Z) := fun hd hDataZ => (S.generator_cone_flat_polar_and_fixed hDataZ).2 _ (layered_digit_sum_mem_cone S hd)
  have hxe : InFixedPolar (layeredDigitSum S n x Λ ⊞₂ layeredDigitSum S n e Λ) :=
    ((S.generator_cone_flat_polar_and_fixed hU.of_pair_left).2 _ (Cone.box (layered_digit_sum_mem_cone S hx) (layered_digit_sum_mem_cone S he))).1
  rw [(indep_product_formulas hU.linear_independent_of_cover (fix hx hU.of_pair_left).1 (fix he hU.of_pair_left).1 hxe (fix hx hU.of_pair_left).2 (fix he hU.of_pair_left).2
    (fix hy hU.snd).2 (fix hb hU.snd).2).2.1, gram_layered_digit_sum S hx he hU.of_pair_left, gram_layered_digit_sum S hy hb hU.snd]

omit [W.IsDense] in
private theorem layered_digit_sum_depth_zero (d : ℕ → ℝ → ℝ≥0) (F : SampleDomain → ZMod (p ^ 0)) : layeredDigitSum S 0 d F = 0 := by
  simp [layeredDigitSum, coneSum]

private theorem sum_common_block_gram_eq (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e)
    (hLowerLeUpper : ∀ i, ∀ μ ∈ admissibleInterval p, e i μ ≤ b i μ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (blockMinGram p n (prefixProfile (max j j') (profileOverlap p a c j j')) e + blockMinGram p n (prefixProfile (min j j') (profileOverlap p a c j j')) b) =
      blockMinGram p n (a + c) e + ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (ZeroEstimates.cut2 p (b m - e m)) := by
  exact blockGram_overlap_decomposition ha hc hb he hLowerLeUpper (fun i μ => sum_overlap_eq_cut_left ha hc i μ) (fun i μ => sum_overlap_eq_cut_right ha hc i μ)
    (fun i μ => sum_overlap_eq_min_cut ha hc i μ)

private theorem block_gram_le_basis_gram {x y : ℕ → ℝ → ℝ≥0} (hx : IsDecreasingProfile n x) (hy : IsDecreasingProfile n y)
    (hyx : ∀ i, ∀ μ ∈ admissibleInterval p, y i μ ≤ x i μ) (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e)
    (hint : ∀ m, ∀ μ ∈ admissibleInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 (pair2 E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (w : OnePoint (ZMod p)) :
    blockMinGram p n x e + blockMinGram p n y b ≤
      pairing2 (layeredDigitSum S n x (ratio_scalar_descends (g 0) ![E₁, E₂]) ⊞₂ layeredDigitSum S n y (ratio_scalar_descends (g 1) ![E₁, E₂])) (pairedCone S n b e E₁ E₂ w) := by
  have hLowerLeUpper : ∀ i, ∀ μ ∈ admissibleInterval p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [blockMinGram, Finset.range_zero, Finset.sum_empty, add_zero, pairedCone, component2]
    rw [layered_digit_sum_depth_zero S, layered_digit_sum_depth_zero S, layered_digit_sum_depth_zero S, layered_digit_sum_depth_zero S, zero_box]
    simp
  by_cases hF : IsAdaptedProjectiveBasis E₁ E₂ w (ratio_scalar_descends (g 0) ![E₁, E₂]) (ratio_scalar_descends (g 1) ![E₁, E₂])
  · rw [projective_eq_digit_sums_of_frame S hb he hint hE hF]
    have hU := nondegenerate_pair_matrix_mul hE g hg
    have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : SampleDomain → ZMod (p ^ n)}, IsDecreasingProfile n d → Uniform2 Z →
        InFixedPolar (layeredDigitSum S n d Z) ∧ Invariant2 Z (layeredDigitSum S n d Z) := fun hd hDataZ => (S.generator_cone_flat_polar_and_fixed hDataZ).2 _ (layered_digit_sum_mem_cone S hd)
    have hxb : InFixedPolar (layeredDigitSum S n x (ratio_scalar_descends (g 0) ![E₁, E₂]) ⊞₂ layeredDigitSum S n b (ratio_scalar_descends (g 0) ![E₁, E₂])) :=
      ((S.generator_cone_flat_polar_and_fixed hU.of_pair_left).2 _ (Cone.box (layered_digit_sum_mem_cone S hx) (layered_digit_sum_mem_cone S hb))).1
    rw [(indep_product_formulas hU.linear_independent_of_cover (fix hx hU.of_pair_left).1 (fix hb hU.of_pair_left).1 hxb (fix hx hU.of_pair_left).2 (fix hb hU.of_pair_left).2
      (fix hy hU.snd).2 (fix he hU.snd).2).2.1, gram_layered_digit_sum S hx hb hU.of_pair_left, gram_layered_digit_sum S hy he hU.snd]
    exact blockGram_exchange_le hx hy hb he hyx hLowerLeUpper
  · exact (gram_projective_pair_eq_cross_block_sum S hn hx hy hyx hb he hLowerLeUpper hE g hg hF).ge

private theorem box_sum_common_blocks_left (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    (coneSum (Finset.range (n + 1)) fun j => coneSum (Finset.range (n + 1)) fun j' => S.G (profileOverlap p a c j j') n j E) =
      layeredDigitSum S n a E := by
  have hγ : ∀ j j', SupportedWeight p (profileOverlap p a c j j') := profileOverlap_isWindowWeight ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), SupportedWeight p γ → l ≤ n → ∀ E : SampleDomain → ZMod (p ^ n),
      Cone (S.generators2 n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.generator_cone_flat_polar_and_fixed hE).1
  rw [finset_box_sum_range_succ_head hK (g := fun j => coneSum (Finset.range (n + 1)) fun j' => S.G (profileOverlap p a c j j') n j E) n
    fun j hj => boxSum_mem hK fun j' _ => gen _ _ (hγ _ _) hj E]
  rw [DigitPartitions.finsetBoxSum_eq_zero (s := Finset.range (n + 1)) (u := fun j' => S.G (profileOverlap p a c 0 j') n 0 E)
    fun j' _ => S.level_zero_eq_zero (hγ _ _) hE, zero_box]
  unfold layeredDigitSum
  refine PrimeCoordinates.finsetBoxSum_congr fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [cut_difference_eq_sum_overlap_row ha hc m, S.level_sum_eq_finset_box_sum (fun j' _ => hγ _ _) (by omega) hE]

private theorem box_sum_common_blocks_right (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    (coneSum (Finset.range (n + 1)) fun j => coneSum (Finset.range (n + 1)) fun j' => S.G (profileOverlap p a c j j') n j' E) =
      layeredDigitSum S n c E := by
  have hγ : ∀ j j', SupportedWeight p (profileOverlap p a c j j') := profileOverlap_isWindowWeight ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), SupportedWeight p γ → l ≤ n → ∀ E : SampleDomain → ZMod (p ^ n),
      Cone (S.generators2 n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.generator_cone_flat_polar_and_fixed hE).1
  rw [box_sum_comm hK (Finset.range (n + 1)) (Finset.range (n + 1))
    (f := fun j j' => S.G (profileOverlap p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
  rw [finset_box_sum_range_succ_head hK (g := fun j' => coneSum (Finset.range (n + 1)) fun j => S.G (profileOverlap p a c j j') n j' E) n
    fun j' hj' => boxSum_mem hK fun j _ => gen _ _ (hγ _ _) hj' E]
  rw [DigitPartitions.finsetBoxSum_eq_zero (s := Finset.range (n + 1)) (u := fun j => S.G (profileOverlap p a c j 0) n 0 E)
    fun j _ => S.level_zero_eq_zero (hγ _ _) hE, zero_box]
  unfold layeredDigitSum
  refine PrimeCoordinates.finsetBoxSum_congr fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [cut_difference_eq_sum_overlap_column ha hc m, S.level_sum_eq_finset_box_sum (fun j _ => hγ _ _) (by omega) hE]

private theorem layered_pair_eq_box_sum_common_blocks (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {L L' : SampleDomain → ZMod (p ^ n)}
    (hU : Uniform2 (pair2 L L')) :
    layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L' = coneSum (Finset.range (n + 1)) fun j => coneSum (Finset.range (n + 1))
      fun j' => S.G (profileOverlap p a c j j') n j L ⊞₂ S.G (profileOverlap p a c j j') n j' L' := by
  obtain ⟨ℒ, hConeSpec, h₁, h₂⟩ := paired_generators_mem_common_cone2 S hU
  have hγ : ∀ j j', SupportedWeight p (profileOverlap p a c j j') := profileOverlap_isWindowWeight ha hc
  have m₁ : ∀ j ∈ Finset.range (n + 1), ∀ j', S.G (profileOverlap p a c j j') n j L ∈ ℒ := fun j hj j' =>
    h₁ _ (Cone.gen (Or.inl ⟨_, j, hγ j j', by simp at hj; omega, rfl⟩))
  have m₂ : ∀ j' ∈ Finset.range (n + 1), ∀ j, S.G (profileOverlap p a c j j') n j' L' ∈ ℒ := fun j' hj' j =>
    h₂ _ (Cone.gen (Or.inl ⟨_, j', hγ j j', by simp at hj'; omega, rfl⟩))
  rw [← box_sum_common_blocks_left S ha hc hU.of_pair_left, ← box_sum_common_blocks_right S ha hc hU.snd,
    ← FlatSubcone.finsetBoxSum_box hConeSpec (fun j hj => boxSum_mem hConeSpec fun j' _ => m₁ j hj j')
      (fun j _ => boxSum_mem hConeSpec fun j' hj' => m₂ j' hj' j)]
  refine PrimeCoordinates.finsetBoxSum_congr fun j hj => ?_
  exact (FlatSubcone.finsetBoxSum_box hConeSpec (fun j' _ => m₁ j hj j') (fun j' hj' => m₂ j' hj' j)).symm

private theorem cut_out_common_weight_eq_self (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (j j' : ℕ) :
    ZeroEstimates.cut2 p (profileOverlap p a c j j') = profileOverlap p a c j j' := by
  funext μ
  rw [cut_out_weight_apply]
  split_ifs with hμ
  · rfl
  · exact ((profileOverlap_isWindowWeight ha hc j j').2 μ hμ).symm

omit [Fact p.Prime] in
private theorem admissible_step_of_measurable_bounded {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : IsDecreasingProfile n (prefixProfile j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold prefixProfile; split_ifs
    · exact hm
    · exact measurable_const
  · unfold prefixProfile; split_ifs
    · exact hB μ
    · simp
  · unfold prefixProfile; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold prefixProfile; simp [show ¬ m < j by omega]

omit [Fact p.Prime] in
private theorem step_mono_of_le {γ : ℝ → ℝ≥0} {j j' : ℕ} (h : j' ≤ j) (i : ℕ) (μ : ℝ) :
    prefixProfile j' γ i μ ≤ prefixProfile j γ i μ := by
  unfold prefixProfile; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp

theorem frame_gram_lower_bound (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e)
    (hint : ∀ m, ∀ μ ∈ admissibleInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 (pair2 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L')
    (w : OnePoint (ZMod p)) :
    blockMinGram p n (a + c) e + ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (ZeroEstimates.cut2 p (b m - e m)) ≤
      pairing2 (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L') (pairedCone S n b e E₁ E₂ w) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  have hU := nondegenerate_pair_matrix_mul hE g hg
  have hLowerLeUpper : ∀ i, ∀ μ ∈ admissibleInterval p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rw [layered_pair_eq_box_sum_common_blocks S ha hc hU, inner_comm, ← sum_common_block_gram_eq ha hc hb he hLowerLeUpper]
  refine le_trans ?_ (sum_inner_le_inner_finset_box_sum _ _ _)
  refine Finset.sum_le_sum fun j hj => le_trans ?_ (sum_inner_le_inner_finset_box_sum _ _ _)
  refine Finset.sum_le_sum fun j' hj' => ?_
  simp only [Finset.mem_range] at hj hj'
  have hGammaMeasurable : Measurable (profileOverlap p a c j j') := (profileOverlap_isWindowWeight (p := p) ha hc j j').1.1
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  set B := max A C
  have hGammaLeB : ∀ μ, profileOverlap p a c j j' μ ≤ B := fun μ =>
    calc profileOverlap p a c j j' μ ≤ extendedProfile p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ extendedProfile p a c 0 μ := extendedProfile_antitone ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [extendedProfile, ↓reduceIte]
        exact max_le_max ((cut_out_weight_le _ μ).trans (hA 0 μ)) ((cut_out_weight_le _ μ).trans (hC 0 μ))
  have hbl : ∀ {k : ℕ} {F : SampleDomain → ZMod (p ^ n)}, k ≤ n → Uniform2 F →
      S.G (profileOverlap p a c j j') n k F = layeredDigitSum S n (prefixProfile k (profileOverlap p a c j j')) F := fun hk hF => by
    rw [layered_digit_sum_step_profile S hGammaMeasurable ⟨B, hGammaLeB⟩ hk hF, cut_out_common_weight_eq_self ha hc]
  rw [inner_comm, hbl (by omega) hU.of_pair_left, hbl (by omega) hU.snd]
  rcases le_total j' j with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact block_gram_le_basis_gram S (admissible_step_of_measurable_bounded hGammaMeasurable hGammaLeB (by omega)) (admissible_step_of_measurable_bounded hGammaMeasurable hGammaLeB (by omega))
      (fun i μ _ => step_mono_of_le h i μ) hb he hint hE g hg w
  · rw [max_eq_right h, min_eq_left h, box_comm]
    have hg' : IsUnit (Matrix.of ![g 1, g 0]).det := by
      rw [Matrix.det_fin_two] at hg ⊢
      have h' : Matrix.of ![g 1, g 0] 0 0 * Matrix.of ![g 1, g 0] 1 1 -
          Matrix.of ![g 1, g 0] 0 1 * Matrix.of ![g 1, g 0] 1 0 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [h']
      exact hg.neg
    exact block_gram_le_basis_gram S (admissible_step_of_measurable_bounded hGammaMeasurable hGammaLeB (by omega)) (admissible_step_of_measurable_bounded hGammaMeasurable hGammaLeB (by omega))
      (fun i μ _ => step_mono_of_le h i μ) hb he hint hE (Matrix.of ![g 1, g 0]) hg' w

theorem frame_gram_eq_of_ne (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e)
    (hca : ∀ m, ∀ μ ∈ admissibleInterval p, c m μ ≤ a m μ) (hint : ∀ m, ∀ μ ∈ admissibleInterval p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ)
    {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : SampleDomain → ZMod (p ^ n)}
    (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    pairing2 (layeredDigitSum S n a L ⊞₂ layeredDigitSum S n c L') (pairedCone S n b e E₁ E₂ w) =
      blockMinGram p n (a + c) e + ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a m ⊓ c m)) (ZeroEstimates.cut2 p (b m - e m)) := by
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  have hLowerLeUpper : ∀ i, ∀ μ ∈ admissibleInterval p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [blockMinGram, Finset.range_zero, Finset.sum_empty, add_zero, pairedCone, component2]
    rw [layered_digit_sum_depth_zero S, layered_digit_sum_depth_zero S, layered_digit_sum_depth_zero S, layered_digit_sum_depth_zero S, zero_box]
    simp
  have hnot : ¬ IsAdaptedProjectiveBasis E₁ E₂ w (ratio_scalar_descends (g 0) ![E₁, E₂]) (ratio_scalar_descends (g 1) ![E₁, E₂]) := by
    rintro ⟨-, -, -, -, u', hu'⟩
    obtain ⟨β, χ, hBetaChiSpec⟩ := exists_projectiveForm_change (E₁ := E₁) (E₂ := E₂) (Ne.symm hw)
    obtain ⟨ω, h1, h2⟩ := exists_of_nondegenerate_pair (nondegenerate_shear (p := p) hE v).1 0 1
    have hUAtOmega := hu ω
    have hUPrimeAtOmega := hu' ω
    have hz : slotCompression p 0 (0 : ZMod (p ^ n)) = 0 := by simp [slot_compression_zero_eq_val_cast2]
    rw [h1, hz, mul_zero] at hUAtOmega
    rw [hBetaChiSpec] at hUPrimeAtOmega
    simp only [h1, h2, mul_one, mul_zero, add_zero] at hUPrimeAtOmega
    rw [hUAtOmega] at hUPrimeAtOmega
    exact (mul_ne_zero u'.ne_zero (slot_zero_ne_zero_of_isUnit hn β.isUnit)) hUPrimeAtOmega.symm
  rw [gram_projective_pair_eq_cross_block_sum S hn ha hc hca hb he hLowerLeUpper hE g hg hnot]
  exact blockGram_add_eq_inf_term ha hc hb he hca hLowerLeUpper

end ZeroEstimates.Cone
