/- Reading edition
Combinatorial facts about the block partition and its cells, including uniqueness,
disjointness, measurability, evaluation of weights and level sets on cells, and several
numeric size bounds.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.ZeroEstimates.M.MixedRadixResidueSplitting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CellBlocks
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : ZeroDensityData2 L)

theorem false_of_mem_distinct_cells {t t' : ℕ} (h : t ≠ t') {μ : ℝ} (h1 : μ ∈ E.g.schemeTensor t) (h2 : μ ∈ E.g.schemeTensor t') :
    False := by
  wlog hlt : t < t' generalizing t t'
  · exact this (Ne.symm h) h2 h1 (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h))
  simp only [ExtendedGridPoint.schemeTensor, Set.mem_Ioc] at h1 h2
  have hη := E.g.etaPos
  have hβ := E.g.betaPos
  have hc : (t : ℝ) + 1 ≤ t' := by exact_mod_cast Nat.succ_le_of_lt hlt
  have : E.g.β * Real.exp ((t + 1) * E.g.η) ≤ E.g.β * Real.exp (t' * E.g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc hη.le)) hβ.le
  linarith [h1.2, h2.1]

theorem block_index_unique2 {i j j' : ℕ} (h : i ∈ E.gradedFamily j) (h' : i ∈ E.gradedFamily j') : j = j' := by
  simp only [ZeroDensityData2.gradedFamily, Finset.mem_Ico] at h h'
  have key : ∀ a b : ℕ, i ∈ Finset.Ico (a * E.N₁) ((a + 1) * E.N₁ - 1) → b * E.N₁ ≤ i → ¬ a < b := by
    intro a b ha hb hab
    rw [Finset.mem_Ico] at ha
    have h3 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ hab
    exact lt_irrefl i (lt_of_lt_of_le (lt_of_lt_of_le ha.2 (Nat.sub_le _ _)) (h3.trans hb))
  rcases lt_trichotomy j j' with hl | he | hg
  · exact absurd hl (key j j' (Finset.mem_Ico.2 h) h'.1)
  · exact he
  · exact absurd hg (key j' j (Finset.mem_Ico.2 h') h.1)

theorem mem_cell_union_iff_mem_block {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.schemeTensor i) : μ ∈ E.bandSet j ↔ i ∈ E.gradedFamily j := by
  simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact (false_of_mem_distinct_cells E hti hμt hμ).elim
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem cell_unions_disjoint {j j' : ℕ} (h : j ≠ j') {μ : ℝ} (h1 : μ ∈ E.bandSet j) (h2 : μ ∈ E.bandSet j') :
    False := by
  simp only [ZeroDensityData2.bandSet, Set.mem_iUnion, exists_prop] at h1
  obtain ⟨t, ht, hμ⟩ := h1
  exact h (block_index_unique2 E ht ((mem_cell_union_iff_mem_block E hμ).1 h2))

theorem measurableSet_cell_union (j : ℕ) : MeasurableSet (E.bandSet j) :=
  Finset.measurableSet_biUnion _ fun t _ => by unfold ExtendedGridPoint.schemeTensor; exact measurableSet_Ioc

theorem lt_top_index_of_mem_block {t j : ℕ} (ht : t ∈ E.gradedFamily j) (hj : j < E.index7) : t < E.g.K := by
  simp only [ZeroDensityData2.gradedFamily, Finset.mem_Ico] at ht
  have h3 : (j + 1) * E.N₁ ≤ E.index7 * E.N₁ := Nat.mul_le_mul_right _ hj
  rw [E.primeField, mul_comm]
  exact lt_of_lt_of_le (lt_of_lt_of_le ht.2 (Nat.sub_le _ _)) h3

theorem indicator_block_eq_zero_of_mem_other {j otherIndex : ℕ} {μ : ℝ} (h0 : μ ∈ E.bandSet otherIndex) (hj : j ≠ otherIndex) :
    (E.bandSet j).indicator (1 : ℝ → ℝ≥0) μ = 0 :=
  Set.indicator_of_notMem (fun h => cell_unions_disjoint E hj h h0) _

theorem weight_apply_of_mem_cell (v : WeightProfile L) {τ : L ≃ₐ[ℚ] L} {k otherIndex : ℕ} {μ : ℝ} (hj0 : otherIndex < E.index7)
    (h0 : μ ∈ E.bandSet otherIndex) : E.weight3 v τ k μ = v τ otherIndex k := by
  unfold ZeroDensityData2.weight3
  rw [Finset.sum_eq_single otherIndex]
  · rw [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
  · intro j _ hj
    rw [indicator_block_eq_zero_of_mem_other E h0 hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem weight_eq_zero_of_not_mem (v : WeightProfile L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.index7, μ ∉ E.bandSet j) :
    E.weight3 v τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [Set.indicator_of_notMem (h j (Finset.mem_range.1 hj)), mul_zero]

theorem level_apply_of_mem_cell (f : DepthProfile L) {τ : L ≃ₐ[ℚ] L} {k otherIndex : ℕ} {μ : ℝ} (hj0 : otherIndex < E.index7)
    (h0 : μ ∈ E.bandSet otherIndex) : E.weightLevelSet f τ k μ = if k < f τ otherIndex then 1 else 0 := by
  unfold ZeroDensityData2.weightLevelSet
  rw [Finset.sum_eq_single otherIndex]
  · by_cases hk : k < f τ otherIndex
    · rw [if_pos hk, if_pos hk, Set.indicator_of_mem h0, Pi.one_apply]
    · rw [if_neg hk, if_neg hk]
  · intro j _ hj
    by_cases hk : k < f τ j
    · rw [if_pos hk, indicator_block_eq_zero_of_mem_other E h0 hj]
    · rw [if_neg hk]
  · intro h
    exact absurd (Finset.mem_range.2 hj0) h

theorem level_eq_zero_of_not_mem (f : DepthProfile L) {τ : L ≃ₐ[ℚ] L} {k : ℕ} {μ : ℝ} (h : ∀ j < E.index7, μ ∉ E.bandSet j) :
    E.weightLevelSet f τ k μ = 0 :=
  Finset.sum_eq_zero fun j hj => by
    by_cases hk : k < f τ j
    · rw [if_pos hk, Set.indicator_of_notMem (h j (Finset.mem_range.1 hj))]
    · rw [if_neg hk]

theorem mem_orbit_reps (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.index7) : E.frobeniusNormalize (τ, j) ∈ E.siteImage := by
  classical
  unfold ZeroDensityData2.siteImage
  exact Finset.mem_image_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩)

open Classical in
theorem total_update_add_eq (f : DepthProfile L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.index7) (x : ℕ) :
    E.total_layout_size_le (Function.update f τ (Function.update (f τ) j x)) + f τ j = E.total_layout_size_le f + x := by
  have h1 : ∀ g : DepthProfile L, E.total_layout_size_le g = (∑ j' ∈ Finset.range E.index7, g τ j') +
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.index7, g τ' j' :=
    fun g => (Finset.add_sum_erase _ _ (Finset.mem_univ τ)).symm
  have h2 : ∀ φ : ℕ → ℕ, ∑ j' ∈ Finset.range E.index7, φ j' = φ j + ∑ j' ∈ (Finset.range E.index7).erase j, φ j' :=
    fun φ => (Finset.add_sum_erase _ _ (Finset.mem_range.2 hj)).symm
  rw [h1 (Function.update f τ (Function.update (f τ) j x)), h1 f,
    h2 (Function.update f τ (Function.update (f τ) j x) τ), h2 (f τ)]
  have e1 : ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.index7,
      Function.update f τ (Function.update (f τ) j x) τ' j' =
      ∑ τ' ∈ Finset.univ.erase τ, ∑ j' ∈ Finset.range E.index7, f τ' j' :=
    Finset.sum_congr rfl fun τ' hτ' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hτ')]
  have e2 : ∑ j' ∈ (Finset.range E.index7).erase j, Function.update f τ (Function.update (f τ) j x) τ j' =
      ∑ j' ∈ (Finset.range E.index7).erase j, f τ j' :=
    Finset.sum_congr rfl fun j' hj' => by
      rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj')]
  rw [e1, e2, Function.update_self, Function.update_self]
  ring

theorem card_galois_le_scale_div_four : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z / 4 := by
  have hc : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card E.w.D := by
    rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), IsGalois.card_aut_eq_finrank,
      Module.finrank_eq_card_basis E.w.b]
  have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast E.primeBound
  have hP : (5 : ℝ) ^ Fintype.card E.w.D ≤ E.Z :=
    (pow_le_pow_left₀ (by norm_num) h5 _).trans E.pow_le
  have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 4) (Fintype.card E.w.D)
  norm_num at hb
  rw [hc]
  linarith

theorem num_blocks_le_scale_div_two : (E.index7 : ℝ) ≤ E.Z / 2 := by
  have h1 : 2 * E.index7 ≤ E.g.K := by
    rw [E.primeField]
    exact Nat.mul_le_mul_right _ E.hFiberCondition
  have h2 : (2 * E.index7 : ℝ) ≤ E.g.K := by exact_mod_cast h1
  linarith [E.hKLe12]

theorem upsilon_le_one_add_two_scale : (E.υ : ℝ) ≤ 1 + 2 * E.Z := by
  have hZNonneg : (0 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hFiveLeP : (5 : ℝ) ≤ E.P := by exact_mod_cast E.primeBound
  have hPPos : (0 : ℝ) < E.P := by linarith
  have hOneLeLogP : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le hPPos]
    have := Real.exp_one_lt_d9
    linarith
  have hPowUpsLe : (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.hLoUpper
  have hpos : 0 < (E.P : ℝ) ^ E.υ := pow_pos hPPos _
  have hlo : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hPowUpsLe
    linarith
  have hl := Real.log_le_log hpos hPowUpsLe
  rw [Real.log_pow, Real.log_mul hPPos.ne' hlo, Real.log_pow] at hl
  have hs : Real.sqrt E.Z ≤ E.Z := by
    nlinarith [Real.sq_sqrt hZNonneg, Real.sqrt_nonneg E.Z, mul_self_nonneg (Real.sqrt E.Z - 1), E.hundred_le]
  have hLogLoLe : Real.log E.sc.lo ≤ E.Z := E.hLoPrimeBound.trans hs
  by_contra hc
  push_neg at hc
  have h3 := mul_lt_mul_of_pos_right hc (lt_of_lt_of_le one_pos hOneLeLogP)
  have h4 := mul_le_mul_of_nonneg_left hOneLeLogP hZNonneg
  push_cast at hl h3
  nlinarith

theorem le_ceil_pow_five_of_le_cube {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  exact Nat.cast_le.1 ((hr.trans (pow_le_pow_right₀ hOneLeZ (by norm_num))).trans (Nat.le_ceil _))

theorem reduce_apply_eq_cast (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [ZeroDensityData2.upper_companion, coordReduce, ZeroEstimates.Field.repr_integerLift, Int.cast_natCast]

theorem decomposition_eq {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : E.top = E.P ^ r * E.complementModulus r := by
  unfold ZeroDensityData2.top ZeroDensityData2.complementModulus
  rw [← pow_add, Nat.add_sub_cancel' (le_ceil_pow_five_of_le_cube E hr)]

theorem nondegenerate_pair_reduce2 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : SampleDomain → ResidueVector E.w.D E.top)
    (H : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (h : Uniform2 (fun o => (X o, H o))) : Uniform2 (pair2 (E.upper_companion r X) H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := decomposition_eq E hr
  have hres : E.upper_companion r X = fun o => reduceCoords (E.P ^ r) (X o) := by
    funext o j
    rw [reduce_apply_eq_cast]
    rfl
  have hbij := MixedRadixSplit.bijective_low_high_split E.w.D (E.P ^ r) (E.complementModulus r) htop
  have hf : Function.Bijective (fun p : ResidueVector E.w.D E.top × ResidueVector E.w.D (E.complementModulus r) =>
      ((reduceCoords (E.P ^ r) p.1, p.2), highResidues (E.P ^ r) (E.complementModulus r) p.1)) := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨h1, h2⟩, h3⟩ := he
      have hx : x = x' := hbij.1 (Prod.ext h1 h3)
      rw [hx, h2]
    · rintro ⟨⟨a, y⟩, t⟩
      obtain ⟨x, hx⟩ := hbij.2 (a, t)
      simp only [Prod.mk.injEq] at hx
      exact ⟨(x, y), by simp [hx.1, hx.2]⟩
  have hU := MixedRadixSplit.nondegenerate_comp_bijective2 h hf
  rw [hres]
  exact Locality.nondegenerate_fst_of_pair (E := fun o => (reduceCoords (E.P ^ r) (X o), H o))
    (E' := fun o => highResidues (E.P ^ r) (E.complementModulus r) (X o)) hU

end ZetaTheory.ZeroDensityData2.CellBlocks

end
