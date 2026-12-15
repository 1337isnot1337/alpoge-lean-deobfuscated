/- Reading edition
Decomposes prime-power modular variables into base-prime digit families, proves digit
nondegeneracy and entropy bounds, and establishes an exact norm-squared upper bound for
weighted truncation box sums.
-/

module

public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.F.FlatConeNormSqExpansion
public import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.Auxiliary.U.UniformCoordinateCouplings

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.FixedSiteApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

instance instFactPrime (E : ZeroDensityData2 L) : Fact E.P.Prime := ⟨(E.p.1.P).prop⟩

theorem reduce_eq_proj_reduce (E : ZeroDensityData2 L) {j r q : ℕ} (h : j ≤ r) (X : SampleDomain → ResidueVector E.w.D q) (ω : SampleDomain) (c : E.w.D) :
    E.upper_companion j X ω c = reduce2 E.P j (E.upper_companion r X ω c) := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ (Fact.out : E.P.Prime).ne_zero⟩
  simp only [ZeroDensityData2.upper_companion, ZeroEstimates.Field.coordReduce, reduce2]
  rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow _ h)]

def truncModPow (E : ZeroDensityData2 L) {r : ℕ} (j : ℕ) (V : SampleDomain → ResidueVector E.w.D (E.P ^ r)) : SampleDomain → ResidueVector E.w.D (E.P ^ j) :=
  fun ω c => reduce2 E.P j (V ω c)

theorem reduce_eq_truncModPow_reduce (E : ZeroDensityData2 L) {j r q : ℕ} (h : j ≤ r) (X : SampleDomain → ResidueVector E.w.D q) :
    E.upper_companion j X = truncModPow E j (E.upper_companion r X) :=
  funext fun ω => funext fun c => reduce_eq_proj_reduce E h X ω c

theorem truncModPow_eq_iff_digits_eq (E : ZeroDensityData2 L) {j r : ℕ} (h : j ≤ r) (V : SampleDomain → ResidueVector E.w.D (E.P ^ r)) (ω ω' : SampleDomain) :
    truncModPow E j V ω = truncModPow E j V ω' ↔ ∀ c, ∀ l < j, slotCompression E.P l (V ω c) = slotCompression E.P l (V ω' c) := by
  rw [funext_iff]
  exact forall_congr' fun c => DigitPartitionGeometry.reduce_eq_iff_low_digits_eq h

def digitFamily (E : ZeroDensityData2 L) {r : ℕ} (V : SampleDomain → ResidueVector E.w.D (E.P ^ r)) : Fin r × E.w.D → SampleDomain → ZMod E.P :=
  fun a ω => slotCompression E.P (a.1 : ℕ) (V ω a.2)

theorem nondegenerate_digitFamily (E : ZeroDensityData2 L) {r : ℕ} {V : SampleDomain → ResidueVector E.w.D (E.P ^ r)} (hU : Uniform2 V) :
    Uniform2 fun ω a => digitFamily E V a ω := by
  let f : ResidueVector E.w.D (E.P ^ r) → (Fin r × E.w.D → ZMod E.P) := fun v a => slotCompression E.P (a.1 : ℕ) (v a.2)
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun v v' hImageEq => funext fun c => DigitPartitionGeometry.eq_of_digits_eq fun i hi => ?_, ?_⟩
    · exact congrFun hImageEq (⟨i, hi⟩, c)
    · simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, ZeroEstimates.Field.ResidueVector]
      rw [← pow_mul]
  exact DigitPartitionGeometry.nondegenerate_comp_bijective hU hf

theorem entropy_mod_pow_le (E : ZeroDensityData2 L) {j : ℕ} {Z : SampleDomain → ResidueVector E.w.D (E.P ^ j)} (h : Loc Z) :
    H Z ≤ (j : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  refine (AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.entropy_le_log_card2 h).trans (le_of_eq ?_)
  simp only [ZeroEstimates.Field.ResidueVector, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

def lowDigitIndices (E : ZeroDensityData2 L) (r j : ℕ) : Finset (Fin r × E.w.D) :=
  Finset.univ.filter fun a => (a.1 : ℕ) < j + 1

def weightedTruncSum (E : ZeroDensityData2 L) {r : ℕ} (σ : ℕ → ℝ) (V : SampleDomain → ResidueVector E.w.D (E.P ^ r)) : E.w.W.M.F :=
  coneSum (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • partitionValue E.w.W (truncModPow E (j + 1) V)

theorem reduction_sum_eq_weightedTruncSum (E : ZeroDensityData2 L) (σ : ℕ → ℝ) {r q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) :
    E.piSuffixProd σ r X = weightedTruncSum E σ (E.upper_companion r X) := by
  unfold ZeroDensityData2.piSuffixProd weightedTruncSum
  refine DigitPartitionGeometry.finsetBoxSum_congr fun j hj => ?_
  rw [reduce_eq_truncModPow_reduce E (Nat.succ_le_of_lt (Finset.mem_range.1 hj)) X]

theorem weightedTruncSum_norm_sq_le (E : ZeroDensityData2 L) {r : ℕ} (σ : ℕ → ℝ) {V : SampleDomain → ResidueVector E.w.D (E.P ^ r)}
    (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hU : Uniform2 V) :
    norm2 (weightedTruncSum E σ V) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
  have : E.w.W.IsDense := ZeroEstimates.Field.Ext.isDense E.w.toExt
  have hFamilyNondegenerate := nondegenerate_digitFamily E hU
  obtain ⟨indexFamily, hI⟩ := nondegenerate_family_iff.1 hFamilyNondegenerate
  have hx : ∀ a, InFixedPolar (partitionValue E.w.W (digitFamily E V a)) ∧ Invariant2 (digitFamily E V a) (partitionValue E.w.W (digitFamily E V a)) :=
    fun a => ⟨polar_partitionElement (indexFamily a).1, partitionElement_fixedByStabilizer (indexFamily a).1⟩
  obtain ⟨𝒦, hFamilySpec, hmem, -⟩ := exists_flatSubcone_of_indep hI hx
  have hF : ∀ j < r, partitionValue E.w.W (truncModPow E (j + 1) V) = coneSum (lowDigitIndices E r j) fun a => partitionValue E.w.W (digitFamily E V a) := by
    intro j hj
    refine partitionElement_eq_boxSum hFamilyNondegenerate _ fun ω ω' => ?_
    rw [truncModPow_eq_iff_digits_eq E (Nat.succ_le_of_lt hj) V ω ω']
    simp only [lowDigitIndices, Finset.mem_filter, Finset.mem_univ, true_and, digitFamily]
    constructor
    · intro h a ha
      exact h a.2 a.1 ha
    · intro h c l hl
      exact h (⟨l, by omega⟩, c) hl
  have hK : ∀ j ∈ Finset.range r, partitionValue E.w.W (truncModPow E (j + 1) V) ∈ 𝒦 := by
    intro j hj
    rw [hF j (Finset.mem_range.1 hj)]
    exact (DigitPartitionGeometry.toClosedCone hFamilySpec).coneSum fun a _ => hmem a
  have hloc : ∀ j, Loc (truncModPow E j V) := fun j => Loc.comp hU.1 (fun v c => reduce2 E.P j (v c))
  have hOrderedStepRelation : ∀ a b, a ≤ b → b < r → determinedBy (truncModPow E (a + 1) V) (truncModPow E (b + 1) V) := by
    intro a b hab hb ω ω' hω
    have e := (truncModPow_eq_iff_digits_eq E (by omega : b + 1 ≤ r) V ω ω').1 hω
    exact (truncModPow_eq_iff_digits_eq E (by omega : a + 1 ≤ r) V ω ω').2 fun c l hl => e c l (by omega)
  have hip : ∀ a ∈ Finset.range r, ∀ b ∈ Finset.range r,
      pairing2 (partitionValue E.w.W (truncModPow E (a + 1) V)) (partitionValue E.w.W (truncModPow E (b + 1) V)) ≤
        ((min a b + 1 : ℕ) : ℝ) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
    intro a ha b hb
    rw [Finset.mem_range] at ha hb
    rcases le_total a b with hab | hab
    · rw [inner_comm, gram_partitionElement_of_coarser (hloc (b + 1)) (hOrderedStepRelation a b hab hb), min_eq_left hab]
      exact entropy_mod_pow_le E (hloc _)
    · rw [gram_partitionElement_of_coarser (hloc (a + 1)) (hOrderedStepRelation b a hab ha), min_eq_right hab]
      exact entropy_mod_pow_le E (hloc _)
  unfold weightedTruncSum
  rw [norm_sq_box_sum_smul_of_flat hFamilySpec _ _ _ hK]
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) * (((σ b - σ (b + 1)).toNNReal : ℝ≥0) : ℝ) *
          pairing2 (partitionValue E.w.W (truncModPow E (a + 1) V)) (partitionValue E.w.W (truncModPow E (b + 1) V))
      ≤ ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
          (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ) *
            (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        rw [hΔ, hΔ, mul_assoc _ _ (Fintype.card E.w.D * Real.log (E.P : ℝ))]
        exact mul_le_mul_of_nonneg_left (hip a ha b hb)
          (mul_nonneg (sub_nonneg.2 (hσ (Nat.le_succ a))) (sub_nonneg.2 (hσ (Nat.le_succ b))))
    _ = Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 := by
        rw [← double_sum_diff_mul_min_eq_sum_sq σ r h0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring

end ZetaTheory.ZeroDensityData2.FixedSiteApproximation

end
