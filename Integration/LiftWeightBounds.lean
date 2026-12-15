import P.M57609

/-!
# Locate lifted weight constraints on the grid

A point in the truncated strip determines the second coordinate up
to an error of Δ. The lift locates the reflected first coordinate y
within 3 of a grid point. Summing these errors and applying the scale
inequalities gives the two bounds around weight N. For a weighted
half-space the upper bound on each weight is essential.

Reading edition of project 11, P.M83101.
-/

open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open MeasureTheory
open w439130.w873140.w991617 renaming w938749 → tolerance
open w357961.w560388.w779380 renaming v080436 → PairSample, v957874 → weightedSum,
  w340883 → pairSum, w478944 → BoxParameters, w207321 → GeometricPoint,
  w261979 → measurable_weightedSum
open w357961.w560388.w846893 renaming v973332 → WittCoordIdx
open w439130.w873140 renaming v394629 → boxParameters, w344962 → ScaleInequalities,
  w404436 → gridWeight, w614340 → gridCoordinateWeight, w185648 → originalAtom,
  w725681 → LocalData, w682442 → WeightBoundInput
open w357961.w560388.w779380.w478944 renaming w178482 → outerRegion, w179815 → outerTail,
  w207015 → strip, w682062 → truncatedStrip, w880542 → measurable_y,
  w352401 → measurable_outerRegion, w190127 → measurable_outerTail,
  w041753 → measurable_truncatedStrip
open w357961.w560388.w779380.w207321 renaming v129527 → tailCell, w536150 → zero_shift
open w357961.w560388.w779380.w420888 renaming w020777 → gridRange_mono, v796781 → gridRange_le
open w357961.w420018 renaming w872841 → cell_mono, w391559 → cell_inter, w816944 → cell_union

-- Project 11 · P.M83101 · lines 11–34
-- Compare the second coordinate with y on the truncated strip.
section Strip
variable {B : Type} (P : BoxParameters)

private theorem second_coordinate_bounds {ω : PairSample B} (h : ω ∈ truncatedStrip P) (β : B) :
    P.y ω β - P.Δ ≤ (ω β).2 ∧ (ω β).2 < P.y ω β := by
  simp only [truncatedStrip, strip, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  have hStrip := (h.1 β)
  simp only [BoxParameters.y, pairSum] at hStrip ⊢
  constructor <;> linarith [hStrip.1, hStrip.2]

private theorem truncatedStrip_subset_outer : (truncatedStrip P : Set (PairSample B)) ⊆ outerRegion P := by
  intro ω h
  simp only [truncatedStrip, strip, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  exact fun β => ⟨(h.1 β).1, (h.2 β).1⟩

private theorem measurable_near_grid_point [Finite B] (τ : B → ℝ) (r : ℝ) :
    MeasurableSet {ω : PairSample B | ∀ β, |P.y ω β - τ β| ≤ r} := by
  have := Fintype.ofFinite B
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply β).comp (measurable_y P)).sub_const _)) measurable_const

end Strip

-- Project 11 · P.M83101 · lines 36–57
-- The scale absorbs the error 3 + Δ per coordinate into eN.
variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem gridWeight_one (t : WittCoordIdx dep → ℕ) : gridWeight p 1 t = ∑ β, gridCoordinateWeight p t β := by
  simp [gridWeight]

private theorem scale_absorbs_errors [Fact p.Prime] [DecidableEq ι] {n : ℕ} {a e σ : ℝ} (scale : ScaleInequalities)
    (S : LocalData p dep n a e σ) :
    3 * (Fintype.card (WittCoordIdx dep) : ℝ) +
        Fintype.card (WittCoordIdx dep) * (boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ).Δ ≤
      e * (boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ).N ∧
    0 ≤ (Fintype.card (WittCoordIdx dep) : ℝ) * (boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ).Δ ∧
    (boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ).N ≤
      (boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ).R := by
  obtain ⟨h80, -, h2, hScale, -, -, hSize, -⟩ := scale _ n a e σ _ S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (WittCoordIdx dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have hR : (boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ).R = σ ^ 2 := rfl
  have hΔ : 3 ≤ (boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ).Δ := by linarith
  have hσ : 1 ≤ σ := by nlinarith [one_le_mul_of_one_le_of_one_le hb hn]
  refine ⟨?_, by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ Fintype.card (WittCoordIdx dep))]
  · rw [hR]
    nlinarith

-- Project 11 · P.M83101 · lines 59–72
-- Inside the strip, the first alternative in the outer tail is impossible.
private theorem weight_lower_bound_of_tail {P : BoxParameters} {t : WittCoordIdx dep → ℕ}
    {ω : PairSample (WittCoordIdx dep)} (hO : ω ∈ outerTail P)
    (hg : ω ∈ truncatedStrip P) (hω : ∀ β, |P.y ω β - gridCoordinateWeight p t β| ≤ 3) :
    P.N - 3 * Fintype.card (WittCoordIdx dep) ≤ gridWeight p 1 t := by
  obtain ⟨-, hTail⟩ := hO
  have hsum : P.N ≤ ∑ β, (ω β).2 := by
    rcases hTail with ⟨β, hβ⟩ | h
    · simp only [truncatedStrip, strip, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
      exact absurd hβ (not_le.2 (hg.1 β).2)
    · exact h
  have key : ∑ β, ((ω β).2 - 3) ≤ ∑ β, gridCoordinateWeight p t β := Finset.sum_le_sum fun β _ => by
    linarith [(second_coordinate_bounds P hg β).2, (abs_le.1 (hω β)).2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  rw [gridWeight_one]
  linarith

-- Project 11 · P.M83101 · lines 74–131
-- First compare the cells, then transfer the two inclusions to the grid.
theorem liftWeightBounds : WeightBoundInput := by
  intro scale p _ ι _ _ dep n a e σ S
  obtain ⟨hError, hNonneg, hRadius⟩ := scale_absorbs_errors scale S
  have he := (tolerance S.sizes).1
  set P := boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ
  have hO : ∀ {t : WittCoordIdx dep → ℕ} {ω : PairSample (WittCoordIdx dep)},
      ω ∈ outerTail P → ω ∈ truncatedStrip P →
      (∀ β, |P.y ω β - gridCoordinateWeight p t β| ≤ 3) → (1 - e) * P.N ≤ gridWeight p 1 t :=
    fun hO hg hω => by linarith [weight_lower_bound_of_tail (p := p) hO hg hω]
  have mOuter := measurable_outerRegion P (B := WittCoordIdx dep)
  have mTail := measurable_outerTail P (B := WittCoordIdx dep)
  have mStrip := measurable_truncatedStrip P (B := WittCoordIdx dep)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- The discarded part of the outer region lies inside the tail.
  · refine cell_mono S.X.C (mOuter.diff mStrip) mTail
      (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
    by_contra hTail
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hTail
    refine hg ⟨fun β => ⟨(hM β).1, hTail.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
    have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
    linarith [hTail.2]
  · exact cell_mono S.X.C mTail mOuter Set.inter_subset_left.eventuallyLE
  -- A high grid point only sees cells in the tail.
  · refine gridRange_le S.Z.G fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono ?_)
    refine cell_mono S.X.C (mStrip.inter (measurable_near_grid_point _ _ _)) mTail
      (LE.le.eventuallySubset fun ω ⟨hg, hω⟩ => ⟨truncatedStrip_subset_outer _ hg, .inr ?_⟩)
    have key : ∑ β, (gridCoordinateWeight p t β - (3 + P.Δ)) ≤ ∑ β, (ω β).2 :=
      Finset.sum_le_sum fun β _ => by
        linarith [(second_coordinate_bounds _ hg β).1, (abs_le.1 (hω β)).1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    have ht' : (1 + e) * P.N ≤ ∑ β, gridCoordinateWeight p t β := by
      simpa [gridWeight_one] using ht
    change P.N ≤ ∑ β, (ω β).2
    nlinarith
  -- Conversely every grid point reached from the tail has nearly full weight.
  · exact (S.Z.L.lift_le _ mTail).trans
      (gridRange_mono S.Z.G fun t ⟨ω, ⟨hTail, hg⟩, hω⟩ _ => hO hTail hg hω)
  -- A weighted half-space may also contain points of the tail. Keep that alternative.
  · intro w γ hw
    have mHalfspace : MeasurableSet {ω : PairSample (WittCoordIdx dep) |
        γ * P.N ≤ weightedSum 0 (fun β => w β.1.1) ω} :=
      measurableSet_le measurable_const (measurable_weightedSum _ _)
    let X := S.X.tow207321
    have hAtom : originalAtom X P (.c w γ) =
        S.X.C.cell ((outerRegion P) ∩ {ω | γ * P.N ≤ weightedSum 0 (fun β => w β.1.1) ω} ∪ (outerTail P)) := by
      rw [originalAtom, zero_shift X, GeometricPoint.M, tailCell, ← cell_inter S.X.C _ _ mOuter mHalfspace,
        ← cell_union S.X.C _ _ (mOuter.inter mHalfspace) mTail]
    rw [hAtom]
    refine (S.Z.L.lift_le _ ((mOuter.inter mHalfspace).union mTail)).trans
      (gridRange_mono S.Z.G fun t ⟨ω, ⟨hE, hg⟩, hω⟩ _ => ?_)
    rcases hE with ⟨-, hγ⟩ | hTail
    · refine .inl ?_
      simp only [Set.mem_ofPred_eq, weightedSum, Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add] at hγ
      have key : ∑ β, ((w β.1.1 : ℝ) * (ω β).2 - 3) ≤ ∑ β, (w β.1.1 : ℝ) * gridCoordinateWeight p t β :=
        Finset.sum_le_sum fun β _ => by
          have h0 : (0 : ℝ) ≤ w β.1.1 := (w β.1.1).2
          have h1 : (w β.1.1 : ℝ) ≤ 1 := by exact_mod_cast hw β.1.1
          have hc : (ω β).2 - 3 ≤ gridCoordinateWeight p t β := by
            linarith [(second_coordinate_bounds _ hg β).2, (abs_le.1 (hω β)).2]
          nlinarith [mul_le_mul_of_nonneg_left hc h0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
      change _ ≤ gridWeight p (fun l => (w l : ℝ)) t
      simp only [gridWeight]
      nlinarith
    · exact .inr (hO hTail hg hω)

end RationalAbcReading.Original
