import RationalAbc.LocalEstimate.ThresholdRegression
import Integration.LocalEstimateInputs
import P.M16955
import P.M04207
import P.M06831
import P.M43550
import P.M69934
import P.M77897

/-!
# Extending a geometric point by thresholds

For a pair (x, y) at level j the threshold has linear predictor
x + (j x + y) / (j + 1). Its unexplained variance is at most 2κ.
The joint Gaussian bound therefore controls a threshold event over
any measurable cell with predictor at most c − s, for s ≥ 0 and κ > 0.

Reading edition of project 11, P.M86419. The predictor and its variance
are in RationalAbc.LocalEstimate.ThresholdRegression, which also proves
the probability estimate used in the last step.
-/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open w357961 w357961.w322504 w357961.v747052 w357961.w903466 w357961.w080701 w357961.w560388
open w357961.w560388.w779380
open w357961.w560388.w779380.w049257
open w357961 renaming w420018 → CellMeasure
open w357961.w080701 renaming v663444 → basisVector, w381257 → filtrationSum
open w357961.w903466 renaming w530770 → polarization, w225675 → filtrationNorm, w044525 → polarization_comm,
  w206583 → polarization_self
open w357961.w560388 renaming w169362 → transportFiltration, v642264 → levelSpace,
  w232462 → levelSpace_zero, v645707 → CenteredGaussian, w686169 → exists_joint_law
open w357961.w560388.w779380 renaming v080436 → PairSample, w704127 → CoordinateData,
  w616670 → shiftedFiltration
open w357961.w560388.w779380.w049257 renaming w174216 → levelSelector, w119480 → levelSelector_zero,
  w483902 → evaluate_zero, w338109 → evaluate_sum, w604890 → evaluate_selector,
  w011158 → polarization_add, w460754 → selector_covariance
open w357961.w322504 renaming w553964 → lengthOf
-- ThresholdExtensionInput is defined in LocalEstimateInputs (P.M57609, line 12).
open RationalAbcReading.LocalEstimate (pairPredictor pair_threshold_tail)

-- Project 11 · P.M86419 · lines 17–30
-- The first coordinate includes level zero, where the level subspace
-- is bottom. For positive levels use the evaluation of a selector.
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → w131897 → ZMod (p ^ n)}

section Thresholds
variable (d : CoordinateData ζ κ j E)

private theorem first_level_image (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    transportFiltration (d.b.w553964 β) ((d.b.X β).ζ (levelSpace (basisVector 0) i)) =
      ζ E (levelSelector n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [levelSpace_zero, (d.b.X β).w727006.bot, levelSelector_zero,
      evaluate_zero h d.w405995, transportFiltration, w322504.w608777]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [evaluate_selector h d.w405995 _ ⟨i, lt⟩, v040221] using
      d.b.w166783 β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

-- Project 11 · P.M86419 · lines 32–44
-- Read the second coordinate one level higher. At translation zero
-- the shifted first filtration recovers the original first direction.
private theorem second_level_image (β : σ) {i : ℕ} (hi : i ≤ j β) :
    transportFiltration (d.b.w553964 β) ((d.b.X β).ζ (levelSpace (basisVector 1) (i + 1))) =
      ζ E (levelSelector n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.w919275 β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (evaluate_selector h d.w405995 (β, true) ⟨i, _⟩).symm

private theorem translated_first_filtration (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.v663616 β z).up =
      transportFiltration (d.b.w553964 β) ((d.b.X β).ζ (levelSpace (basisVector 0 + z • basisVector 1) (j β + 1))) :=
  congrArg (transportFiltration (d.b.w553964 β)) ((d.b.X β).w744189 z)

private theorem first_filtration (β : σ) :
    (d.v663616 β 0).up =
      transportFiltration (d.b.w553964 β) ((d.b.X β).ζ (levelSpace (basisVector 0) (j β + 1))) := by
  rw [translated_first_filtration, _root_.zero_smul, add_zero]

-- Project 11 · P.M86419 · lines 46–54
-- Use a Boolean tag to distinguish the two coordinates of each pair.
private def coordinateFiltration : σ × Bool → w357961.w560388.w816164 W.M
  | (β, false) => d.v663616 β 0
  | (β, true) => d.v598741 β

private theorem coordinateFiltration_up : ∀ q, (coordinateFiltration d q).up = ζ E (levelSelector n q (j q.1 + 1))
  | (β, false) => (first_filtration d β).trans (first_level_image d β le_rfl)
  | (β, true) => second_level_image d β le_rfl

private def flattenedCells : CellMeasure (σ × Bool → ℝ) (W.M.Sub Unit) :=
  d.C.v663963 (flat σ) (flat σ).measurable
-- Project 11 · P.M86419 · lines 56–66
-- Upper and lower half-spaces identify the flattened coordinates
-- with square-integrable functions for the cell measure.

private theorem coordinate_realizations : ∃ f : σ × Bool → Lp ℝ 2 (flattenedCells d).ν,
    (∀ q, f q =ᵐ[(flattenedCells d).ν] fun x => x q) ∧
      ∀ q, (flattenedCells d).w499190 (f q) = ζ E (levelSelector n q (j q.1 + 1)) := by
  have cells : ∀ q a, (flattenedCells d).cell {x | a ≤ x q} = (coordinateFiltration d q).up.step a ∧
      (flattenedCells d).cell {x | a ≤ -x q} = (coordinateFiltration d q).w807418.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.w697426.w562258 β a, d.w697426.w131698 β a⟩
    · exact ⟨d.w697426.w361322 β a, d.w697426.w740434 β a⟩
  choose f hf hRealize _ using w560912.w638511 (flattenedCells d) cells
  exact ⟨f, hf, fun q => (hRealize q).trans (coordinateFiltration_up d q)⟩

-- Project 11 · P.M86419 · lines 68–83
-- The coordinate evaluations are jointly Gaussian. Distinct tags or
-- indices have zero covariance, and each variance is (j + 1) κ.
include d in
private theorem normal_combinations (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    CenteredGaussian (b • ζ E w ⊞₂
      filtrationSum Finset.univ fun q => a q • ζ E (levelSelector n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.w405995, ← evaluate_sum h d.w405995, ← h.add E _ _ d.w405995]
  exact d.ex.normal E _ d.w405995

include d in
private theorem coordinate_covariance (q q' : σ × Bool) :
    polarization (ζ E (levelSelector n q (j q.1 + 1))) (ζ E (levelSelector n q' (j q'.1 + 1))) =
      if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [selector_covariance h d.w405995 _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

-- Project 11 · P.M86419 · lines 85–99
-- The threshold sums three selectors. Expressing it as a sum with
-- the first filtration gives splitting over every measurable cell.
private def thresholdWeights (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  levelSelector n (β, false) (j β) + levelSelector n (β, true) 1 + levelSelector n (β, false) (j β + 1)

private theorem threshold_as_sum (β : σ) : d.v402590 β ⊞₂ (d.v663616 β 0).up = ζ E (thresholdWeights n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [w704127.v402590, transportFiltration, w322504.w127528, thresholdWeights,
    h.add E _ _ d.w405995, h.add E _ _ d.w405995,
    ← first_level_image d β (j β).le_succ, ← second_level_image d β (Nat.zero_le _),
    ← first_level_image d β le_rfl, first_filtration]

private theorem threshold_splits_flattened (β : σ) (a : ℝ) :
    (flattenedCells d).w911999 ((ζ E (thresholdWeights n j β)).step a) := fun F hF => by
  obtain ⟨f, -, hRealize⟩ := coordinate_realizations d
  rw [← threshold_as_sum d, show (d.v663616 β 0).up = _ from coordinateFiltration_up d (β, false), ← hRealize]
  exact ((flattenedCells d).w160584 (fun b G hG => d.w572741 β b _ ((flat σ).measurable hG)) _
    0).2 a F hF

-- Project 11 · P.M86419 · lines 111–119
-- Within one coordinate the covariance of two selectors at levels
-- i, k ≤ n is min(i, k) κ. Sum over the three selectors.
include d in
private theorem level_threshold_covariance (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    polarization (ζ E (levelSelector n q i)) (ζ E (thresholdWeights n j β)) =
      (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
        (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
        if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [thresholdWeights, polarization_add h d.w405995, polarization_add h d.w405995,
    selector_covariance h d.w405995 _ _ hi (d.lt β).le,
    selector_covariance h d.w405995 _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)),
    selector_covariance h d.w405995 _ _ hi (d.lt β)]

-- Project 11 · P.M86419 · lines 121–133
-- Evaluate at the full coordinate level to identify the two
-- regression coefficients after division by (j + 1) κ.
include d in
private theorem predictor_covariance (β : σ) (q : σ × Bool) :
    polarization (ζ E (levelSelector n q (j q.1 + 1))) (ζ E (thresholdWeights n j β)) =
      pairPredictor j β q * ((j q.1 + 1) * κ) := by
  rw [level_threshold_covariance d β q (d.lt _), pairPredictor, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

-- Project 11 · P.M86419 · lines 135–145
-- Pair the threshold with itself and expand its three summands.
include d in
private theorem threshold_variance (β : σ) : filtrationNorm (ζ E (thresholdWeights n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← polarization_self]
  nth_rw 2 [thresholdWeights]
  rw [polarization_add h d.w405995, polarization_add h d.w405995]
  simp only [polarization_comm (ζ E (thresholdWeights n j β))]
  rw [level_threshold_covariance d β _ (d.lt β).le,
    level_threshold_covariance d β _ ((Nat.zero_le _).trans_lt (d.lt β)),
    level_threshold_covariance d β _ (d.lt β)]
  simp
  ring

-- Project 11 · P.M86419 · lines 155–166
-- Pull splitting back across the measurable equivalence. The sum
-- of filtrations gives the inclusion at the sum of the cutoffs.
private theorem threshold_splits (β : σ) (c : ℝ) :
    d.C.w911999 ((d.v402590 β ⊞₂ (d.v663616 β 0).up).step c) := fun F hF => by
  have h := threshold_splits_flattened d β c ((flat σ).symm ⁻¹' F) ((flat σ).symm.measurable hF)
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' F) = F := by ext; simp
  change _ = _ ⊓ d.C.cell (flat σ ⁻¹' _) ⊔ _ ⊓ d.C.cell (flat σ ⁻¹' _ᶜ) at h
  rwa [Set.preimage_compl, back, ← threshold_as_sum d] at h

private theorem intersection_le_threshold (β : σ) (c c' : ℝ) :
    d.C.cell {ω | c ≤ (ω β).1} ⊓ (shiftedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c' ≤
      (d.v402590 β ⊞₂ (d.v663616 β 0).up).step (c + c') := by
  rw [d.w622778, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, d.w697426.w562258, ← d.w222759]
  exact w560912.w570824 _ _ c c'

-- Project 11 · P.M86419 · lines 168–192 · adapted
-- Realize the threshold and the paired coordinates on one probability
-- space. The residual variance is at most 2κ, giving the denominator
-- 4κ in the Gaussian tail bound. Pull the event back to the pairs.
private theorem threshold_tail (β : σ) (A : Set (PairSample σ)) (c s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) :
    lengthOf (d.C.cell A ⊓ (d.v402590 β ⊞₂ (d.v663616 β 0).up).step c) ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, hRealize⟩ := coordinate_realizations d
  obtain ⟨μ, _, fst, hJoint, law⟩ :=
    exists_joint_law (flattenedCells d) hf hRealize (threshold_splits_flattened d β) (normal_combinations d _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  let x (q : σ × Bool) := ζ E (levelSelector n q (j q.1 + 1))
  let z := ζ E (thresholdWeights n j β)
  have tail := pair_threshold_tail μ (j := j) (c := c) β pos
    (cov := fun q r => polarization (x q) (x r)) (cross := fun q => polarization (x q) z)
    (total := filtrationNorm z ^ 2) (coordinate_covariance d) (predictor_covariance d β)
    (threshold_variance d β) law hA' hs (fun _ hx => h _ hx)
  rw [hJoint _ _ hA', fst, show (flattenedCells d).ν = d.C.ν.map (flat σ) from rfl,
    map_measureReal_apply (flat σ).measurable hA',
    show (flattenedCells d).cell _ = d.C.cell (flat σ ⁻¹' _) from rfl,
    back] at tail
  rw [threshold_as_sum d]
  exact tail

end Thresholds

-- Project 11 · P.M86419 · lines 196–201
-- Keep the original geometric point and add the threshold subspaces.
theorem extendWithThresholds : ThresholdExtensionInput := fun _ _ _ _ _ _ _ _ _ _ _ _ d =>
  ⟨{ d.w281695 with
    Ξ := fun β c => (d.v402590 β ⊞₂ (d.v663616 β 0).up).step c
    w990904 := threshold_splits d
    inf_le := intersection_le_threshold d
    tail := fun β A c s hA hs h => threshold_tail d β A c s hA hs h }, rfl⟩

end RationalAbcReading.Original
