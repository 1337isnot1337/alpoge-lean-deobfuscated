import P.M57609
import P.M17319
import P.M79861
import P.M07586
import P.M60539
import P.M53795
import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# Assembling an approximate lift from a finite grid

The first grid uses a difference of floors within one unit of the rescaled coordinate.
The second grid moves its integer labels by at most s after rescaling
by the coordinate level. Taking D large enough puts both the rounding
error and this displacement within one unit each. Compose the trace to
the first grid with the lift to the second.

Reading edition of project 11, P.M73290.
-/

open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open Filter MeasureTheory
open w357961 w357961.w322504 w357961.v747052
open w357961 renaming w322504 → ValuedSpace, w694147 → ValuedLattice
open w357961.w322504 renaming w553964 → lengthOf, w629957 → length_bottom,
  w230914 → val_eq_length, w991543 → traceSubspace, w965844 → trace_inf, w706484 → trace_top,
  w441530 → trace_bottom, w367611 → length_strictMono
open w357961.w560388.w779380 renaming w646443 → ResidueField, v080436 → PairSample,
  v957874 → weightedSum, w340883 → pairSum, w344779 → indicator, w478944 → BoxParameters,
  w207321 → GeometricPoint, w261979 → measurable_weightedSum, w592318 → Approximation,
  w726233 → scaledCoordinate, v501792 → CellGrid, w165243 → evaluateAction,
  w180387 → extractCellGrid
open w357961.w560388.w846893 renaming w664217 → integerPoint
open w439130.w873140 renaming w569137 → FiniteGridLift, w467843 → ApproximateLiftInput
open w357961.w904066 renaming w924329 → image_top_eq_bot, w316784 → image_mono
open w357961.w560388.w779380.w478944 renaming w178482 → outerRegion, w682062 → truncatedStrip,
  w880542 → measurable_y, w352401 → measurable_outerRegion, w041753 → measurable_truncatedStrip
open w357961.w560388.w779380.w207321 renaming v436134 → discardedCell, w536150 → zero_shift,
  v616128 → cellIndex, w427199 → traceSpace, v159054 → traceOf, w598573 → discarded_le_outer
open w357961.w560388.w779380.w420888 renaming v121055 → gridRange, w020777 → gridRange_mono,
  w861796 → project_singleton
open w357961.w420018 renaming w872841 → cell_mono, w391559 → cell_inter, w816944 → cell_union,
  w476128 → cell_empty, w950659 → cell_value, w600719 → cell_univ
open w357961.v747052.Sub renaming v945542 → imageOf, w972527 → pow_unit
open w357961.w560388.w779380.w769042 renaming w354963 → trace_restrict, w448424 → trace_le_iff,
  w785871 → length_trace

-- Project 11 · P.M73290 · lines 14–29
-- A containment on the truncated strip gives an inclusion of traces.
-- The difference outside the strip is already in the discarded cell.
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : ValuedSpace.{0} (ResidueField p)} {κ : ℝ}

private theorem cell_le_of_subset (X : GeometricPoint p Ω j κ) {E F : Set (PairSample B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  cell_mono X.C hE hF h.eventuallyLE

private theorem trace_le_on_strip (X : GeometricPoint p Ω j κ) (P : BoxParameters)
    {E F : Set (PairSample B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ∩ truncatedStrip P ⊆ F) : traceOf X P (X.C.cell E) ≤ traceOf X P (X.C.cell F) := by
  have hM : MeasurableSet ((outerRegion P) : Set (PairSample B)) := measurable_outerRegion P
  have hK := hM.diff (measurable_truncatedStrip P)
  rw [trace_le_iff, GeometricPoint.M, discardedCell, ← cell_inter X.C _ _ hE hM,
    ← cell_inter X.C _ _ hF hM, ← cell_union X.C _ _ (hF.inter hM) hK]
  refine cell_le_of_subset X (hE.inter hM) ((hF.inter hM).union hK) fun ω hω => ?_
  by_cases hR : ω ∈ (truncatedStrip P)
  exacts [Or.inl ⟨h ⟨hω.1, hR⟩, hω.2⟩, Or.inr ⟨hω.2, hR⟩]

-- Project 11 · P.M73290 · lines 31–49
-- The inverse image of a set of labels is measurable. On the truncated
-- strip each sample actually has a natural label.
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_labels [Finite B] (P : BoxParameters) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet {ω : PairSample B | ∃ h ∈ H, ∀ β, cellIndex (p := p) P D ω β = h β} := by
  have m : Measurable (cellIndex (p := p) P D : PairSample B → B → ℤ) :=
    Measurable.of_eval fun β => (((measurable_pi_apply β).fst).mul_const _).floor.const_sub _
  exact m (MeasurableSet.of_discrete (s := {k | ∃ h ∈ H, ∀ β, k β = (h β : ℤ)}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem exists_label_on_strip (P : BoxParameters) (D : ℕ) {ω : PairSample B} (hω : ω ∈ (truncatedStrip P)) :
    ∃ h : B → ℕ, ∀ β, cellIndex (p := p) P D ω β = h β := by
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ D := by positivity
  refine ⟨fun β => (cellIndex (p := p) P D ω β).toNat, fun β => ?_⟩
  have hPair := hω.1 β
  have hx := hω.2 β
  simp only [pairSum] at hPair
  have : ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hPair.2, hx.1]) hq)
  simp only [cellIndex]
  omega

-- Project 11 · P.M73290 · lines 51–60
-- The two fractional parts lie in [0, 1), so their difference has
-- absolute value strictly less than one.
omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem label_rounding_error (P : BoxParameters) (D : ℕ) {ω : PairSample B} {β : B} {h : ℕ}
    (e : cellIndex (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have e' : ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ : ℝ) - ⌊(ω β).1 * (p : ℝ) ^ D⌋) = h := by
    simpa only [cellIndex, Int.cast_sub, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) e
  rw [← e', BoxParameters.y, sub_mul, abs_lt]
  constructor <;> linarith [Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D), Int.floor_le ((ω β).1 * (p : ℝ) ^ D),
    Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)]

-- Project 11 · P.M73290 · lines 61–73
-- Divide the one-sided integer comparison by the coordinate factor pʲ.
omit [Fintype B] [DecidableEq B] in
private theorem label_le_scaledCoordinate (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) :
    (h : ℝ) ≤ scaledCoordinate p j D d β * (p : ℝ) ^ D + c := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e : (scaledCoordinate p j D d β * (p : ℝ) ^ D + c) * (p : ℝ) ^ j β =
      d β + c * (p : ℝ) ^ j β := by
    rw [scaledCoordinate, pow_add]
    field_simp
  refine le_of_mul_le_mul_right ?_ (pow_pos hp (j β))
  rw [e]
  exact_mod_cast l

-- Project 11 · P.M73290 · lines 74–99
-- If s ≤ pᴰ, the grid displacement and the two floors together
-- put the rescaled coordinate within 2 of y.
omit [Fintype B] [DecidableEq B] in
private theorem scaledCoordinate_error (P : BoxParameters) {D s : ℕ} (hs : s ≤ p ^ D) {ω : PairSample B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : cellIndex (p := p) P D ω β = h)
    (l : h * p ^ j β ≤ d β + s ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - scaledCoordinate p j D d β| ≤ 2 := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ hp
  have hj : (0 : ℝ) < (p : ℝ) ^ j β := by positivity
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have low : (h : ℝ) ≤ scaledCoordinate p j D d β * (p : ℝ) ^ D + s :=
    label_le_scaledCoordinate D (l.1.trans (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
  have high : scaledCoordinate p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := by
    have e : scaledCoordinate p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
      rw [scaledCoordinate, pow_add]
      field_simp
    refine le_of_mul_le_mul_right ?_ hj
    rw [e]
    have : d β ≤ (h + p ^ D) * p ^ j β :=
      l.2.trans (add_mul h _ _ ▸ Nat.add_le_add_left
        (hs.trans (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _))) _)
    exact_mod_cast this
  have := abs_lt.1 (label_rounding_error P D e)
  rw [abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ (zero_lt_one.trans_le hq) <;>
    nlinarith [this.1, this.2]

-- Project 11 · P.M73290 · lines 101–111
-- Meet preservation gives monotonicity. The length upper bound
-- forces the lift of the bottom subspace to have zero length.
namespace FiniteLift
variable {M : ValuedSpace.{0} (ResidueField p)} {c s : ℕ} {w : CellGrid M j c} {η : ℝ} (g : FiniteGridLift w s η)

omit [Fintype B] in
private theorem lift_mono : Monotone g.lift := fun S S' h => by
  rw [← inf_eq_left, ← g.lift_inf, inf_eq_left.2 h]

omit [Fintype B] in
private theorem lift_bottom : g.lift ⊥ = ⊥ :=
  ValuedLattice.w974805 (L := g.N.Sub Unit) (((g.length ⊥).2).trans_eq (by rw [length_bottom, mul_zero]))
end FiniteLift

-- Project 11 · P.M73290 · lines 113–122
-- The length of any trace is at most the total probability mass, one.
private theorem length_trace_le_one (X : GeometricPoint p Ω j κ) (P : BoxParameters) (S : Ω.Sub Unit) :
    lengthOf (traceOf X P S) ≤ 1 := by
  have top : lengthOf (⊤ : Ω.Sub Unit) = 1 := by
    rw [← cell_univ X.C, ← val_eq_length, cell_value X.C _ .univ, X.law, probReal_univ]
  have h₁ : lengthOf (S ⊓ X.M P) ≤ lengthOf (⊤ : Ω.Sub Unit) := length_strictMono.monotone le_top
  have h₂ : 0 ≤ lengthOf (S ⊓ discardedCell X P) := ENNReal.toReal_nonneg
  rw [length_trace]
  linarith

private theorem weightedSum_indicator_first (T : Finset B) (ω : PairSample B) :
    weightedSum (indicator T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [weightedSum, indicator, apply_ite ((↑) : ℝ≥0 → ℝ), ite_mul]

-- Project 11 · P.M73290 · lines 124–145
-- For the following comparisons, hw identifies the first grid with
-- the traces of the sets with prescribed labels.
section Module
variable {X : GeometricPoint p Ω j κ} {P : BoxParameters} {D c s : ℕ} {η : ℝ} {w : CellGrid (traceSpace X P) j (c + 1)}
  (g : FiniteGridLift w s η)
  (hw : ∀ H : Set (B → ℕ),
    gridRange w.G H = traceOf X P (X.C.cell {ω | ∃ h ∈ H, ∀ β, cellIndex (p := p) P D ω β = h β}))

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem measurableSet_near [Finite B] (d : B → ℕ) :
    MeasurableSet ((truncatedStrip P) ∩ {ω : PairSample B | ∀ β, |P.y ω β - scaledCoordinate p j D d β| ≤ 2}) := by
  have := Fintype.ofFinite B
  refine (measurable_truncatedStrip P).inter ?_
  rw [Set.ofPred_forall]
  exact .iInter fun β =>
    measurableSet_le (((measurable_pi_apply β).comp (measurable_y P)).sub_const _).abs
      measurable_const

include hw

private theorem gridRange_le_trace {H : Set (B → ℕ)} {F : Set (PairSample B)} (hF : MeasurableSet F)
    (h : {ω | ∃ h ∈ H, ∀ β, cellIndex (p := p) P D ω β = h β} ∩ (truncatedStrip P) ⊆ F) :
    gridRange w.G H ≤ traceOf X P (X.C.cell F) :=
  (hw H).trans_le (trace_le_on_strip X P (measurableSet_labels P D H) hF h)

-- Project 11 · P.M73290 · lines 147–166
-- A grid block lies over its radius-two neighborhood. Conversely the
-- lift of a cell is supported on blocks near some sample in the cell.
private theorem block_le_lift_near (hs : s ≤ p ^ D) (d : B → ℕ) :
    gridRange g.a.G {d} ≤
      g.lift (traceOf X P (X.C.cell
        ((truncatedStrip P) ∩ {ω | ∀ β, |P.y ω β - scaledCoordinate p j D d β| ≤ 2}))) := by
  refine (g.le_lift d).trans (FiniteLift.lift_mono g (gridRange_le_trace hw (measurableSet_near d) ?_))
  rintro ω ⟨⟨h, hh, e⟩, hω⟩
  exact ⟨hω, fun β => scaledCoordinate_error P hs (e β) (hh β)⟩

private theorem lift_le_near_blocks (hs : s ≤ p ^ D) (E : Set (PairSample B)) (hE : MeasurableSet E) :
    g.lift (traceOf X P (X.C.cell E)) ≤
      gridRange g.a.G {d | ∃ ω ∈ E ∩ (truncatedStrip P), ∀ β, |P.y ω β - scaledCoordinate p j D d β| ≤ 2} := by
  have cover : traceOf X P (X.C.cell E) ≤
      gridRange w.G {h | ∃ ω ∈ E ∩ (truncatedStrip P), ∀ β, cellIndex (p := p) P D ω β = h β} := by
    rw [hw]
    refine trace_le_on_strip X P hE (measurableSet_labels P D _) fun ω hω => ?_
    obtain ⟨h, e⟩ := exists_label_on_strip (p := p) P D hω.2
    exact ⟨h, ⟨ω, hω, e⟩, e⟩
  refine (FiniteLift.lift_mono g cover).trans ((g.lift_le _).trans (gridRange_mono g.a.G ?_))
  rintro d ⟨h, ⟨ω, hω, e⟩, hd⟩ -
  exact ⟨ω, hω, fun β => scaledCoordinate_error P hs (e β) (hd β)⟩

-- Project 11 · P.M73290 · lines 168–180
-- A block too far out would be supported on an empty cell and hence zero.
private theorem nonzero_block_bound (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    scaledCoordinate p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra! hβ
  have empty : (truncatedStrip P) ∩ {ω : PairSample B | ∀ β, |P.y ω β - scaledCoordinate p j D d β| ≤ 2} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, hNear⟩ => ?_
    have h₁ := (abs_le.1 (hNear β)).1
    have h₂ := (hω.1 β).1
    simp only [BoxParameters.y, pairSum] at h₁ h₂
    linarith [(hω.2 β).2]
  have := block_le_lift_near g hw hs d
  rw [empty, cell_empty X.C, traceOf, trace_bottom, FiniteLift.lift_bottom, le_bot_iff, gridRange,
    project_singleton, image_top_eq_bot] at this
  exact hd this

-- Project 11 · P.M73290 · lines 182–230
-- The stronger bound s + 1 ≤ pᴰ gives a one-sided error of 1.
-- For a nonempty T, this leaves enough margin to pay c/pᴰ once.
private theorem move_threshold (u : Approximation X D c) (hs : s + 1 ≤ p ^ D) (hc : c ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → imageOf (w.U ξ).1 (traceOf X P S) = traceOf X P (imageOf (u.U ξ).1 S))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - scaledCoordinate p j D d β)) :
    imageOf (evaluateAction g.a.T (integerPoint p (ResidueField p) z)) (gridRange g.a.G {d}) ≤
      g.lift (traceOf X P (X.Y z (indicator T) 0 a)) := by
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hs' : (s : ℝ) + 1 ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have hc' : (c : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have : X.Y z (indicator ∅) 0 a = ⊤ := by
      rw [X.fix z _ _ a fun β => by simp [indicator], zero_shift X, ← cell_univ X.C]
      exact congrArg _ (Set.eq_univ_of_forall fun ω => by simpa [weightedSum_indicator_first] using ha)
    rw [this, traceOf, trace_top, g.lift_top]
    exact le_top
  have hM : MeasurableSet ((outerRegion P) : Set (PairSample B)) := measurable_outerRegion P
  have hL : MeasurableSet {ω : PairSample B | a + c / (p : ℝ) ^ D ≤ weightedSum (indicator T) 0 ω} :=
    measurableSet_le measurable_const (measurable_weightedSum _ _)
  have cover : gridRange w.G {h | ∀ β, h β * p ^ j β ≤ d β + s} ≤
      traceOf X P (X.M P ⊓ X.Y 0 (indicator T) 0 (a + c / (p : ℝ) ^ D)) := by
    have cut : X.M P ⊓ X.Y 0 (indicator T) 0 (a + c / (p : ℝ) ^ D) =
        X.C.cell ((outerRegion P) ∩ {ω | a + c / (p : ℝ) ^ D ≤ weightedSum (indicator T) 0 ω}) := by
      rw [zero_shift X]
      exact (cell_inter X.C _ _ hM hL).symm
    rw [cut]
    refine gridRange_le_trace hw (hM.inter hL) ?_
    rintro ω ⟨⟨h, hh, e⟩, hω⟩
    refine ⟨fun β => ⟨(hω.1 β).1, (hω.2 β).1⟩, ?_⟩
    have hz : ∀ β, P.A + P.Δ - 3 - scaledCoordinate p j D d β + 1 ≤ (ω β).1 := fun β => by
      have h₁ := (abs_lt.1 (label_rounding_error P D (e β))).2
      have h₂ : (h β : ℝ) ≤ scaledCoordinate p j D d β * (p : ℝ) ^ D + s :=
        label_le_scaledCoordinate D ((hh β).trans (Nat.add_le_add_left
          (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos _)) _))
      have h₃ : P.y ω β ≤ scaledCoordinate p j D d β + 1 :=
        le_of_mul_le_mul_right (by nlinarith) hq
      simp only [BoxParameters.y] at h₃
      linarith
    have sum := Finset.sum_le_sum fun β (_ : β ∈ T) => hz β
    have card : (1 : ℝ) ≤ T.card := Nat.one_le_cast.2 hT.card_pos
    have small : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one hq).2 hc'
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at sum
    rw [Set.mem_ofPred_eq, weightedSum_indicator_first]
    linarith
  refine (g.move _ d).trans (FiniteLift.lift_mono g ((image_mono _ cover).trans ?_))
  rw [hU _ _ inf_le_left]
  refine (traceSubspace _ Unit).mono
    ((image_mono _ inf_le_right).trans ((u.pt z T _).trans_eq ?_))
  rw [add_sub_cancel_right]
end Module

-- Project 11 · P.M73290 · lines 232–262
-- Choose s before the space and the approximation. For all large D,
-- extract the cell grid and compose its trace with the finite grid lift.
theorem assembleApproximateLifts : ApproximateLiftInput := by
  intro uniformScale trace p _ B _ _ j Ω κ X P c η hη
  obtain ⟨s, hs⟩ := uniformScale p B j (c + 1) η hη
  filter_upwards [eventually_ge_atTop (s + c + 1)] with D hD u
  have pow : D ≤ p ^ D := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hs1 : s + 1 ≤ p ^ D := by omega
  have hs0 : s ≤ p ^ D := by omega
  have hc : c ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := extractCellGrid u P
  obtain ⟨g⟩ := hs _ w
  have hGraded := trace p B j Ω κ X P D w.G hw
  exact ⟨{
    N := g.N
    a := g.a
    L := {
      lift S := g.lift (traceOf X P S)
      mono := (FiniteLift.lift_mono g).comp (traceSubspace (discarded_le_outer X P) Unit).mono
      lift_inf S S' h := by
        rw [← g.lift_inf, traceOf, trace_inf _ ((pow_unit _).trans_le h)]
      -- Restricting to the two endpoints does not change the trace.
      w895121 S := congrArg g.lift (trace_restrict _ S)
      length S := by
        rw [← length_trace (discarded_le_outer X P)]
        have h₁ := g.length (traceOf X P S)
        have h₂ := length_trace_le_one X P S
        have h₃ : 0 ≤ lengthOf (traceOf X P S) := ENNReal.toReal_nonneg
        constructor <;> nlinarith
      -- The trace is graded on the first grid, and g preserves grading.
      w582376 S hS := g.w582376 _ (hGraded S hS)
      top := nonzero_block_bound g hw hs0
      le_lift := block_le_lift_near g hw hs0
      lift_le := lift_le_near_blocks g hw hs0 }
    move := move_threshold g hw u hs1 hc hU }⟩

end RationalAbcReading.Original
