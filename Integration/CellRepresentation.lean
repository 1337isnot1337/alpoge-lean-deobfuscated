import P.M57609
import P.M91836
import P.M42264
import P.M83421

/-!
# From the approximate lift to a representation on cells

Group the fine labels d by their coordinatewise quotients by pᴰ.
A translation by pᴰ · s then shifts the new label by s. The prime
bound excludes large shifts and lets us apply the Witt polynomial
lifting theorem. Each generator has a leading shift and a remainder
supported at strictly higher levels of the same coordinate.

Reading edition of project 11, P.M72799.
-/

open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open w357961.w560388.w779380 renaming w088082 → gridDepth
open w357961.w560388.w846893 renaming w088082 → coordinateDepth
open MeasureTheory
open w357961 w357961.w322504 w357961.v747052
open w357961 renaming w322504 → ValuedSpace
open w357961.w560388.w779380 renaming w646443 → ResidueField, v080436 → PairSample,
  w344779 → indicator, w478944 → BoxParameters, w207321 → GeometricPoint, w957165 → level,
  w420888 → Grading, w726233 → scaledCoordinate, w979351 → GradedAction, w165243 → evaluateAction
open w357961.w560388.w846893 renaming v973332 → WittCoordIdx, v174850 → WittMultiIndex,
  w935783 → dualWeight, w502878 → indicatorWeight, v129527 → WittPolynomial,
  w664217 → integerPoint, v818239 → levelWeight, w189907 → shiftSpan, w406730 → homogeneousShift,
  w731930 → multiWeight, Lift → WittLift, v118388 → exists_witt_lift
open w439130.w873140 renaming w614340 → gridCoordinateWeight, v272186 → LiftData,
  v737608 → ApproximateLift, w714895 → CellRepresentationInput
open w357961.w560388.w779380.w478944 renaming w880542 → measurable_y,
  w041753 → measurable_truncatedStrip
open w357961.w560388.w779380.w420888 renaming v121055 → gridRange, w020777 → gridRange_mono,
  v796781 → gridRange_le, v897839 → Graded, v780494 → project, w051792 → project_inter,
  w513361 → project_union, w482045 → project_univ, w712659 → image_le_of_blocks
open w357961.w420018 renaming w872841 → cell_mono
open w357961.v747052.Sub renaming w702029 → image_preimage, v945542 → imageOf,
  w588601 → image_add_le, w661116 → image_zero, w135733 → image_mul
open w357961.w560388.w779380.w611122 renaming w612514 → project_empty,
  w235241 → project_mul_of_mapsTo, w000487 → project_mul_of_disjoint,
  w947037 → zero_of_zero_blocks, w766450 → image_le_of_mapsTo, v687374 → mapsToSubmodule,
  w864581 → commute_of_shift_span, w580878 → dualWeight_eq_of_indicators
open w357961.w560388.w779380.w979351 renaming w378219 → coefficient_shift
open w357961.w560388.w846893.Lift renaming w870149 → leading_shift

-- Project 11 · P.M72799 · lines 16–25
-- Integer division absorbs an exact multiple of pᴰ, even if the
-- original label is not divisible by pᴰ.
section Coarsening
variable {K : Type} [Field K] {N : ValuedSpace.{0} K} {B : Type}

private def coarseLabel (p D : ℕ) (d : B → ℕ) : B → ℕ := fun β => d β / p ^ D

private theorem coarseLabel_add {p : ℕ} (hp : 0 < p) (D : ℕ) (d s : B → ℕ) :
    coarseLabel p D (d + p ^ D • s) = coarseLabel p D d + s :=
  funext fun β => by
    simp only [coarseLabel, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Nat.add_mul_div_left _ _ (pow_pos hp D)

-- Project 11 · P.M72799 · lines 27–47
-- Summing the new projections over H is the same as projecting
-- onto the full inverse image of H in the fine grading.
open Classical in
private theorem sum_coarse_projections (p : ℕ) (G : Grading N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    ((Finsupp.mapDomain (coarseLabel p D) G.π).sum fun t f => if t ∈ H then f else 0) =
      project G (coarseLabel p D ⁻¹' H) := by
  rw [Finsupp.sum_mapDomain_index (h := fun t f => if t ∈ H then f else 0) (fun _ => by simp)
    fun _ _ _ => by split_ifs <;> simp]
  rfl

open Classical in
private theorem sum_at_singleton {α M : Type} [AddCommMonoid M] (v : α →₀ M) (a : α) :
    (v.sum fun i f => if i ∈ ({a} : Set α) then f else 0) = v a := by
  rw [Finsupp.sum, Finset.sum_eq_single a]
  · simp
  · exact fun j _ hj => by simp [hj]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem mapDomain_eq_project (p : ℕ) (G : Grading N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    Finsupp.mapDomain (coarseLabel p D) G.π t = project G (coarseLabel p D ⁻¹' {t}) := by
  rw [← sum_coarse_projections]
  classical
  convert (sum_at_singleton _ t).symm

-- Project 11 · P.M72799 · lines 49–68
-- Group the old projections by their coarse label. The fibers are
-- disjoint, and summing over all labels still gives the identity.
private def coarseGrading (p : ℕ) (G : Grading N (B → ℕ)) (D : ℕ) : Grading N (B → ℕ) where
  π := Finsupp.mapDomain (coarseLabel p D) G.π
  idem t := by rw [mapDomain_eq_project, project_inter G, Set.inter_self]
  w775305 t t' h := by
    rw [mapDomain_eq_project, mapDomain_eq_project, project_inter G, ← Set.preimage_inter,
      (Set.singleton_inter_eq_empty (a := t) (s := {t'})).2 (by simpa using h), Set.preimage_empty,
      project_empty]
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact G.total

private theorem coarse_projection (p : ℕ) (G : Grading N (B → ℕ)) (D : ℕ) (t : B → ℕ) :
    (coarseGrading p G D).π t = project G (coarseLabel p D ⁻¹' {t}) :=
  mapDomain_eq_project p G D t

private theorem coarse_range (p : ℕ) (G : Grading N (B → ℕ)) (D : ℕ) (H : Set (B → ℕ)) :
    gridRange (coarseGrading p G D) H = gridRange G (coarseLabel p D ⁻¹' H) := by
  change imageOf (project (coarseGrading p G D) H) ⊤ = imageOf (project G _) ⊤
  rw [← sum_coarse_projections]
  rfl

-- Project 11 · P.M72799 · lines 70–85
-- A graded subspace is stable under the sum over each fiber.
private theorem stable_under_projection {ι : Type} {G : Grading N ι} {S : N.Sub Unit} (h : Graded G S)
    (s : Set ι) : imageOf (project G s) S ≤ S := by
  classical
  unfold project Finsupp.sum
  refine Finset.sum_induction _ (fun f => imageOf f S ≤ S)
    (fun f g hf hg => (image_add_le f g S).trans (sup_le hf hg))
    ((image_zero S).trans_le bot_le)
    fun i _ => ?_
  dsimp only
  split_ifs
  · exact h i
  · exact (image_zero S).trans_le bot_le

private theorem graded_coarse {p D : ℕ} {G : Grading N (B → ℕ)} {S : N.Sub Unit} (h : Graded G S) :
    Graded (coarseGrading p G D) S :=
  fun t => by rw [coarse_projection]; exact stable_under_projection h _

-- Project 11 · P.M72799 · lines 87–103
-- Split the identity over the fiber of t and its complement.
-- Only the fiber can contribute to the projection at t + s.
private theorem coarse_shift {p : ℕ} (hp : 0 < p) {G : Grading N (B → ℕ)} {D : ℕ} {f : N.tov747052.w775052}
    {s : B → ℕ} (h : ∀ d, f * G.π d = G.π (d + p ^ D • s) * f) (t : B → ℕ) :
    f * (coarseGrading p G D).π t = (coarseGrading p G D).π (t + s) * f := by
  rw [coarse_projection, coarse_projection]
  set A := coarseLabel p D ⁻¹' {t}
  have mem : ∀ d, d + p ^ D • s ∈ coarseLabel p D ⁻¹' {t + s} ↔ d ∈ A := fun d => by
    simp only [A, Set.mem_preimage, Set.mem_singleton_iff, coarseLabel_add hp]
    exact add_left_inj s
  have split : project G A + project G Aᶜ = 1 := by
    rw [← project_union G disjoint_compl_right, Set.union_compl_self, project_univ G]
  calc f * project G A = project G (coarseLabel p D ⁻¹' {t + s}) * f * project G A :=
        (project_mul_of_mapsTo G h fun d hd => (mem d).2 hd).symm
    _ = project G (coarseLabel p D ⁻¹' {t + s}) * f * (project G A + project G Aᶜ) := by
        rw [mul_add, project_mul_of_disjoint (s := Aᶜ) G h
          fun d (hd : d ∈ Aᶜ) hd' => hd ((mem d).1 hd'), add_zero]
    _ = _ := by rw [split, mul_one]
end Coarsening

-- Project 11 · P.M72799 · lines 105–132
-- The remainder after division costs at most one in the rescaled
-- coordinate, including at level zero.
section Action
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Finite ι] [DecidableEq ι] {dep : ι → ℕ}

omit [Finite ι] [DecidableEq ι] in
private theorem coarse_coordinate_bounds (D : ℕ) (d : WittCoordIdx dep → ℕ) (β : WittCoordIdx dep) :
    gridCoordinateWeight p (coarseLabel p D d) β ≤ scaledCoordinate p (level dep) D d β ∧
      scaledCoordinate p (level dep) D d β ≤ gridCoordinateWeight p (coarseLabel p D d) β + 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 hp) D
  have hk : (1 : ℝ) ≤ (p : ℝ) ^ β.1.2 := one_le_pow₀ (by exact_mod_cast hp)
  have levelPos : (0 : ℝ) < (p : ℝ) ^ β.1.2 := by linarith
  have e : scaledCoordinate p (level dep) D d β = d β / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2 := by
    rw [scaledCoordinate, div_div, ← pow_add]
  have lo : ((d β / p ^ D : ℕ) : ℝ) ≤ d β / (p : ℝ) ^ D := by
    rw [le_div_iff₀ hq]; exact_mod_cast Nat.div_mul_le_self (d β) (p ^ D)
  have up : d β ≤ (d β / p ^ D + 1) * p ^ D := by
    rw [add_mul, one_mul]; exact (Nat.lt_div_mul_add (pow_pos hp D)).le
  have hi : (d β : ℝ) / (p : ℝ) ^ D ≤ (d β / p ^ D : ℕ) + 1 := by
    rw [div_le_iff₀ hq]; exact_mod_cast up
  have one : 1 / (p : ℝ) ^ β.1.2 ≤ 1 := (div_le_one levelPos).2 hk
  simp only [gridCoordinateWeight, coarseLabel]
  rw [e]
  refine ⟨div_le_div_of_nonneg_right lo levelPos.le, ?_⟩
  calc (d β : ℝ) / (p : ℝ) ^ D / (p : ℝ) ^ β.1.2
        ≤ (((d β / p ^ D : ℕ) : ℝ) + 1) / (p : ℝ) ^ β.1.2 :=
        div_le_div_of_nonneg_right hi levelPos.le
    _ = ((d β / p ^ D : ℕ) : ℝ) / (p : ℝ) ^ β.1.2 + 1 / (p : ℝ) ^ β.1.2 := add_div _ _ _
    _ ≤ _ := by linarith

-- Project 11 · P.M72799 · lines 134–153
-- The rounding error adds one to a radius. A shift bounded by
-- twice the coordinate scale adds at most two.
omit [Finite ι] [DecidableEq ι] in
private theorem coarse_radius {D : ℕ} {d : WittCoordIdx dep → ℕ} {β : WittCoordIdx dep} {y r : ℝ}
    (h : |y - scaledCoordinate p (level dep) D d β| ≤ r) :
    |y - gridCoordinateWeight p (coarseLabel p D d) β| ≤ r + 1 := by
  obtain ⟨h₁, h₂⟩ := coarse_coordinate_bounds (p := p) D d β
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

omit [Finite ι] [DecidableEq ι] in
private theorem scaledCoordinate_add_le {D : ℕ} {d w : WittCoordIdx dep → ℕ} {β : WittCoordIdx dep}
    (hw : w β ≤ 2 * p ^ (D + β.1.2)) :
    scaledCoordinate p (level dep) D (d + w) β ≤
      scaledCoordinate p (level dep) D d β + 2 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ (D + β.1.2) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have h : (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤ 2 := by
    rw [div_le_iff₀ hq]; exact_mod_cast hw
  have e : scaledCoordinate p (level dep) D (d + w) β =
      scaledCoordinate p (level dep) D d β + (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    simp only [scaledCoordinate, Pi.add_apply, Nat.cast_add, add_div]
  linarith

-- Project 11 · P.M72799 · lines 155–160
-- A neighborhood of a grid label is an intersection of measurable strips.
omit [DecidableEq ι] in
private theorem measurableSet_cellNeighborhood (P : BoxParameters) (a : WittCoordIdx dep → ℝ) (r : ℝ) :
    MeasurableSet {ω : PairSample (WittCoordIdx dep) | ∀ β, |P.y ω β - a β| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β => measurableSet_le
    ((((measurable_pi_apply β).comp (measurable_y P)).sub_const _).abs) measurable_const

-- Project 11 · P.M72799 · lines 162–181
-- Use induction on the span to pass the coefficient shift rule
-- to every operator homogeneous of the given degree.
variable {N : ValuedSpace.{0} (ResidueField p)}

omit [Finite ι] in
private theorem shiftSpan_mono {E : Type} [Ring E] [Algebra (ResidueField p) E] {C : WittCoordIdx dep → ℕ}
    {t : WittMultiIndex C →₀ E} {Q Q' : (WittCoordIdx dep → ℕ) → Prop} (h : ∀ w, Q w → Q' w) :
    shiftSpan p (ResidueField p) t Q ≤ shiftSpan p (ResidueField p) t Q' :=
  Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩

omit [Finite ι] in
private theorem homogeneous_shift (a : GradedAction N (level dep))
    {D : ℕ} {s : WittMultiIndex dep} {f : N.tov747052.w775052}
    (h : f ∈ homogeneousShift p (ResidueField p) D a.T s) (d : WittCoordIdx dep → ℕ) :
    f * a.G.π d = a.G.π (d + p ^ D • ⇑s) * f := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show multiWeight p I = p ^ D • (s : WittCoordIdx dep → ℕ) from funext hI]
    exact coefficient_shift a I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]

-- Project 11 · P.M72799 · lines 183–198
-- A span of allowed shifts maps each block into the union of its
-- possible targets. If every target is zero, the operator vanishes.
omit [Finite ι] in
private theorem image_le_shifted_range (a : GradedAction N (level dep)) {Q : (WittCoordIdx dep → ℕ) → Prop}
    {f : N.tov747052.w775052} (h : f ∈ shiftSpan p (ResidueField p) a.T Q) (H : Set (WittCoordIdx dep → ℕ)) :
    imageOf f (gridRange a.G H) ≤ gridRange a.G {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := mapsToSubmodule _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact image_le_of_mapsTo _ (coefficient_shift a I) fun d hd => ⟨d, hd, _, hI, rfl⟩

omit [Finite ι] in
private theorem zero_of_missing_targets (a : GradedAction N (level dep)) {Q : (WittCoordIdx dep → ℕ) → Prop}
    (hQ : ∀ d w, Q w → a.G.π (d + w) = 0) {f : N.tov747052.w775052}
    (h : f ∈ shiftSpan p (ResidueField p) a.T Q) :
    f = 0 := by
  refine (Submodule.mem_bot (ResidueField p)).1 ((Submodule.span_le (p := ⊥)).2 ?_ h)
  rintro _ ⟨I, hI, rfl⟩
  exact (Submodule.mem_bot (ResidueField p)).2
    (zero_of_zero_blocks a.G fun d => by rw [coefficient_shift a, hQ d _ hI, zero_mul])

-- Project 11 · P.M72799 · lines 200–217
-- A coefficient that is too large in one coordinate would shift
-- every block beyond the maximum fine label.
variable {Ω : ValuedSpace.{0} (ResidueField p)} {κ : ℝ}
  {X : GeometricPoint p Ω (level dep) κ} {P : BoxParameters} {D : ℕ} {η : ℝ}

private theorem zero_of_large_coordinate (g : ApproximateLift X P D η) (hp : P.R + P.Δ + 2 < p)
    (I : WittMultiIndex (gridDepth (level dep))) (β : WittCoordIdx dep)
    (hI : p ^ (D + β.1.2 + 1) ≤ multiWeight p I β) :
    g.a.T I = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine zero_of_zero_blocks g.a.G fun d => ?_
  have zero : g.a.G.π (d + multiWeight p I) = 0 := by
    by_contra hne
    have top := g.L.top _ hne β
    have low : (p : ℝ) ^ (D + β.1.2 + 1) ≤ ((d + multiWeight p I) β : ℕ) := by
      exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [scaledCoordinate, div_le_iff₀ (pow_pos hp0 _)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (pow_pos hp0 _)
    linarith
  rw [coefficient_shift g.a, zero, zero_mul]

-- Project 11 · P.M72799 · lines 219–234
-- The sum of all rescaled coordinates is less than p on every
-- nonzero block. This kills the error in the point identity.
private theorem zero_of_large_total (g : ApproximateLift X P D η)
    (hp : Fintype.card (WittCoordIdx dep) * (P.R + P.Δ + 2) < p) {f : g.N.tov747052.w775052}
    (h : f ∈ shiftSpan p (ResidueField p) g.a.T fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)) :
    f = 0 := by
  refine zero_of_missing_targets g.a (fun d w hw => ?_) h
  by_contra hne
  have up : ∑ β, scaledCoordinate p (level dep) D (d + w) β ≤
      Fintype.card (WittCoordIdx dep) * (P.R + P.Δ + 2) := by
    calc ∑ β, scaledCoordinate p (level dep) D (d + w) β ≤ ∑ _β : WittCoordIdx dep, (P.R + P.Δ + 2) :=
          Finset.sum_le_sum fun β _ => g.L.top _ hne β
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have low : ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) ≤
      ∑ β, scaledCoordinate p (level dep) D (d + w) β :=
    Finset.sum_le_sum fun β _ => div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left (w β) (d β)) (by positivity)
  linarith

-- Project 11 · P.M72799 · lines 236–263
-- Keep the lift and its length estimate. Rounding the labels raises
-- the comparison radius from two to three.
private def coarseLift (g : ApproximateLift X P D η) :
    LiftData X P η (coarseGrading p g.a.G D) (gridCoordinateWeight p) 3 where
  lift := g.L.lift
  mono := g.L.mono
  lift_inf := g.L.lift_inf
  w895121 := g.L.w895121
  length := g.L.length
  w582376 S h := graded_coarse (g.L.w582376 S h)
  top t ht β := by
    classical
    obtain ⟨d, hd, rfl⟩ :=
      Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 ht))
    have h := g.L.top d (Finsupp.mem_support_iff.1 hd) β
    linarith [(coarse_coordinate_bounds (p := p) D d β).1]
  le_lift t := by
    rw [coarse_range]
    refine gridRange_le g.a.G fun d hd => (g.L.le_lift d).trans (g.L.mono (cell_mono X.C
      ((measurable_truncatedStrip P).inter (measurableSet_cellNeighborhood P _ _))
      ((measurable_truncatedStrip P).inter (measurableSet_cellNeighborhood P _ _))
      (LE.le.eventuallySubset ?_)))
    rintro ω ⟨hg, hy⟩
    refine ⟨hg, fun β => ?_⟩
    have e : coarseLabel p D d = t := hd
    rw [← e]
    linarith [coarse_radius (p := p) (hy β)]
  lift_le E hE := by
    rw [coarse_range]
    refine (g.L.lift_le E hE).trans (gridRange_mono g.a.G fun d ⟨ω, hω, hy⟩ _ => ⟨ω, hω, fun β => ?_⟩)
    linarith [coarse_radius (p := p) (hy β)]

-- Project 11 · P.M72799 · lines 265–280
-- Move the source block by a short shift, then apply the approximate
-- lift to the translated threshold.
private theorem move_after_short_shift (g : ApproximateLift X P D η)
    (z : WittCoordIdx dep → ℤ) (T : Finset (WittCoordIdx dep))
    {J : g.N.tov747052.w775052}
    (hShort : J ∈ shiftSpan p (ResidueField p) g.a.T fun w => ∀ β ∈ T, w β ≤ 2 * p ^ (D + β.1.2))
    (t : WittCoordIdx dep → ℕ) (c : ℝ) (hc : c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - gridCoordinateWeight p t β)) :
    imageOf (evaluateAction g.a.T (integerPoint p (ResidueField p) z) * J)
        (gridRange (coarseGrading p g.a.G D) {t}) ≤
      g.L.lift (X.Y z (indicator T) 0 c) := by
  rw [coarse_range, image_mul]
  refine ((image_preimage _).monotone_l (image_le_shifted_range g.a hShort _)).trans
    (image_le_of_blocks g.a.G fun d' ⟨d, hd, w, hw, hd'⟩ => ?_)
  subst hd'
  refine g.move z T (d + w) c (hc.trans (Finset.sum_le_sum fun β hβ => ?_))
  have e : coarseLabel p D d = t := hd
  have h₁ := scaledCoordinate_add_le (p := p) (d := d) (hw β hβ)
  have h₂ := (coarse_coordinate_bounds (p := p) D d β).2
  rw [← e]
  linarith

-- Project 11 · P.M72799 · lines 282–303
-- The dual weight at each singleton records the mass on one
-- coordinate. All terms are nonnegative.
private theorem weight_eq_sum {C : Type} (w : C → ℝ) (a : C →₀ ℕ) :
    Finsupp.weight w a = ∑ γ ∈ a.support, (a γ : ℝ) * w γ := by
  simp [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem support_at_higher_levels {β : WittCoordIdx dep} {s : WittMultiIndex dep}
    (hWeights : ∀ l, dualWeight p (indicatorWeight {l}) s =
      dualWeight p (indicatorWeight {l}) (Finsupp.single β 1))
    (hLevel : levelWeight p (Finsupp.single β 1) < levelWeight p s) :
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ dualWeight p 1 s = 1 / (p : ℝ) ^ β.1.2 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pos : ∀ k : ℕ, (0 : ℝ) < (p : ℝ) ^ k := fun k => pow_pos (by linarith) k
  have single : ∀ w : WittCoordIdx dep → ℝ, Finsupp.weight w (Finsupp.single β 1) = w β := fun w => by
    simp [Finsupp.weight_apply]
  have ind : ∀ (l l' : ι), 0 ≤ indicatorWeight {l} l' := fun l l' => by
    simp only [indicatorWeight]; split_ifs <;> norm_num
  have deg : ∀ l, ∑ γ ∈ s.support, (s γ : ℝ) * (indicatorWeight {l} γ.1.1 / (p : ℝ) ^ γ.1.2) =
      indicatorWeight {l} β.1.1 / (p : ℝ) ^ β.1.2 := fun l => by
    have h := hWeights l
    rwa [dualWeight, dualWeight, single, weight_eq_sum] at h
  have height : (β.1.2 : ℝ) / (p : ℝ) ^ β.1.2 <
      ∑ γ ∈ s.support, (s γ : ℝ) * (γ.1.2 / (p : ℝ) ^ γ.1.2) := by
    rwa [levelWeight, levelWeight, single, weight_eq_sum] at hLevel
  have one : ∀ γ ∈ s.support, (1 : ℝ) ≤ s γ := fun γ hγ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hγ)
  -- Project 11 · P.M72799 · lines 305–352
  -- The entire mass lies over the original coordinate. A term at or
  -- below the original level would exhaust that mass, contradicting
  -- the strict increase of the level weight.
  have sameCoordinate : ∀ γ ∈ s.support, γ.1.1 = β.1.1 := by
    intro γ hγ
    by_contra hne
    have h := deg γ.1.1
    have zero : indicatorWeight {γ.1.1} β.1.1 = 0 := by simp [indicatorWeight, Ne.symm hne]
    have le := Finset.single_le_sum
      (f := fun γ' => (s γ' : ℝ) * (indicatorWeight {γ.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2))
      (fun γ' _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (ind _ _) (pos _).le)) hγ
    have hpos : 0 < (s γ : ℝ) * (indicatorWeight {γ.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2) := by
      simp only [indicatorWeight, Finset.mem_singleton, ↓reduceIte]
      exact mul_pos (by linarith [one γ hγ]) (div_pos one_pos (pos _))
    rw [zero, zero_div] at h
    linarith
  refine ⟨fun γ hγ => ⟨sameCoordinate γ hγ, ?_⟩, ?_⟩
  · by_contra hk
    rw [not_lt] at hk
    set f : WittCoordIdx dep → ℝ := fun γ' => (s γ' : ℝ) / (p : ℝ) ^ γ'.1.2 with hf
    have nonneg : ∀ γ', 0 ≤ f γ' := fun γ' => div_nonneg (Nat.cast_nonneg _) (pos _).le
    have total : ∑ γ' ∈ s.support, f γ' = 1 / (p : ℝ) ^ β.1.2 := by
      have e : ∀ γ' ∈ s.support,
          (s γ' : ℝ) * (indicatorWeight {β.1.1} γ'.1.1 / (p : ℝ) ^ γ'.1.2) = f γ' := by
        intro γ' h'
        have one' : indicatorWeight {β.1.1} γ'.1.1 = 1 := by simp [indicatorWeight, sameCoordinate γ' h']
        rw [one']
        simp only [hf]
        ring
      have eβ : indicatorWeight {β.1.1} β.1.1 = 1 := by simp [indicatorWeight]
      rw [← Finset.sum_congr rfl e, deg, eβ]
    have lower : 1 / (p : ℝ) ^ β.1.2 ≤ f γ :=
      (one_div_le_one_div_of_le (pos _) (pow_le_pow_right₀ hp.le hk)).trans
        (div_le_div_of_nonneg_right (one γ hγ) (pos _).le)
    have split := Finset.add_sum_erase s.support f hγ
    have zero : ∀ γ' ∈ s.support.erase γ, f γ' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun γ' _ => nonneg γ').1
        (le_antisymm (by linarith) (Finset.sum_nonneg fun γ' _ => nonneg γ'))
    have exactWeight : f γ = 1 / (p : ℝ) ^ β.1.2 := by
      rw [Finset.sum_eq_zero zero, add_zero] at split; linarith
    have hsum : ∑ γ' ∈ s.support, (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ.1.2 * f γ := by
      rw [← Finset.add_sum_erase _ _ hγ, Finset.sum_eq_zero fun γ' h' => ?_, add_zero]
      · simp only [hf]; ring
      · calc (s γ' : ℝ) * (γ'.1.2 / (p : ℝ) ^ γ'.1.2) = γ'.1.2 * f γ' := by simp only [hf]; ring
          _ = 0 := by rw [zero γ' h', mul_zero]
    rw [hsum, exactWeight, mul_one_div] at height
    have : (γ.1.2 : ℝ) ≤ β.1.2 := by exact_mod_cast hk
    exact absurd height (not_lt.2 (div_le_div_of_nonneg_right this (pos _).le))
  · have := Fintype.ofFinite ι
    rw [dualWeight_eq_of_indicators hWeights 1, dualWeight, single]
    simp

-- Project 11 · P.M72799 · lines 354–376
-- Read the lifting identity on a single generator and collect the
-- remaining shifts, preserving the support and weight conditions.
omit [Finite ι] in
private theorem generator_remainder [Fintype ι] {E : Type} [Ring E] [Algebra (ResidueField p) E]
    {T : WittMultiIndex (coordinateDepth dep) →₀ E} {e : (ι → ℤ) → WittPolynomial (ResidueField p) dep}
    {ϱ : WittPolynomial (ResidueField p) dep →ₐ[ResidueField p] E} {ν : WittCoordIdx dep → E}
    (hl : WittLift p (ResidueField p) D T e ϱ ν) (β : WittCoordIdx dep) :
    ∃ r : WittMultiIndex dep →₀ E, ϱ (MvPolynomial.X β) = ν β + (r.sum fun _ f => f) ∧
      ∀ s, r s ∈ homogeneousShift p (ResidueField p) D T s ∧ (s ∈ r.support →
        (∀ l, dualWeight p (indicatorWeight {l}) s = dualWeight p (indicatorWeight {l}) (Finsupp.single β 1)) ∧
          levelWeight p (Finsupp.single β 1) < levelWeight p s) := by
  classical
  have h := hl.lead (Finsupp.single β 1) Finset.univ.toList (Finset.nodup_toList _)
    fun β' => Finset.mem_toList.2 (Finset.mem_univ β')
  have prod :
      (Finset.univ.toList.map fun β' => ν β' ^ (Finsupp.single β 1 : WittMultiIndex dep) β').prod = ν β := by
    rw [List.prod_map_eq_pow_single β _ fun β' hne _ => by simp [Ne.symm hne],
      List.count_eq_one_of_mem (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ β)),
      pow_one, Finsupp.single_eq_same, pow_one]
  rw [prod, ← MvPolynomial.X] at h
  obtain ⟨r, hr, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h
  refine ⟨r, by rw [hsum]; abel, fun s => ⟨SetLike.le_def.1 (iSup_le fun _ => le_rfl) (hr s),
    fun hs => ?_⟩⟩
  by_contra hne
  exact Finsupp.mem_support_iff.1 hs
    ((Submodule.mem_bot (ResidueField p)).1 (SetLike.le_def.1 (iSup_le fun h => (hne h).elim) (hr s)))

-- Project 11 · P.M72799 · lines 378–382
-- A singleton indicator gives the unit shift in that coordinate.
omit [Finite ι] in
private theorem indicator_singleton (β : WittCoordIdx dep) : indicator {β} = Pi.single β 1 :=
  funext fun γ => by by_cases h : γ = β <;> simp [indicator, h]

end Action

-- Project 11 · P.M72799 · lines 384–395
-- The prime bound supplies the coefficient cutoff required by the
-- Witt lift. Choose the remainder for each generator.
theorem constructCellRepresentation : CellRepresentationInput := by
  intro p _ ι _ _ dep
  obtain ⟨π, e, hd, hl⟩ := exists_witt_lift p dep (ResidueField p)
  refine ⟨π, e, hd, fun Ω κ X P D η hR hp g => ?_⟩
  have cut : ∀ β : WittCoordIdx dep, P.R + P.Δ + 2 < p := fun β => by
    have : (1 : ℝ) ≤ Fintype.card (WittCoordIdx dep) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨β⟩
    nlinarith
  obtain ⟨ϱ, ν, hlift⟩ := hl g.N.tov747052.w775052 D g.a.T g.a.rep fun I β hI =>
    zero_of_large_coordinate g (cut β) I β hI
  choose r hr using generator_remainder hlift
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨{ N := g.N, G := coarseGrading p g.a.G D, ϱ := ϱ, ν := ν, r := r
  -- Project 11 · P.M72799 · lines 396–408
  -- Use the coarser grading and transport the shift and commutation laws.
            generator := fun β => (hr β).1
            w727026 := fun β t => by
              rw [← Finsupp.single_eq_pi_single]
              exact coarse_shift hp0 (homogeneous_shift g.a (leading_shift hlift β)) t
            w410106 := fun β s t => coarse_shift hp0 (homogeneous_shift g.a ((hr β).2 s).1) t
            w734052 := fun β s hs => support_at_higher_levels (((hr β).2 s).2 hs).1 (((hr β).2 s).2 hs).2
            commute := fun β β' s s' =>
              ⟨commute_of_shift_span g.a.rep (leading_shift hlift β) (leading_shift hlift β'),
                commute_of_shift_span g.a.rep (leading_shift hlift β) ((hr β').2 s').1,
                commute_of_shift_span g.a.rep ((hr β).2 s).1 ((hr β').2 s').1⟩
            L := coarseLift g
            point := fun z T t c hc => ?_
            last := fun β => ?_ }⟩
  -- Project 11 · P.M72799 · lines 409–417
  -- For a point, discard the large-shift error. For the last coordinate
  -- use the polynomial with constant coefficient one supplied by the lift.
  · obtain ⟨J, hShort, hError⟩ := hlift.point z
    rw [sub_eq_zero.1 (zero_of_large_total g hp hError)]
    exact move_after_short_shift g _ T (shiftSpan_mono (fun w hw β _ => hw β) hShort) t c hc
  · obtain ⟨J, hShort, f, hConst, hf⟩ := hlift.top β
    refine ⟨f, hConst, fun t c hc => ?_⟩
    rw [← hf, ← indicator_singleton β]
    refine move_after_short_shift g _ {β} (shiftSpan_mono (fun w hw β' hβ' => ?_) hShort) t c ?_
    · rw [Finset.mem_singleton.1 hβ']; exact hw.1
    · rw [Finset.sum_singleton]; exact hc

end RationalAbcReading.Original
