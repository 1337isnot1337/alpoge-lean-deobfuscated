import RationalAbc.LocalEstimate.GaussianSample

/-!
# A shifted coordinate conditioned on the observed pairs

For archive P.M16955 we use the data of GaussianSample with κ > 0.
At each index β, the observed pair X,Y has variance (j β + 1)κ
in each coordinate. Flattening the pairs gives a diagonal covariance
matrix. Joint Gaussianity then identifies the full product law.

Write j = j β. The added variable has variance (4j + 2)κ and
prediction X + (jX + Y)/(j + 1). The independent residual has
variance 2κj/(j + 1) ≤ 2κ, including zero when j = 0. This gives
the denominator 4κ in the exponential tail estimate.
The shift splits against the cells of the pair lattice. Adding X
preserves splitting on the flattened lattice (`augmented_split`).
The coupling then represents the length of each cell intersected
with a step of the sum as the probability of a rectangle.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open RationalAbcReading.Lifts
open MetricCone Sampling ValuedSpace Selectors BlockShift

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeModel p} {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → Sample → ZMod (p ^ n)}

private theorem respectsCells_of_opposite {Ω L : Type} [MeasurableSpace Ω] [CompleteValuedLattice L] (C : MeasureLattice Ω L) {x x' : LatticeFiltration L}
    (o : LatticeFiltration.IsOpposite x x') (h : ∀ F, MeasurableSet F → LatticeFiltration.CancelsOnIndicator x x' (C.cell F)) (c : ℝ) : C.RespectsCells (x.step c) := by
  exact BlockImages.respectsCells_of_all_cancel C o h c

namespace SampledBlocks
open RationalAbcReading.LocalEstimate (flattenPairs map_flattenPairs joint_gaussian_tail)
variable (d : SampledBlocks ζ κ j E)

private theorem first_level (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    d.b.intoAmbient β (d.b.assign β (levelSpan (basisVector 0) i)) = ζ E (levelSelector n (β, false) i) := by
  exact d.b.first_level_image β hi

private theorem second_level (β : σ) {i : ℕ} (hi : i ≤ j β) :
    d.b.intoAmbient β (d.b.assign β (levelSpan (basisVector 1) (i + 1))) = ζ E (levelSelector n (β, true) (i + 1)) := by
  exact d.b.second_level_image β hi

private theorem first_up (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.b.first β z).up = d.b.intoAmbient β (d.b.assign β (levelSpan (basisVector 0 + z • basisVector 1) (j β + 1))) :=
  d.b.translated_first β z

private theorem first_zero (β : σ) : (d.b.first β 0).up = d.b.intoAmbient β (d.b.assign β (levelSpan (basisVector 0) (j β + 1))) := by
  rw [first_up, _root_.zero_smul, add_zero]

private def coordinate : σ × Bool → OppositePair W.M
  | (β, false) => d.b.first β 0
  | (β, true) => d.b.second β

private theorem coordinate_up : ∀ q, (d.coordinate q).up = ζ E (levelSelector n q (j q.1 + 1))
  | (β, false) => (d.first_zero β).trans (d.first_level β le_rfl)
  | (β, true) => (d.b.second_span β).trans (d.second_level β le_rfl)

/-- Use a single product index to read both members of each pair. -/
private def flattened : MeasureLattice (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.pushforward (flattenPairs σ) (flattenPairs σ).measurable

private theorem coordinate_representatives : ∃ f : σ × Bool → Lp ℝ 2 d.flattened.ν,
    (∀ q, f q =ᵐ[d.flattened.ν] fun x => x q) ∧ ∀ q, d.flattened.levelFiltration (f q) = ζ E (levelSelector n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.flattened.cell {x | a ≤ x q} = (d.coordinate q).up.step a ∧ d.flattened.cell {x | a ≤ -x q} = (d.coordinate q).down.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.cells.first_up β a, d.cells.first_down β a⟩
    · exact ⟨d.cells.second_up β a, d.cells.second_down β a⟩
  choose f hf levelFiltration _ using LatticeFiltration.exists_coordinate_Lp d.flattened cells
  exact ⟨f, hf, fun q => (levelFiltration q).trans (d.coordinate_up q)⟩

include d in
private theorem normal_combination (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    CenteredGaussian (b • ζ E w ⊞₂ ShiftedBoxEstimate.coneSum Finset.univ fun q => a q • ζ E (levelSelector n q (j q.1 + 1))) := by
  have h := d.b.linear
  simp only [← h.smul E _ _ d.b.uniform, ← apply_sum h d.b.uniform, ← h.add E _ _ d.b.uniform]
  exact d.normal _

include d in
private theorem coordinate_pairing (q q' : σ × Bool) : coneInner (ζ E (levelSelector n q (j q.1 + 1))) (ζ E (levelSelector n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  have h := d.b.linear
  rw [coneInner_levelSelector h d.b.uniform _ _ (d.b.lt _) (d.b.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private theorem flattened_law : d.flattened.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, levelFiltration⟩ := d.coordinate_representatives
  rw [measure_eq_pi_of_orthogonal d.flattened hf levelFiltration (fun a => by simpa using d.normal_combination 0 a 0) fun q q' ne => by simp [d.coordinate_pairing, ne]]
  simp only [← coneInner_self, d.coordinate_pairing, ite_true]

/-- Each coordinate has variance (j + 1)κ. Orthogonality and joint normality
give independence. Pushforward by the flattening equivalence is injective. -/
theorem law : d.C.ν = gaussianPairs j κ := (flattenPairs σ).map_measurableEquiv_injective (d.flattened_law.trans (map_flattenPairs j κ).symm)

private theorem twisted_singleton (β : σ) : twistedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0 = (d.b.first β (p ^ j β)).up := by
  rw [d.b.twist_first, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast]

theorem shifted_step_split_sum_cell (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (twistedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (twistedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (pairSum ⁻¹' F) ⊔
        (twistedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (pairSum ⁻¹' F)ᶜ := by
  rw [d.twisted_singleton]
  exact respectsCells_of_opposite (d.C.pushforward pairSum measurable_pairSum) (d.b.first β (p ^ j β)).opposite (fun _ => d.laws.sum_event d.cells β (p ^ j β)) c F hF

/-- Sum of the level-j first line and the level-one second line. -/
def shift (β : σ) : W.M.UnitFiltration := d.b.intoAmbient β (d.b.assign β (levelSpan (basisVector 0) (j β)) ⊞₂ d.b.assign β (levelSpan (basisVector 1) 1))
private theorem shift_image (β : σ) : d.shift β = d.b.intoAmbient β (d.b.assign β (shiftSpace p (j β))) :=
  d.laws.shift_eq d.mass d.pos β
theorem shift_sum (β : σ) : (d.b.first β 0).up ⊞₂ (d.b.first β (p ^ j β)).up = d.shift β ⊞₂ (d.b.first β 0).up := by
  exact d.laws.shift_sum d.mass d.pos β

private theorem shift_cancellation (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    LatticeFiltration.CancelsOnSteps (d.b.intoAmbient β' (d.b.assign β' (levelSpan (basisVector l) (j β' + 1)))) (d.b.intoAmbient β' (d.b.assign β' (BlockSubmodule.hyperplane p (j β') l)))
      (d.shift β) := by
  rw [shift_image]
  rcases eq_or_ne β β' with rfl | ne
  · simpa only [BlockImages.ambient] using shift_cancels (M := W.M) (ζ := d.b.ambient β) (d.laws.ambient_laws d.mass d.pos β) hl
  · rcases hl with rfl | rfl
    · have e := d.laws.other ne.symm 0 (.inl (shiftSpace_fg (p := p) (m := j β)))
      unfold cancelsAlong at e
      rw [d.b.first_at_zero, d.laws.first_down] at e
      simpa only [BlockImages.ambient] using e
    · have e := d.laws.second_other ne.symm (.inl (shiftSpace_fg (p := p) (m := j β)))
      unfold cancelsAlong at e
      rw [d.b.second_span, d.laws.second_down] at e
      simpa only [BlockImages.ambient] using e

theorem shift_split (β : σ) (a : ℝ) : d.C.RespectsCells ((d.shift β).step a) :=
  d.cells.split _ fun γ => by
    unfold cancelsAt
    rw [d.first_zero, d.laws.first_down, d.b.second_span, d.laws.second_down]
    exact ⟨d.shift_cancellation β γ (.inl rfl) a, d.shift_cancellation β γ (.inr rfl) a⟩

/-- The three selector weights for the shift plus the first coordinate. -/
private def augmentedWeight (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  levelSelector n (β, false) (j β) + levelSelector n (β, true) 1 + levelSelector n (β, false) (j β + 1)

private theorem shift_add_first (β : σ) : d.shift β ⊞₂ (d.b.first β 0).up = ζ E (augmentedWeight n j β) := by
  have h := d.b.linear
  rw [shift, d.b.intoAmbient_box, augmentedWeight, h.add E _ _ d.b.uniform, h.add E _ _ d.b.uniform, ← d.first_level β (j β).le_succ,
    ← d.second_level β (Nat.zero_le _), ← d.first_level β le_rfl, first_zero]

private theorem augmented_split (β : σ) (a : ℝ) : d.flattened.RespectsCells ((ζ E (augmentedWeight n j β)).step a) := fun F hF => by
  obtain ⟨f, -, levelFiltration⟩ := d.coordinate_representatives
  rw [← d.shift_add_first, show (d.b.first β 0).up = _ from d.coordinate_up (β, false), ← levelFiltration]
  exact (d.flattened.shift_add_and_respectsCells (fun b G hG => d.shift_split β b _ ((flattenPairs σ).measurable hG)) _ 0).2 a F hF

private def prediction (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem prediction_apply (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, prediction j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [prediction, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem pairing_augmented (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) : coneInner (ζ E (levelSelector n q i)) (ζ E (augmentedWeight n j β)) =
    (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) + (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  have h := d.b.linear
  rw [augmentedWeight, coneInner_apply_add h d.b.uniform, coneInner_apply_add h d.b.uniform, coneInner_levelSelector h d.b.uniform _ _ hi (d.b.lt β).le,
    coneInner_levelSelector h d.b.uniform _ _ hi ((Nat.zero_le _).trans_lt (d.b.lt β)), coneInner_levelSelector h d.b.uniform _ _ hi (d.b.lt β)]

include d in
private theorem coordinate_augmented (β : σ) (q : σ × Bool) :
    coneInner (ζ E (levelSelector n q (j q.1 + 1))) (ζ E (augmentedWeight n j β)) = prediction j β q * ((j q.1 + 1) * κ) := by
  rw [d.pairing_augmented β q (d.b.lt _), prediction, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem augmented_variance (β : σ) : coneNorm (ζ E (augmentedWeight n j β)) ^ 2 = (4 * j β + 2) * κ := by
  have h := d.b.linear
  rw [← coneInner_self]
  nth_rw 2 [augmentedWeight]
  rw [coneInner_apply_add h d.b.uniform, coneInner_apply_add h d.b.uniform]
  simp only [coneInner_comm (ζ E (augmentedWeight n j β))]
  rw [d.pairing_augmented β _ (d.b.lt β).le, d.pairing_augmented β _ ((Nat.zero_le _).trans_lt (d.b.lt β)), d.pairing_augmented β _ (d.b.lt β)]
  simp
  ring

private theorem prediction_variance (β : σ) :
    ∑ q, prediction j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, prediction_apply]
  simp [prediction]
  field_simp
  ring

/-- On A, X ≥ a and the step at a′ force the residual of the sum to reach s. -/
theorem meet (β : σ) (A : Set (PairSample σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    subspaceLength (d.C.cell A ⊓ (twistedFiltration ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, levelFiltration⟩ := d.coordinate_representatives
  obtain ⟨μ, _, fst, rectangle, law⟩ := exists_gaussian_coupling d.flattened hf levelFiltration (d.augmented_split β) (d.normal_combination _)
  have pos := d.pos
  have back : flattenPairs σ ⁻¹' ((flattenPairs σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flattenPairs σ).symm.measurable hA
  have fraction : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have inside : d.C.cell A ⊓ (d.b.first β (p ^ j β)).up.step a' ≤ d.C.cell A ⊓ (ζ E (augmentedWeight n j β)).step (a + a') := by
    have low : d.C.cell A ≤ (d.b.first β 0).up.step a := by
      rw [← d.cells.first_up]
      exact d.C.cell_mono_ae hA (measurableSet_le measurable_const (by fun_prop)) (.of_forall fun ω hω => (h ω hω).1)
    rw [← d.shift_add_first, ← d.shift_sum]
    exact le_inf inf_le_left ((inf_le_inf_right _ low).trans (LatticeFiltration.inf_le_step_box _ _ a a'))
  have tail := joint_gaussian_tail μ (v := fun q => (j q.1 + 1) * κ) (r := prediction j β) (N := (4 * j β + 2) * κ) (w := 2 * κ)
    (fun q => by positivity) (by rw [prediction_variance]; nlinarith [fraction.1]) (by positivity)
    (by rw [prediction_variance]; nlinarith [fraction.2])
    (fun c b => by simpa only [d.coordinate_pairing, d.coordinate_augmented, d.augmented_variance, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← pow_two] using law c b)
    hA' hs (a := a + a') fun x hx => by rw [prediction_apply]; exact (h _ hx).2
  rw [rectangle _ _ hA', fst, show d.flattened.ν = d.C.ν.map (flattenPairs σ) from rfl, map_measureReal_apply (flattenPairs σ).measurable hA',
    show d.flattened.cell _ = d.C.cell (flattenPairs σ ⁻¹' _) from rfl, back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [d.twisted_singleton]
  exact (ValuedLattice.val_mono inside).trans tail

/-- Assemble the joint law and the bound with the supplied transport. -/
def gaussianModel : GaussianModel p W.M j κ where
  C := d.C
  law := d.law
  Y z s t := (twistedFiltration ζ j E z s t).step
  zero_eq_cell := d.cells.zero_eq_cell
  fix z _ _ c h := congrArg (fun x : W.M.UnitFiltration => x.step c) (d.laws.twist_fixed z h)
  move := d.move
  shifted_step_split_sum_cell := d.shifted_step_split_sum_cell
  meet := d.meet
end SampledBlocks

end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
end
