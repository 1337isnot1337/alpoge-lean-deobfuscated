import RationalAbc.LocalEstimate.FiberInduction
import RationalAbc.LocalEstimate.BlockDiagonal
import RationalAbc.LocalEstimate.StepErrors

/-!
# Limits of the dyadic diagonal and associated graded

Archive P.M89363. At precision k, decompose the space into the spectral
blocks on which the floor of 2^k times the coordinate is constant.
There are two kinds of convergence relative to the fixed opposite pair m.

* DiagonalLimit φ φ₀ requires stability of every upper step under φ
  and operatorRank (dyadicDiagonal k φ − φ₀) tending to zero.
* GradedLimit x x₀ means convergence of the graded subspaces, one
  threshold at a time, in the lattice distance.

For the graded limit, equality of the distributions controls the lengths
at each threshold. Equality after the box sum (⊞₂) with m.up gives containment up to
a shift of 2^(−k), assuming m cancels on every step of the target.
For spectral evaluation, first prove a rank estimate for indicators
of rays with no atom at the target endpoint. These endpoints are dense.
Fiber induction extends the argument to all the functions admitted by the
spectral calculus. On remaining functions both evaluations are zero.

The closing results transport unit actions, step inequalities for operators
and two-sided step errors. They apply when the stated limits exist.
-/
noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Coordinates
open MetricCone GaussianGrid
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

namespace OppositePair
variable (m : OppositePair M)
def dyadicResolution (k : ℕ) : IntegerResolution M := (m.exists_floor_resolution two_ne_zero k).choose
def dyadicDiagonal (k : ℕ) (φ : SpectralOperator M) : SpectralOperator M := ((m.dyadicResolution k).assemble fun i => (m.dyadicResolution k).π i * φ).choose
def dyadicGraded (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.dyadicResolution k).atLeast i).mapEnd ((m.dyadicResolution k).π i)
/-- The source preserves each upper step of m and its dyadic diagonals converge in rank. -/
def DiagonalLimit (φ φ₀ : SpectralOperator M) : Prop :=
  (∀ a, ResolutionStable φ (m.up.step a)) ∧ Tendsto (fun k => ValuedSpace.operatorRank (m.dyadicDiagonal k φ - φ₀)) atTop (𝓝 0)
/-- Pointwise in the threshold, with lattice distance on the subspaces. -/
def GradedLimit (x x₀ : M.UnitFiltration) : Prop :=
  ∀ a, Tendsto (fun k => ValuedLattice.latticeDistance (m.dyadicGraded k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ ψ₀ : SpectralOperator M} {x y x₀ y₀ : M.UnitFiltration} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem dyadicResolution_proj (m : OppositePair M) (k : ℕ) (i : ℤ) : (m.dyadicResolution k).π i = m.floorProjector 2 k i :=
  (m.exists_floor_resolution two_ne_zero k).choose_spec.1 i
private theorem dyadicResolution_atLeast (m : OppositePair M) (k : ℕ) (i : ℤ) : (m.dyadicResolution k).atLeast i = m.up.step (i / 2 ^ k) := by
  simpa [dyadicResolution] using (m.exists_floor_resolution two_ne_zero k).choose_spec.2.2.1 i
private theorem dyadicResolution_below_le (m : OppositePair M) (k : ℕ) (i : ℤ) : (m.dyadicResolution k).below i ≤ m.down.step (-(i / 2 ^ k)) := by
  have belowEq : (m.dyadicResolution k).below i = _ := (m.exists_floor_resolution two_ne_zero k).choose_spec.2.2.2 i
  exact belowEq.trans_le (iSup₂_le fun b hb => m.down.anti (by simpa using hb.le))
private theorem stable_dyadicStep (h : ∀ a, ResolutionStable φ (m.up.step a)) (k : ℕ) (i : ℤ) : ResolutionStable φ ((m.dyadicResolution k).atLeast i) :=
  dyadicResolution_atLeast m k i ▸ h _
private theorem stable_dyadicProj (h : m.CancelsAt S) (k : ℕ) (i : ℤ) : ResolutionStable ((m.dyadicResolution k).π i) S := dyadicResolution_proj m k i ▸ spectralEval_stable h _
private theorem dyadicDiagonal_eq (m : OppositePair M) (k : ℕ) (φ : SpectralOperator M) : m.dyadicDiagonal k φ = GaussianGrid.blockDiagonal (m.dyadicResolution k) φ := rfl
private theorem dyadicGraded_eq (m : OppositePair M) (k : ℕ) (S : M.Sub Unit) : m.dyadicGraded k S = GaussianGrid.associatedGraded (m.dyadicResolution k) S := rfl

theorem dyadicGraded_mono (h : S ≤ T) : m.dyadicGraded k S ≤ m.dyadicGraded k T := GaussianGrid.associatedGraded_mono (m.dyadicResolution k) h
theorem length_dyadicGraded (S : M.Sub Unit) : ValuedSpace.subspaceLength (m.dyadicGraded k S) = ValuedSpace.subspaceLength S := GaussianGrid.length_associatedGraded (m.dyadicResolution k) S
theorem dyadicGraded_of_cancels (h : m.CancelsAt S) : m.dyadicGraded k S = S := GaussianGrid.associatedGraded_of_stable (stable_dyadicProj h k)
theorem dyadicDiagonal_mul (h : ∀ a, ResolutionStable φ (m.up.step a)) (h' : ∀ a, ResolutionStable ψ (m.up.step a)) :
    m.dyadicDiagonal k (φ * ψ) = m.dyadicDiagonal k φ * m.dyadicDiagonal k ψ := GaussianGrid.blockDiagonal_mul_of_stable (stable_dyadicStep h k) (stable_dyadicStep h' k)
theorem mapEnd_dyadicDiagonal_le (h : ∀ a, ResolutionStable φ (m.up.step a)) (S : M.Sub Unit) :
    (m.dyadicGraded k S).mapEnd (m.dyadicDiagonal k φ) ≤ m.dyadicGraded k (S.mapEnd φ) := GaussianGrid.mapEnd_blockDiagonal_le (stable_dyadicStep h k) S

theorem DiagonalLimit.one : m.DiagonalLimit 1 1 :=
  ⟨fun _ => ResolutionStable.one _, by simp [dyadicDiagonal_eq, GaussianGrid.blockDiagonal_one, ValuedSpace.operatorRank_eq_zero.2 rfl]⟩

private theorem DiagonalLimit.zero : m.DiagonalLimit 0 0 :=
  ⟨fun _ => ResolutionStable.zero _, by simp [dyadicDiagonal_eq, GaussianGrid.blockDiagonal_zero, ValuedSpace.operatorRank_eq_zero.2 rfl]⟩

theorem DiagonalLimit.mul (h : m.DiagonalLimit φ φ₀) (h' : m.DiagonalLimit ψ ψ₀) : m.DiagonalLimit (φ * ψ) (φ₀ * ψ₀) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => ValuedSpace.operatorRank_nonneg _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  have split : m.dyadicDiagonal k φ * m.dyadicDiagonal k ψ - φ₀ * ψ₀ = (m.dyadicDiagonal k φ - φ₀) * m.dyadicDiagonal k ψ + φ₀ * (m.dyadicDiagonal k ψ - ψ₀) := by
    rw [sub_mul, mul_sub]; abel
  rw [dyadicDiagonal_mul h.1 h'.1, split]
  exact (ValuedSpace.operatorRank_add_le _ _).trans (add_le_add (ValuedSpace.operatorRank_mul_le _ _).1 (ValuedSpace.operatorRank_mul_le _ _).2)

private theorem DiagonalLimit.add (h : m.DiagonalLimit φ φ₀) (h' : m.DiagonalLimit ψ ψ₀) : m.DiagonalLimit (φ + ψ) (φ₀ + ψ₀) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => ValuedSpace.operatorRank_nonneg _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [dyadicDiagonal_eq, GaussianGrid.blockDiagonal_add, add_sub_add_comm]
  exact ValuedSpace.operatorRank_add_le _ _

private theorem DiagonalLimit.smul (c : K) (h : m.DiagonalLimit φ φ₀) : m.DiagonalLimit (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => ValuedSpace.operatorRank_nonneg _) (fun k => ?_) h.2⟩
  rw [dyadicDiagonal_eq, GaussianGrid.blockDiagonal_smul, ← smul_sub]
  exact GaussianGrid.operatorRank_smul_le _ _

private theorem DiagonalLimit.of_tendsto {a a₀ : ℕ → SpectralOperator M} (h : ∀ n, m.DiagonalLimit (a n) (a₀ n)) (hφ : ∀ b, ResolutionStable φ (m.up.step b))
    (lim : Tendsto (fun n => ValuedSpace.operatorRank (a n - φ)) atTop (𝓝 0))
    (limTarget : Tendsto (fun n => ValuedSpace.operatorRank (a₀ n - φ₀)) atTop (𝓝 0)) : m.DiagonalLimit φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (ValuedSpace.operatorRank_nonneg _), fun ε hε => ?_⟩⟩
  have third_pos : 0 < ε / 3 := by positivity
  obtain ⟨n, h₁, h₂⟩ := ((lim.eventually_lt_const third_pos).and (limTarget.eventually_lt_const third_pos)).exists
  filter_upwards [(h n).2.eventually_lt_const third_pos] with k hk
  have small : ValuedSpace.operatorRank (m.dyadicDiagonal k φ - m.dyadicDiagonal k (a n)) ≤ ValuedSpace.operatorRank (a n - φ) := by
    rw [GaussianGrid.operatorRank_sub_symm, dyadicDiagonal_eq, dyadicDiagonal_eq, ← GaussianGrid.blockDiagonal_sub]
    exact GaussianGrid.operatorRank_blockDiagonal_le (stable_dyadicStep (fun b => ((h n).1 b).sub (hφ b)) k)
  linarith [GaussianGrid.operatorRank_triangle (m.dyadicDiagonal k φ) (m.dyadicDiagonal k (a n)) φ₀, GaussianGrid.operatorRank_triangle (m.dyadicDiagonal k (a n)) (a₀ n) φ₀]

theorem GradedLimit.of_cancels (h : m.CancelsOnSteps x) : m.GradedLimit x x := fun a => by
  simpa only [dyadicGraded_of_cancels (h a), ValuedLattice.valDist_self] using tendsto_const_nhds

private theorem dyadicGraded_le_shifted_step (h : m.CancelsOnSteps x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.dyadicGraded k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  refine iSup_le fun i => ?_
  have up : x.step a ⊓ (m.dyadicResolution k).atLeast i ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) := by
    rw [dyadicResolution_atLeast, ← e]
    exact LatticeFiltration.inf_le_step_box _ _ _ _
  have keep := stable_dyadicProj (m.opposite.cancels_box h m.opposite.cancels_left (a + i / 2 ^ k)) k i
  have hdown := ((m.dyadicResolution k).image_le_below (lt_add_one i)).trans (dyadicResolution_below_le m k _)
  refine (le_inf ((SubmoduleModel.Sub.mapEnd_mono _ up).trans keep) ((mapEnd_le_operatorImage _ _).trans hdown)).trans ?_
  refine (LatticeFiltration.inf_le_step_box _ _ _ _).trans (le_of_eq ?_)
  rw [m.opposite.undo_shift h]
  congr 1
  push_cast
  ring

private theorem tendsto_val_shifted_step (x : M.UnitFiltration) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have limThreshold : Tendsto (fun k : ℕ => a - 1 / 2 ^ k) atTop (𝓝 a) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub a
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun j k h => x.anti (by gcongr; norm_num)
  have inf : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (sub_le_self _ (by positivity)))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := (limThreshold.eventually_const_lt hb).exists
    exact iInf_le_of_le k (x.anti hk.le)
  exact inf ▸ CompleteValuedLattice.tendsto_val_iInf anti

theorem GradedLimit.of_distribution_box_eq (h : m.CancelsOnSteps x₀) (law : x.distribution = x₀.distribution) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) : m.GradedLimit x x₀ := by
  intro a
  have lim := ((tendsto_val_shifted_step x₀ a).sub_const (val (x₀.step a))).const_mul 2
  rw [sub_self, mul_zero] at lim
  refine squeeze_zero (fun _ => ValuedLattice.valDist_nonneg _ _) (fun k => ?_) lim
  have len : val (m.dyadicGraded k (x.step a)) = val (x₀.step a) :=
    (length_dyadicGraded _).trans (by rw [← ValuedSpace.val_eq_dim, ← LatticeFiltration.distribution_Ici, law, LatticeFiltration.distribution_Ici])
  have triangle := ValuedLattice.distance_triangle (m.dyadicGraded k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [ValuedLattice.valDist_of_le (dyadicGraded_le_shifted_step h e k a), ValuedLattice.valDist_comm (x₀.step (a - _)),
    ValuedLattice.valDist_of_le (x₀.anti (sub_le_self a (by positivity))), len] at triangle
  linarith

section SpectralRays
variable (N : OppositePair M) (a : ℝ)
private theorem countableFibers_Ici : CountableFibers ((Set.Ici a).indicator (1 : ℝ → K)) := .indicator_one measurableSet_Ici
private theorem countableFibers_Iio : CountableFibers ((Set.Iio a).indicator (1 : ℝ → K)) := .indicator_one measurableSet_Iio

private theorem spectralEval_Ici_idempotent :
    N.spectralEval ((Set.Ici a).indicator 1) * N.spectralEval ((Set.Ici a).indicator 1) = N.spectralEval ((Set.Ici a).indicator 1) := by
  rw [spectralEval, ← cellEval_mul (countableFibers_Ici a) (countableFibers_Ici a), ← Set.inter_indicator_one, Set.inter_self]

private theorem image_complement_Ici_le : operatorImage (1 - N.spectralEval ((Set.Ici a).indicator 1)) ≤ N.down.step (-a) := by
  have compl : 1 - N.spectralEval ((Set.Ici a).indicator 1) = N.spectralEval ((Set.Iio a).indicator 1) := by
    rw [sub_eq_iff_eq_add', spectralEval, spectralEval, ← cellEval_add (countableFibers_Ici a) (countableFibers_Iio a), ← Set.compl_Ici,
      Set.indicator_self_add_compl, cellEval_one]
  rw [compl, ← N.operatorImage_Iic_neg, neg_neg, ← Set.inter_eq_right.2 (Set.Iio_subset_Iic_self (a := a)),
    Set.inter_indicator_one, spectralEval, cellEval_mul (.indicator_one measurableSet_Iic) (countableFibers_Iio a)]
  exact operatorImage_mul_le _ _

private theorem image_complement_Ici_of_no_atom (ha : N.up.distribution {a} = 0) :
    operatorImage (1 - N.spectralEval ((Set.Ici a).indicator 1)) = N.down.step (-a) := by
  refine ValuedSpace.eq_of_le_of_length_ge (image_complement_Ici_le N a) ?_
  have idem : IsCompl (operatorImage _) (operatorImage _) := SubmoduleModel.Sub.isCompl_mapEnd_idempotent (spectralEval_Ici_idempotent N a)
  have add := ValuedSpace.length_add_of_isCompl idem
  rw [operatorImage_Ici] at add
  linarith [ValuedSpace.length_add_of_isCompl (N.opposite.isCompl_of_no_atom ha)]
end SpectralRays

private theorem DiagonalLimit.indicator_Ici {N N₀ : OppositePair M} (h : N.CancelsOnSteps m.up) (up : m.GradedLimit N.up N₀.up) (hdown : m.GradedLimit N.down N₀.down)
    {a : ℝ} (ha : N₀.up.distribution {a} = 0) :
    m.DiagonalLimit (N.spectralEval ((Set.Ici a).indicator 1)) (N₀.spectralEval ((Set.Ici a).indicator 1)) := by
  have stableRay := fun b => spectralEval_stable (h b) ((Set.Ici a).indicator (1 : ℝ → K))
  refine ⟨stableRay, squeeze_zero (fun _ => ValuedSpace.operatorRank_nonneg _) (fun k => ?_) (by simpa using (up a).add (hdown (-a)))⟩
  refine (GaussianGrid.operatorRank_sub_projector_le (spectralEval_Ici_idempotent N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [operatorImage_Ici, ← N.operatorImage_Ici]
    exact (ValuedLattice.rel_mono_left (GaussianGrid.image_blockDiagonal_le (stable_dyadicStep stableRay k)) _).trans (GaussianGrid.rel_le_latticeDistance _ _)
  · rw [image_complement_Ici_of_no_atom N₀ a ha, dyadicDiagonal_eq, ← GaussianGrid.blockDiagonal_one (m.dyadicResolution k), ← GaussianGrid.blockDiagonal_sub]
    refine (ValuedLattice.rel_mono_left ?_ _).trans (GaussianGrid.rel_le_latticeDistance _ _)
    exact (GaussianGrid.image_blockDiagonal_le (stable_dyadicStep (fun b => (ResolutionStable.one _).sub (stableRay b)) k)).trans
      (dyadicGraded_mono (image_complement_Ici_le N a))

/-- Deduce the diagonal limit for a function of the spectral coordinate from
the two graded limits and cancellation on the upper steps of m. -/
theorem DiagonalLimit.spectralEval {N N₀ : OppositePair M} (h : N.CancelsOnSteps m.up) (up : m.GradedLimit N.up N₀.up) (hdown : m.GradedLimit N.down N₀.down) (f : ℝ → K) :
    m.DiagonalLimit (N.spectralEval f) (N₀.spectralEval f) := by
  by_cases hf : CountableFibers f
  · have closed : GaussianGrid.FiberInduction fun f : ℝ → K => m.DiagonalLimit (cellEval N.spectralCells f) (cellEval N₀.spectralCells f) :=
      { one := by simpa only [cellEval_one] using DiagonalLimit.one
        add := fun f g hf hg p q => by simpa only [cellEval_add hf hg] using p.add q
        mul := fun f g hf hg p q => by simpa only [cellEval_mul hf hg] using p.mul q
        smul := fun c f hf p => by simpa only [cellEval_smul c hf] using p.smul c
        lim := fun f g hf hg p lim => DiagonalLimit.of_tendsto p (fun b => spectralEval_stable (h b) f)
          (GaussianGrid.tendsto_operatorRank_cellEval_sub _ hf hg lim) (GaussianGrid.tendsto_operatorRank_cellEval_sub _ hf hg lim) }
    have atoms : {a : ℝ | 0 < N₀.up.distribution {a}}.Countable := Measure.countable_meas_level_set_pos measurable_id
    exact closed.of_dense_rays (atoms.dense_compl ℝ) (fun a ha => DiagonalLimit.indicator_Ici h up hdown (by simpa using ha)) hf
  · have zero : ∀ n : OppositePair M, n.spectralEval f = 0 := fun n => (exists_cell_eval n.spectralCells).choose_spec.2.2.2.2 f hf
    rw [zero, zero]
    exact DiagonalLimit.zero

private theorem DiagonalLimit.tendsto_mapEnd (h : m.DiagonalLimit φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => ValuedLattice.latticeDistance (m.dyadicGraded k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => ValuedLattice.latticeDistance (L := M.Sub Unit) ((m.dyadicGraded k S).mapEnd (m.dyadicDiagonal k φ)) (S₀.mapEnd φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ValuedLattice.valDist_nonneg _ _) (fun k => ?_) (by simpa using (h.2.const_mul 2).add hS)
  refine (ValuedLattice.distance_triangle _ ((m.dyadicGraded k S).mapEnd φ₀) _).trans (add_le_add ?_ (GaussianGrid.latticeDistance_mapEnd_le _ _ _))
  simpa using ValuedSpace.latticeDistance_mapEnd_le (m.dyadicDiagonal k φ) φ₀ (m.dyadicGraded k S)

theorem GradedLimit.unitAction {u u₀ : (SpectralOperator M)ˣ} (h : m.DiagonalLimit u.1 u₀.1) (h' : m.DiagonalLimit u⁻¹.1 u₀⁻¹.1) (hx : m.GradedLimit x x₀) :
    m.GradedLimit (unitAction u • x) (unitAction u₀ • x₀) := fun a =>
  (h.tendsto_mapEnd (hx a)).congr fun k => by
    rw [step_unitAction, step_unitAction, dyadicGraded_eq, dyadicGraded_eq, dyadicDiagonal_eq,
      GaussianGrid.mapEnd_blockDiagonal_unit (stable_dyadicStep h.1 k) (stable_dyadicStep h'.1 k)]

theorem mapsSteps_of_limits (h : m.DiagonalLimit φ φ₀) (hx : m.GradedLimit x x₀) (hy : m.GradedLimit y y₀) (s : MapsSteps φ x y c) :
    MapsSteps φ₀ x₀ y₀ c := fun a =>
  ValuedLattice.le_of_tendsto_of_le (h.tendsto_mapEnd (hx a)) (hy (a - c))
    (.of_forall fun _ => (mapEnd_dyadicDiagonal_le h.1 _).trans (dyadicGraded_mono (s a)))

theorem stepError_of_limits (hx : m.GradedLimit x x₀) (hy : m.GradedLimit y y₀) (s : StepError x y c) : StepError x₀ y₀ c :=
  ⟨fun a => ValuedLattice.le_of_tendsto_of_le (hx a) (hy (a - c)) (.of_forall fun _ => dyadicGraded_mono (s.1 a)),
    fun a => ValuedLattice.le_of_tendsto_of_le (hy a) (hx (a - c)) (.of_forall fun _ => dyadicGraded_mono (s.2 a))⟩
end OppositePair

end LinearSystems.Coordinates
end RationalAbcReading.LocalGeometry
end
