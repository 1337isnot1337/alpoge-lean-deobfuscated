import RationalAbc.LocalEstimate.WeightedFrame
import RationalAbc.LocalEstimate.PeriodicBounds
import RationalAbc.LocalEstimate.FiltrationLevels
/-!
# A spectral pair for every finitely supported integer weight

Archive P.M92575. Complementary submodules give an opposite pair when
the first is finitely generated and the second contains a coordinate tail.
A common measure lattice realizes the basis and hyperplane steps as
coordinate half-spaces. For each finitely supported integer weight k,
the square-integrable sum x ↦ ∑ kᵢ xᵢ defines the pair weightPair k.

For an indicator the pair comes from the selected axes and the rest.
By addition over nonzero levels, weightPair k cancels on the steps assigned
to admissible graded submodules. A change of frame carrying each weight
space onto the corresponding space transports the associated pair.

Finally, periodic bounds pass to sums and negatives. For a fixed filtration,
a bound at the weight p^e k implies one at k by shifting the resolution.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open MetricCone BlockSubmodule ValuedSpace

section Modules
variable {p m : ℕ}
def weightSpace (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : BlockSubmodule p m := Finsupp.supported _ _ {l | k l = c}
def CarriesWeights (g : BlockFrame p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, BlockFrame.image g (weightSpace p m k c) = weightSpace p m k' c
def GradedBy (k : ℕ →₀ ℤ) (N : BlockSubmodule p m) : Prop := N = ⨆ c, N ⊓ weightSpace p m k c
theorem mem_standardHyperplane {a : ℕ} {v : BlockVector p m} : v ∈ hyperplane p m a ↔ v a = 0 := BlockSupport.mem_hyperplane
def eraseCoordinate (a : ℕ) : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m := LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def twoLevelSpan (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : BlockSubmodule p m := vectorSpan (p ^ i • (basisVector a + s • basisVector b)) ⊔ vectorSpan (p ^ (i + 1) • basisVector b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} {ops : FrameOperations Ω} (X : WeightedFrame m Ω κ ops) {ι : Type}

namespace WeightedFrame
def actionHom : BlockFrame p m →* valuePreservingAutos (Ω.Sub Unit) := lengthActionHom X.act
theorem action_assign (g : BlockFrame p m) {N : BlockSubmodule p m} (h : Admissible N) : X.actionHom g • X.assign N = X.assign (BlockFrame.image g N) := X.equivariant g N h
def transport (g : BlockFrame p m) (N : OppositePair Ω) : OppositePair Ω := N.map (X.act.preservesLength g)
theorem action_torus (g : BlockFrame p m) (N : OppositePair Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.actionHom g * unitAction (N.torus p D t) = unitAction ((X.transport g N).torus p D t) * X.actionHom g := by
  rw [actionHom, lengthActionHom_mul_unitAction, N.map_torus (X.act.preservesLength g)] <;> rfl
theorem transport_periodic {g : BlockFrame p m} {N : OppositePair Ω} {y : ℕ → ι → Ω.UnitFiltration} (h : UniformPeriodicBound N p y) :
    UniformPeriodicBound (X.transport g N) p fun D i => X.actionHom g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (OppositePair.PeriodicBound.map_iff (X.act.preservesLength g)).2 (hD i)

theorem opposite_of_complement {A A' : BlockSubmodule p m} (hA : A.FG) (hA' : ContainsTail A') (h : IsCompl A A') : LatticeFiltration.IsOpposite (X.assign A) (X.assign A') :=
  X.laws.toBlockLaws.opposite (.inl hA) (.inr hA') h
def complementaryPair {A A' : BlockSubmodule p m} (hA : A.FG) (hA' : ContainsTail A') (h : IsCompl A A') : OppositePair Ω := ⟨_, _, X.opposite_of_complement hA hA' h⟩
theorem cancels_of_split {A A' N : BlockSubmodule p m} (hA : A.FG) (hA' : ContainsTail A') (h : IsCompl A A') (hN : Admissible N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.complementaryPair hA hA' h).CancelsOnSteps (X.assign N) := X.laws.toBlockLaws.cancels_on_steps hA hA' h hN e
theorem assign_sup {N N' : BlockSubmodule p m} (h : Admissible N) (h' : Admissible N') (d : Disjoint N N') :
    X.assign (N ⊔ N') = X.assign N ⊞₂ X.assign N' := (X.laws.toBlockLaws.box_disjoint h h' d).symm
private theorem common_opposite_distribution {a : ℕ} {v w : BlockVector p m} (hv : v a = 1) (hw : w a = 1) :
    (X.assign (vectorSpan v)).distribution = (X.assign (vectorSpan w)).distribution := by
  have opposite := fun {v : BlockVector p m} (h : v a = 1) =>
    X.opposite_of_complement (Submodule.fg_span_singleton v) (BlockSupport.hyperplane_containsTail a) (BlockSupport.isCompl_of_coord_one h)
  rw [(opposite hv).symm.distribution, (opposite hw).symm.distribution]
theorem line_distribution {a : ℕ} {v : BlockVector p m} (h : v a = 1) : (X.assign (vectorSpan v)).distribution = (X.assign (vectorSpan (basisVector 0))).distribution := by
  rcases eq_or_ne a 0 with rfl | ne
  · exact X.common_opposite_distribution h (by simp [basisVector])
  · exact (X.common_opposite_distribution (w := basisVector 0 + basisVector a) h (by simp [basisVector, ne, ne.symm])).trans (X.common_opposite_distribution (a := 0) (by simp [basisVector, ne, ne.symm]) (by simp [basisVector]))
theorem basis_distribution_no_atoms (c : ℝ) : (X.assign (vectorSpan (basisVector 0))).distribution {c} = 0 := by
  have fg : (vectorSpan (basisVector 0 : BlockVector p m)).FG := Submodule.fg_span_singleton _
  refine X.laws.no_atoms (.inl fg) (fun h0 => ?_) c
  have len : logIndex (vectorSpan (basisVector 0 : BlockVector p m)) ⊥ = (m + 1 : ℕ) := by
    rw [vectorSpan, ← levelSpan_full]
    exact logIndex_levelSpan (isFrameVector_frameVector 1 0) le_rfl
  have sq := X.laws.toBlockLaws.sq_norm fg
  rw [h0, len, coneNorm_zero, zero_pow two_ne_zero] at sq
  exact (mul_pos X.laws.pos (by positivity)).ne sq

/-- A common model for all basis pairs, indexed by the natural numbers. -/
theorem exists_coordinate_cells : ∃ C : MeasureLattice (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.assign (vectorSpan (basisVector l))).step c ∧ C.cell {x | c ≤ -x l} = (X.assign (hyperplane p m l)).step c :=
  (X.laws.toBlockLaws.orthogonalPairs 1).exists_joint_cells.imp fun _ h => h.1
def jointCells : MeasureLattice (ℕ → ℝ) (Ω.Sub Unit) := X.exists_coordinate_cells.choose
def _root_.RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid.weightedCoordinate (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem cell_coordinate (l : ℕ) (c : ℝ) : X.jointCells.cell {x | c ≤ x l} = (X.assign (vectorSpan (basisVector l))).step c :=
  (X.exists_coordinate_cells.choose_spec l c).1
private theorem cell_neg_coordinate (l : ℕ) (c : ℝ) : X.jointCells.cell {x | c ≤ -x l} = (X.assign (hyperplane p m l)).step c :=
  (X.exists_coordinate_cells.choose_spec l c).2
private theorem weightedCoordinate_zero : weightedCoordinate 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem weightedCoordinate_single (a : ℕ) : weightedCoordinate (Finsupp.single a 1) = fun x => x a := by
  funext x
  simp [weightedCoordinate]
private theorem weightedCoordinate_add (k k' : ℕ →₀ ℤ) : weightedCoordinate (k + k') = weightedCoordinate k + weightedCoordinate k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) (by simp [add_mul])
private theorem weightedCoordinate_zsmul (c : ℤ) (k : ℕ →₀ ℤ) : weightedCoordinate (c • k) = fun x => c * weightedCoordinate k x := by
  funext x
  rw [weightedCoordinate, Finsupp.sum_smul_index' (by simp), weightedCoordinate, Finsupp.mul_sum]
  simp [mul_assoc]
private theorem weightedCoordinate_neg (k : ℕ →₀ ℤ) : weightedCoordinate (-k) = -weightedCoordinate k := by
  funext x
  simpa using congrFun (weightedCoordinate_zsmul (-1) k) x
theorem integrable_weightedCoordinate (k : ℕ →₀ ℤ) : SquareIntegrableCoordinate X.jointCells (weightedCoordinate k) :=
  ⟨Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _, memLp_finsetSum _ fun l _ =>
    (CellConstruction.memLp_of_cell_eq_step X.jointCells (measurable_pi_apply l) (X.cell_coordinate l)).const_mul _⟩
def weightPair (k : ℕ →₀ ℤ) : OppositePair Ω := coordinatePair (X.integrable_weightedCoordinate k)
def singlePair (a : ℕ) : OppositePair Ω := X.weightPair (Finsupp.single a 1)
private theorem weightPair_eq {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : weightedCoordinate k = f) (hf : SquareIntegrableCoordinate X.jointCells f) : X.weightPair k = coordinatePair hf := by
  subst e
  rfl
private theorem singlePair_eq_complement (a : ℕ) :
    X.singlePair a = X.complementaryPair (Submodule.fg_span_singleton (basisVector a)) (BlockSupport.hyperplane_containsTail a) (BlockSupport.isCompl_of_coord_one (by simp [basisVector])) :=
  (X.weightPair_eq (weightedCoordinate_single a) (weightedCoordinate_single a ▸ X.integrable_weightedCoordinate _)).trans (coordinatePair_eq _ (X.cell_coordinate a) (X.cell_neg_coordinate a))
private theorem weightPair_add (k k' : ℕ →₀ ℤ) :
    (X.weightPair (k + k')).up = (X.weightPair k).up ⊞₂ (X.weightPair k').up ∧ (X.weightPair (k + k')).down = (X.weightPair k).down ⊞₂ (X.weightPair k').down := by
  rw [X.weightPair_eq (weightedCoordinate_add k k') ((X.integrable_weightedCoordinate k).add (X.integrable_weightedCoordinate k'))]
  have e := (X.integrable_weightedCoordinate k).mem.toLp_add (X.integrable_weightedCoordinate k').mem
  exact ⟨(congrArg X.jointCells.levelFiltration e).trans (X.jointCells.levelFiltration_add _ _),
    (congrArg (fun f => X.jointCells.levelFiltration (-f)) e).trans ((congrArg X.jointCells.levelFiltration (neg_add _ _)).trans (X.jointCells.levelFiltration_add _ _))⟩
private theorem weightPair_zero : (X.weightPair 0).up = 0 ∧ (X.weightPair 0).down = 0 := by
  rw [X.weightPair_eq weightedCoordinate_zero ⟨measurable_zero, .zero⟩]
  exact ⟨X.jointCells.levelFiltration_zero, (congrArg X.jointCells.levelFiltration neg_zero).trans X.jointCells.levelFiltration_zero⟩
theorem singlePair_up (a : ℕ) : (X.singlePair a).up = X.assign (vectorSpan (basisVector a)) := congrArg OppositePair.up (X.singlePair_eq_complement a)
theorem singlePair_down (a : ℕ) : (X.singlePair a).down = X.assign (hyperplane p m a) := congrArg OppositePair.down (X.singlePair_eq_complement a)
private theorem weightPair_indicator (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.weightPair k).up = X.assign (BlockSupport.supported p m s) ∧ (X.weightPair k).down = X.assign (BlockSupport.supported p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext (by simpa using hk)
    simpa [BlockSupport.supported, X.laws.bot, X.laws.top] using X.weightPair_zero
  | insert a s ha ih =>
    have split : k = Finsupp.single a 1 + k.erase a := by
      rw [← show k a = 1 by simp [hk], Finsupp.single_add_erase]
    obtain ⟨up, down⟩ := ih (k := k.erase a) fun l => by
      rcases eq_or_ne l a with rfl | ne
      · simp [ha]
      · simp [hk, ne]
    have sub : ({a} : Set ℕ) ⊆ (s : Set ℕ)ᶜ := by simpa using ha
    rw [split, (X.weightPair_add _ _).1, (X.weightPair_add _ _).2, up, down, ← singlePair, singlePair_up, singlePair_down, vectorSpan, BlockSupport.span_eq_supported, BlockSupport.hyperplane_eq_supported,
      Finset.coe_insert, Set.insert_eq, Set.compl_union]
    constructor
    · rw [BlockSupport.supported, BlockSupport.supported, BlockSupport.supported, Finsupp.supported_union]
      exact X.laws.toBlockLaws.box_disjoint (.inl (by simpa using BlockSupport.finite_support_fg {a})) (.inl (BlockSupport.finite_support_fg s))
        (Finsupp.disjoint_supported_supported (Set.subset_compl_iff_disjoint_right.1 sub))
    · rw [BlockSupport.supported, BlockSupport.supported, BlockSupport.supported, Finsupp.supported_inter]
      exact X.laws.toBlockLaws.sum_of_codisjoint (.inr (BlockSupport.cofinite_support_containsTail (by simp))) (.inr (BlockSupport.cofinite_support_containsTail (by simp)))
        ((BlockSupport.isCompl_supported {a}).symm.codisjoint.mono_right (Finsupp.supported_mono sub))
theorem weightPair_zero_one (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.weightPair k).up = X.assign (weightSpace p m k 1) ∧ (X.weightPair k).down = X.assign (weightSpace p m k 0) := by
  have one : {l | k l = 1} = (s : Set ℕ) := by
    ext l
    simp [hk]
  have zero : {l | k l = 0} = (s : Set ℕ)ᶜ := by
    ext l
    simp [hk]
  rw [weightSpace, weightSpace, one, zero]
  exact X.weightPair_indicator s hk
theorem linePair_zero : X.laws.toBlockLaws.perturbedPair 0 = X.singlePair 0 := OppositePair.ext (by simp [singlePair_up, BlockLaws.perturbedPair, vectorSpan]) (X.singlePair_down 0).symm
theorem weightPair_neg (k : ℕ →₀ ℤ) : X.weightPair (-k) = (X.weightPair k).swap := by
  rw [X.weightPair_eq (weightedCoordinate_neg k) ⟨(X.integrable_weightedCoordinate k).measurable.neg, (X.integrable_weightedCoordinate k).mem.neg⟩]
  have e := (X.integrable_weightedCoordinate k).mem.toLp_neg
  exact OppositePair.ext (congrArg X.jointCells.levelFiltration e) ((congrArg (fun f => X.jointCells.levelFiltration (-f)) e).trans (congrArg X.jointCells.levelFiltration (neg_neg _)))
theorem weightPair_cancels (k k' : ℕ →₀ ℤ) : (X.weightPair k).CancelsOnSteps (X.weightPair k').up ∧ (X.weightPair k).CancelsOnSteps (X.weightPair k').down :=
  ⟨X.jointCells.cancels_levelFiltration _ _, X.jointCells.cancels_levelFiltration _ _⟩
private theorem weightPair_nonzeroLevel (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((BlockSupport.supported p m {l | k l = c}).FG ∧ ContainsTail (BlockSupport.supported p m {l | k l = c}ᶜ)) ∧
    (X.weightPair (BlockSupport.nonzeroLevel k c)).up = X.assign (BlockSupport.supported p m {l | k l = c}) ∧
      (X.weightPair (BlockSupport.nonzeroLevel k c)).down = X.assign (BlockSupport.supported p m {l | k l = c}ᶜ) := by
  have e : {l | k l = c} = (k.support.filter (k · = c) : Set ℕ) := by
    ext l
    simpa using fun h => h ▸ hc
  have mem : ∀ l, l ∈ k.support.filter (k · = c) ↔ k l = c := fun l => (Set.ext_iff.1 e l).symm
  rw [e]
  exact ⟨⟨BlockSupport.finite_support_fg _, BlockSupport.cofinite_support_containsTail (by rw [compl_compl]; exact Finset.finite_toSet _)⟩,
    X.weightPair_indicator _ fun l => by simp only [BlockSupport.nonzeroLevel_apply k hc, mem]⟩
/-- The weights that cancel on the steps of z form an additive subgroup. -/
private def cancellingWeights (z : Ω.UnitFiltration) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.weightPair k).CancelsOnSteps z}
  zero_mem' := by
    change LatticeFiltration.CancelsOnSteps _ _ z
    rw [X.weightPair_zero.1, X.weightPair_zero.2]
    exact fun a => by simp [LatticeFiltration.CancelsOnIndicator]
  add_mem' {k k'} h h' := by
    change LatticeFiltration.CancelsOnSteps _ _ z
    rw [(X.weightPair_add k k').1, (X.weightPair_add k k').2]
    exact (X.weightPair k').opposite.cancels_on_box_pair (X.weightPair k).opposite (X.weightPair_cancels k' k).1 (X.weightPair_cancels k' k).2 h' h
  neg_mem' {k} h := by
    change (X.weightPair (-k)).CancelsOnSteps z
    rw [weightPair_neg]
    exact LatticeFiltration.CancelsOnSteps.symm h
theorem cancels_of_graded {k : ℕ →₀ ℤ} {N : BlockSubmodule p m} (h : Admissible N) (e : GradedBy k N) : (X.weightPair k).CancelsOnSteps (X.assign N) := by
  have mem : ∑ c ∈ k.frange, c • BlockSupport.nonzeroLevel k c ∈ X.cancellingWeights (X.assign N) := sum_mem fun c hc => zsmul_mem (by
    obtain ⟨⟨fg, cof⟩, up, down⟩ := X.weightPair_nonzeroLevel k (Finsupp.mem_frange.1 hc).1
    change LatticeFiltration.CancelsOnSteps _ _ _
    rw [up, down]
    exact X.cancels_of_split fg cof (BlockSupport.isCompl_supported _) h (BlockSupport.split_at_level e c)) c
  rwa [BlockSupport.sum_nonzeroLevel k subset_rfl] at mem
theorem commutesWith_weightPair (k k' : ℕ →₀ ℤ) (f : ℝ → PrimeFieldClosure p) : (X.weightPair k).CommutesWith ((X.weightPair k').spectralEval f) :=
  OppositePair.commutesWith_spectralEval (X.weightPair_cancels k k').1 (X.weightPair_cancels k k').2 f
/-- Record both ends of a transport. Closure under addition is componentwise. -/
private def transportedWeights (g : BlockFrame p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.transport g (X.weightPair q.1) = X.weightPair q.2}
  zero_mem' := OppositePair.ext ((congrArg (X.act.act g) X.weightPair_zero.1).trans ((X.act.act_zero g).trans X.weightPair_zero.1.symm))
    ((congrArg (X.act.act g) X.weightPair_zero.2).trans ((X.act.act_zero g).trans X.weightPair_zero.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.transport g N = N' → X.act.act g N.up = N'.up := congrArg OppositePair.up
    have down : ∀ {N N'}, X.transport g N = N' → X.act.act g N.down = N'.down := congrArg OppositePair.down
    refine OppositePair.ext ?_ ?_
    · change X.act.act g (X.weightPair (q.1 + q'.1)).up = (X.weightPair (q.2 + q'.2)).up
      rw [(X.weightPair_add _ _).1, (X.weightPair_add _ _).1, X.act.act_box, up h, up h']
    · change X.act.act g (X.weightPair (q.1 + q'.1)).down = (X.weightPair (q.2 + q'.2)).down
      rw [(X.weightPair_add _ _).2, (X.weightPair_add _ _).2, X.act.act_box, down h, down h']
  neg_mem' {q} h := by
    change X.transport g (X.weightPair (-q.1)) = X.weightPair (-q.2)
    rw [weightPair_neg, weightPair_neg]
    exact congrArg OppositePair.swap h
private theorem nonzeroLevel_mem {g : BlockFrame p m} {k k' : ℕ →₀ ℤ} (h : CarriesWeights g k k') (c : ℤ) :
    (BlockSupport.nonzeroLevel k c, BlockSupport.nonzeroLevel k' c) ∈ X.transportedWeights g := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [BlockSupport.nonzeroLevel_zero, BlockSupport.nonzeroLevel_zero]
    exact zero_mem _
  obtain ⟨⟨fg, cof⟩, up, down⟩ := X.weightPair_nonzeroLevel k hc
  obtain ⟨-, up', down'⟩ := X.weightPair_nonzeroLevel k' hc
  have off : BlockFrame.image g (BlockSupport.supported p m {l | k l = c}ᶜ) = BlockSupport.supported p m {l | k' l = c}ᶜ := by
    rw [BlockSupport.supported_complement, BlockSupport.supported_complement, BlockFrame.image, Submodule.map_iSup]
    exact iSup_congr fun c' => h c'
  refine OppositePair.ext ?_ ?_
  · change X.act.act g (X.weightPair (BlockSupport.nonzeroLevel k c)).up = (X.weightPair (BlockSupport.nonzeroLevel k' c)).up
    rw [up, up', X.equivariant g _ (.inl fg)]
    exact congrArg X.assign (h c)
  · change X.act.act g (X.weightPair (BlockSupport.nonzeroLevel k c)).down = (X.weightPair (BlockSupport.nonzeroLevel k' c)).down
    rw [down, down', X.equivariant g _ (.inr cof), off]
theorem transport_weightPair {g : BlockFrame p m} {k k' : ℕ →₀ ℤ} (h : CarriesWeights g k k') : X.transport g (X.weightPair k) = X.weightPair k' := by
  have mem : ∑ c ∈ k.frange ∪ k'.frange, c • (BlockSupport.nonzeroLevel k c, BlockSupport.nonzeroLevel k' c) ∈ X.transportedWeights g :=
    sum_mem fun c _ => zsmul_mem (X.nonzeroLevel_mem h c) c
  have e : ∑ c ∈ k.frange ∪ k'.frange, c • (BlockSupport.nonzeroLevel k c, BlockSupport.nonzeroLevel k' c) = (k, k') :=
    Prod.ext (Prod.fst_sum.trans (BlockSupport.sum_nonzeroLevel k Finset.subset_union_left))
      (Prod.snd_sum.trans (BlockSupport.sum_nonzeroLevel k' Finset.subset_union_right))
  rwa [e] at mem
theorem transport_linePair {g : BlockFrame p m} (h : BlockFrame.image g (hyperplane p m 0) = hyperplane p m 0) {u : BlockVector p m} (hu : g.1 (basisVector 0) = basisVector 0 + u.erase 0)
    (v : BlockVector p m) : X.transport g (X.laws.toBlockLaws.perturbedPair v) = X.laws.toBlockLaws.perturbedPair (u + g.1 (v.erase 0)) := by
  have off : g.1 (v.erase 0) 0 = 0 :=
    mem_standardHyperplane.1 (h.le (Submodule.mem_map_of_mem (mem_standardHyperplane.2 Finsupp.erase_same)))
  have e : g.1 (basisVector 0 + v.erase 0) = basisVector 0 + (u + g.1 (v.erase 0)).erase 0 := by
    rw [map_add, hu, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 _) (by simpa using off), add_assoc]
  refine OppositePair.ext ?_ ?_
  · refine (X.equivariant g _ (.inl (Submodule.fg_span_singleton _))).trans (congrArg X.assign ?_)
    rw [BlockFrame.image, Submodule.map_span, Set.image_singleton]
    exact congrArg vectorSpan e
  · exact (X.equivariant g _ (.inr (BlockSupport.hyperplane_containsTail 0))).trans (congrArg X.assign h)
theorem line_cancels (v : BlockVector p m) {N : BlockSubmodule p m} (h : Admissible N) (hN : N ≤ hyperplane p m 0) : (X.laws.toBlockLaws.perturbedPair v).CancelsOnSteps (X.assign N) :=
  X.laws.toBlockLaws.cancels_of_le (Submodule.fg_span_singleton _) (BlockSupport.hyperplane_containsTail 0) (BlockSupport.isCompl_of_coord_one (by simp [basisVector])) h (.inr hN)

variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.UnitFiltration}
theorem periodic_add (h : UniformPeriodicBound (X.weightPair k) p y) (h' : UniformPeriodicBound (X.weightPair k') p y) : UniformPeriodicBound (X.weightPair (k + k')) p y := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.weightPair_eq (weightedCoordinate_add k k') ((X.integrable_weightedCoordinate k).add (X.integrable_weightedCoordinate k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i => periodicBound_add _ _ (hD.1 i) (hD.2 i)⟩
theorem periodic_neg (h : UniformPeriodicBound (X.weightPair k) p y) : UniformPeriodicBound (X.weightPair (-k)) p y := X.weightPair_neg k ▸ h.swap
theorem torus_add_error (h : UniformPeriodicBound (X.weightPair k) p y) (h' : UniformPeriodicBound (X.weightPair k') p y) (t : ι → (PrimeFieldClosure p)ˣ) :
    UniformStepError p (fun D i => unitAction ((X.weightPair (k + k')).torus p D (t i)) • y D i)
      fun D i => unitAction ((X.weightPair k).torus p D (t i) * (X.weightPair k').torus p D (t i)) • y D i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.weightPair_eq (weightedCoordinate_add k k') ((X.integrable_weightedCoordinate k).add (X.integrable_weightedCoordinate k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i =>
    torus_add_stepError _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem periodic_of_prime_pow_mul {y : Ω.UnitFiltration} (e : ℕ) (h : UniformPeriodicBound (X.weightPair ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    UniformPeriodicBound (X.weightPair k) p fun _ (_ : Unit) => y := by
  have hscale : weightedCoordinate ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * weightedCoordinate k x := by
    rw [weightedCoordinate_zsmul]
    norm_cast
  rw [X.weightPair_eq hscale ((X.integrable_weightedCoordinate k).mul _)] at h
  obtain ⟨c, h⟩ := h
  obtain ⟨D₀, h⟩ := eventually_atTop.1 h
  refine ⟨c * (p : ℝ) ^ e, (eventually_ge_atTop (D₀ + e)).mono fun D hD i => ?_⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hD)
  exact periodicBound_refine _ (Fact.out : p.Prime).ne_zero e (h D (le_of_add_le_add_right hD) i)
end WeightedFrame

end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
end
