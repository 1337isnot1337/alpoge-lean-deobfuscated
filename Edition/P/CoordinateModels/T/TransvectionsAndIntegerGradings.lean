/- Reading edition
Defines levelSet, transvectionElem, and twistedBlock, building X.gradingOf k via
MeasureLattice X.C with additivity, negation, cancellation, and mapsLevels equivariance.
Proves stable_torus_add and PrimeEventualFamily lemmas for +, -, and p^e scaling.
-/

module

public import P.CoordinateModels.A.AffineLineGradingsAndWittExpansions
public import P.CoordinateModels.P.PrimeFiltrationFamilyCalculus
import P.CoordinateModels.M.ModularEmbeddingConsequences
import P.CoordinateModels.C.CoordinateSupportedSubmodules
import P.Auxiliary.S.SquareIntegrableFiltrationRealization

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates

section Modules
variable {p m : ℕ}
abbrev spanSingleton (v : LevelVector p m) : Condition p m := Submodule.span _ {v}
def levelSet (p m : ℕ) (k : ℕ →₀ ℤ) (c : ℤ) : Condition p m := Finsupp.supported _ _ {l | k l = c}
def mapsLevels (g : LinearGroup p m) (k k' : ℕ →₀ ℤ) : Prop := ∀ c, modularAction g (levelSet p m k c) = levelSet p m k' c
def SplitsByLevel (k : ℕ →₀ ℤ) (N : Condition p m) : Prop := N = ⨆ c, N ⊓ levelSet p m k c
def transvection2 (a : ℕ) (u : LevelVector p m) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m :=
  LinearMap.id + (Finsupp.lapply a).smulRight (u.erase a)
theorem transvection_apply2 (a : ℕ) (u v : LevelVector p m) : transvection2 a u v = v + v a • u.erase a := rfl
theorem transvection_neg_cancel (a : ℕ) (u v : LevelVector p m) : transvection2 a (-u) (transvection2 a u v) = v := by simp [transvection_apply2]
def transvectionElem (a : ℕ) (u : LevelVector p m) : LinearGroup p m :=
  ⟨{ transvection2 a u with
      invFun := transvection2 a (-u), left_inv := transvection_neg_cancel a u, right_inv := fun v => by simpa using transvection_neg_cancel a (-u) v },
    (eventually_gt_atTop a).mono fun l hl => by
      change transvection2 a u _ = _
      simp [transvection_apply2, Finsupp.single_eq_of_ne hl.ne]⟩
theorem transvectionElem_apply (a : ℕ) (u v : LevelVector p m) : (transvectionElem a u).1 v = v + v a • u.erase a := rfl
theorem transvectionElem_add (a : ℕ) (u u' : LevelVector p m) : transvectionElem a (u + u') = transvectionElem a u * transvectionElem a u' := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change _ = (transvectionElem a u).1 ((transvectionElem a u').1 v)
  simp only [transvectionElem_apply, Finsupp.erase_add, smul_add, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_same,
    _root_.smul_zero, add_zero]
  abel
theorem transvectionElem_zero (a : ℕ) : transvectionElem a (0 : LevelVector p m) = 1 := Subtype.ext (LinearEquiv.ext fun v => by simp [transvectionElem_apply])
theorem mem_hyp_one_iff {a : ℕ} {v : LevelVector p m} : v ∈ hyp (1 : LinearGroup p m) a ↔ v a = 0 := SupportedCoordinates.mem_hyp_iff
def eraseCoordLinearMap (a : ℕ) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m := LinearMap.id - (Finsupp.lsingle a).comp (Finsupp.lapply a)
def twistedBlock (i a b : ℕ) (s : ZMod (p ^ (m + 1))) : Condition p m := spanSingleton (p ^ i • (basisVector a + s • basisVector b)) ⊔ spanSingleton (p ^ (i + 1) • basisVector b)
end Modules

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : EquivariantGaussianEmbedding m Ω κ) {ι : Type}

namespace EquivariantGaussianEmbedding
def a : LinearGroup p m →* ValPreservingAut (Ω.Sub Unit) := groupAut X.act
theorem action_smul_zeta (g : LinearGroup p m) {N : Condition p m} (h : isTame N) : X.a g • X.ζ N = X.ζ (modularAction g N) := X.hEquivariant g N h
def actGrading (g : LinearGroup p m) (N : GradingRep Ω) : GradingRep Ω := N.map (X.act.hom_preserves_rank g)
theorem action_mul_torus (g : LinearGroup p m) (N : GradingRep Ω) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.a g * unitAction2 (N.tor p D t) = unitAction2 ((X.actGrading g N).tor p D t) * X.a g := by
  rw [a, groupAut_mul_unitAction, N.map_tor (X.act.hom_preserves_rank g)]; rfl
theorem stable_actGrading {g : LinearGroup p m} {N : GradingRep Ω} {y : ℕ → ι → Ω.F} (h : PrimeEventualFamily N p y) :
    PrimeEventualFamily (X.actGrading g N) p fun D i => X.a g • y D i :=
  h.imp fun _ hc => hc.mono fun _ hD i => (GradingRep.PrimeFiltrationFamily.map_iff2 (X.act.hom_preserves_rank g)).2 (hD i)

theorem zeta_opposite_of_compl {A A' : Condition p m} (hA : A.FG) (hA' : isCofinite A') (h : IsCompl A A') : Filtration2.IsOpposite (X.ζ A) (X.ζ A') :=
  X.isGaussianEmbedding.toIsModularEmbedding.isOpposite_of_isCompl (.inl hA) (.inr hA') h
def gradingOfIsCompl {A A' : Condition p m} (hA : A.FG) (hA' : isCofinite A') (h : IsCompl A A') : GradingRep Ω := ⟨_, _, X.zeta_opposite_of_compl hA hA' h⟩
theorem complGrading_cancels {A A' N : Condition p m} (hA : A.FG) (hA' : isCofinite A') (h : IsCompl A A') (hN : isTame N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : (X.gradingOfIsCompl hA hA' h).CancelsOnSteps (X.ζ N) := X.isGaussianEmbedding.toIsModularEmbedding.cancelsOnSteps_of_split hA hA' h hN e
theorem zeta_sup_disjoint {N N' : Condition p m} (h : isTame N) (h' : isTame N') (d : Disjoint N N') :
    X.ζ (N ⊔ N') = X.ζ N ⊞₂ X.ζ N' := (X.isGaussianEmbedding.toIsModularEmbedding.zeta_sup_of_disjoint h h' d).symm
private theorem law_eq_of_coord_one {a : ℕ} {v w : LevelVector p m} (hWitness : v a = 1) (hw : w a = 1) :
    (X.ζ (spanSingleton v)).marginalMeasure = (X.ζ (spanSingleton w)).marginalMeasure := by
  have hOpposite := fun {v : LevelVector p m} (h : v a = 1) =>
    X.zeta_opposite_of_compl (Submodule.fg_span_singleton v) (SupportedCoordinates.isCofinite_hyp a) (SupportedCoordinates.is_compl_span_hyp_of_apply_eq_one h)
  rw [(hOpposite hWitness).symm.marginalMeasure, (hOpposite hw).symm.marginalMeasure]
theorem law_eq_basis_zero {a : ℕ} {v : LevelVector p m} (h : v a = 1) : (X.ζ (spanSingleton v)).marginalMeasure = (X.ζ (spanSingleton (basisVector 0))).marginalMeasure := by
  rcases eq_or_ne a 0 with rfl | ne
  · exact X.law_eq_of_coord_one h (by simp)
  · exact (X.law_eq_of_coord_one (w := basisVector 0 + basisVector a) h (by simp [ne])).trans (X.law_eq_of_coord_one (a := 0) (by simp [ne]) (by simp))
theorem law_basis_singleton_zero (c : ℝ) : (X.ζ (spanSingleton (basisVector 0))).marginalMeasure {c} = 0 := by
  have fg : (spanSingleton (basisVector 0 : LevelVector p m)).FG := Submodule.fg_span_singleton _
  refine X.isGaussianEmbedding.marginalMeasure_singleton_eq_zero (.inl fg) (fun h0 => ?_) c
  have len : logRelIndex (spanSingleton (basisVector 0 : LevelVector p m)) ⊥ = (m + 1 : ℕ) := by
    rw [spanSingleton, ← linePoint_full]
    exact logIndex_primitive_line (basis_isPrimitive 1 0) le_rfl
  have sq := X.isGaussianEmbedding.toIsModularEmbedding.normSq_zeta fg
  rw [h0, len, normOf_zero, zero_pow two_ne_zero] at sq
  exact (mul_pos X.isGaussianEmbedding.pos (by positivity)).ne sq

theorem exists_cellDecomposition : ∃ C : MeasureLattice (ℕ → ℝ) (Ω.Sub Unit), ∀ l c,
    C.cell {x | c ≤ x l} = (X.ζ (spanSingleton (basisVector l))).step c ∧ C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.isGaussianEmbedding.toIsModularEmbedding.compatible_line_pairs 1).exists_jointMeasureLattice.imp fun _ h => h.1
def C : MeasureLattice (ℕ → ℝ) (Ω.Sub Unit) := X.exists_cellDecomposition.choose
def _root_.AuxiliaryTheory.CoordinateModels.weightFunctional (k : ℕ →₀ ℤ) (x : ℕ → ℝ) : ℝ := k.sum fun l c => c * x l
private theorem cell_ge_coord (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ x l} = (X.ζ (spanSingleton (basisVector l))).step c :=
  (X.exists_cellDecomposition.choose_spec l c).1
private theorem cell_ge_neg_coord (l : ℕ) (c : ℝ) : X.C.cell {x | c ≤ -x l} = (X.ζ (hyp 1 l)).step c :=
  (X.exists_cellDecomposition.choose_spec l c).2
private theorem weightFunctional_zero : weightFunctional 0 = 0 := funext fun _ => Finsupp.sum_zero_index
private theorem weightFunctional_single (a : ℕ) : weightFunctional (Finsupp.single a 1) = fun x => x a := by
  funext x
  simp [weightFunctional]
private theorem weightFunctional_add (k k' : ℕ →₀ ℤ) : weightFunctional (k + k') = weightFunctional k + weightFunctional k' :=
  funext fun _ => Finsupp.sum_add_index' (by simp) (by simp [add_mul])
private theorem weightFunctional_smul (c : ℤ) (k : ℕ →₀ ℤ) : weightFunctional (c • k) = fun x => c * weightFunctional k x := by
  funext x
  rw [weightFunctional, Finsupp.sum_smul_index' (by simp), weightFunctional, Finsupp.mul_sum]
  simp [mul_assoc]
private theorem weightFunctional_neg (k : ℕ →₀ ℤ) : weightFunctional (-k) = -weightFunctional k := by
  funext x
  simpa using congrFun (weightFunctional_smul (-1) k) x
theorem weightFunctional_admissible (k : ℕ →₀ ℤ) : IsL2Measurable X.C (weightFunctional k) :=
  ⟨Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _, memLp_finsetSum _ fun l _ =>
    (MeasureFiltrations.memLp_two_of_cell_eq_step X.C (measurable_pi_apply l) (X.cell_ge_coord l)).const_mul _⟩
def gradingOf (k : ℕ →₀ ℤ) : GradingRep Ω := ofL2Function (X.weightFunctional_admissible k)
def coordGrading (a : ℕ) : GradingRep Ω := X.gradingOf (Finsupp.single a 1)
private theorem gradingOf_eq {k : ℕ →₀ ℤ} {f : (ℕ → ℝ) → ℝ} (e : weightFunctional k = f) (hf : IsL2Measurable X.C f) : X.gradingOf k = ofL2Function hf := by
  subst e
  rfl
private theorem coordGrading_eq_compl (a : ℕ) :
    X.coordGrading a = X.gradingOfIsCompl (Submodule.fg_span_singleton (basisVector a)) (SupportedCoordinates.isCofinite_hyp a) (SupportedCoordinates.is_compl_span_hyp_of_apply_eq_one (by simp)) :=
  (X.gradingOf_eq (weightFunctional_single a) (weightFunctional_single a ▸ X.weightFunctional_admissible _)).trans (ofL2_eq _ (X.cell_ge_coord a) (X.cell_ge_neg_coord a))
private theorem gradingOf_add (k k' : ℕ →₀ ℤ) :
    (X.gradingOf (k + k')).up = (X.gradingOf k).up ⊞₂ (X.gradingOf k').up ∧ (X.gradingOf (k + k')).down2 = (X.gradingOf k).down2 ⊞₂ (X.gradingOf k').down2 := by
  rw [X.gradingOf_eq (weightFunctional_add k k') ((X.weightFunctional_admissible k).add (X.weightFunctional_admissible k'))]
  have e := (X.weightFunctional_admissible k).mem.toLp_add (X.weightFunctional_admissible k').mem
  exact ⟨(congrArg X.C.level2 e).trans (X.C.filtration_add _ _),
    (congrArg (fun f => X.C.level2 (-f)) e).trans ((congrArg X.C.level2 (neg_add _ _)).trans (X.C.filtration_add _ _))⟩
private theorem gradingOf_zero : (X.gradingOf 0).up = 0 ∧ (X.gradingOf 0).down2 = 0 := by
  rw [X.gradingOf_eq weightFunctional_zero ⟨measurable_zero, .zero⟩]
  exact ⟨X.C.filtration_zero, (congrArg X.C.level2 neg_zero).trans X.C.filtration_zero⟩
theorem coordGrading_up (a : ℕ) : (X.coordGrading a).up = X.ζ (spanSingleton (basisVector a)) := congrArg GradingRep.up (X.coordGrading_eq_compl a)
theorem coordGrading_down (a : ℕ) : (X.coordGrading a).down2 = X.ζ (hyp 1 a) := congrArg GradingRep.down2 (X.coordGrading_eq_compl a)
private theorem gradingOf_indicator_aux (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.gradingOf k).up = X.ζ (SupportedCoordinates.co p m s) ∧ (X.gradingOf k).down2 = X.ζ (SupportedCoordinates.co p m (s : Set ℕ)ᶜ) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := Finsupp.ext (by simpa using hk)
    simpa [SupportedCoordinates.co, X.isGaussianEmbedding.bot, X.isGaussianEmbedding.top] using X.gradingOf_zero
  | insert a s ha ih =>
    have split : k = Finsupp.single a 1 + k.erase a := by
      rw [← show k a = 1 by simp [hk], Finsupp.single_add_erase]
    obtain ⟨up, down2⟩ := ih (k := k.erase a) fun l => by
      rcases eq_or_ne l a with rfl | ne
      · simp [ha]
      · simp [hk, ne]
    have sub : ({a} : Set ℕ) ⊆ (s : Set ℕ)ᶜ := by simpa using ha
    rw [split, (X.gradingOf_add _ _).1, (X.gradingOf_add _ _).2, up, down2, ← coordGrading, coordGrading_up, coordGrading_down, spanSingleton, SupportedCoordinates.span_basis_eq_supported, SupportedCoordinates.hyp_eq_supported_compl,
      Finset.coe_insert, Set.insert_eq, Set.compl_union]
    constructor
    · rw [SupportedCoordinates.co, SupportedCoordinates.co, SupportedCoordinates.co, Finsupp.supported_union]
      exact X.isGaussianEmbedding.toIsModularEmbedding.zeta_sup_of_disjoint (.inl (by simpa using SupportedCoordinates.supported_finset_fg {a})) (.inl (SupportedCoordinates.supported_finset_fg s))
        (Finsupp.disjoint_supported_supported (Set.subset_compl_iff_disjoint_right.1 sub))
    · rw [SupportedCoordinates.co, SupportedCoordinates.co, SupportedCoordinates.co, Finsupp.supported_inter]
      exact X.isGaussianEmbedding.toIsModularEmbedding.zeta_inf_of_codisjoint (.inr (SupportedCoordinates.supported_of_compl_finite (by simp))) (.inr (SupportedCoordinates.supported_of_compl_finite (by simp)))
        ((SupportedCoordinates.is_compl_supported {a}).symm.codisjoint.mono_right (Finsupp.supported_mono sub))
theorem gradingOf_indicator (s : Finset ℕ) {k : ℕ →₀ ℤ} (hk : ∀ l, k l = if l ∈ s then 1 else 0) :
    (X.gradingOf k).up = X.ζ (levelSet p m k 1) ∧ (X.gradingOf k).down2 = X.ζ (levelSet p m k 0) := by
  have one : {l | k l = 1} = (s : Set ℕ) := by
    ext l
    simp [hk]
  have zero : {l | k l = 0} = (s : Set ℕ)ᶜ := by
    ext l
    simp [hk]
  rw [levelSet, levelSet, one, zero]
  exact X.gradingOf_indicator_aux s hk
theorem base_grading_zero : X.affineLineGrading 0 = X.coordGrading 0 := GradingRep.ext (by simp [coordGrading_up, affineLineGrading]) (X.coordGrading_down 0).symm
theorem gradingOf_neg (k : ℕ →₀ ℤ) : X.gradingOf (-k) = (X.gradingOf k).neg2 := by
  rw [X.gradingOf_eq (weightFunctional_neg k) ⟨(X.weightFunctional_admissible k).measurable_fn.neg, (X.weightFunctional_admissible k).mem.neg⟩]
  have e := (X.weightFunctional_admissible k).mem.toLp_neg
  exact GradingRep.ext (congrArg X.C.level2 e) ((congrArg (fun f => X.C.level2 (-f)) e).trans (congrArg X.C.level2 (neg_neg _)))
theorem gradingOf_cancels (k k' : ℕ →₀ ℤ) : (X.gradingOf k).CancelsOnSteps (X.gradingOf k').up ∧ (X.gradingOf k).CancelsOnSteps (X.gradingOf k').down2 :=
  ⟨X.C.filtration_relation _ _, X.C.filtration_relation _ _⟩
private theorem boolIndicator_grading (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) :
    ((SupportedCoordinates.co p m {l | k l = c}).FG ∧ isCofinite (SupportedCoordinates.co p m {l | k l = c}ᶜ)) ∧
    (X.gradingOf (SupportedCoordinates.indicator2 k c)).up = X.ζ (SupportedCoordinates.co p m {l | k l = c}) ∧
      (X.gradingOf (SupportedCoordinates.indicator2 k c)).down2 = X.ζ (SupportedCoordinates.co p m {l | k l = c}ᶜ) := by
  have e : {l | k l = c} = (k.support.filter (k · = c) : Set ℕ) := by
    ext l
    simpa using fun h => h ▸ hc
  have mem : ∀ l, l ∈ k.support.filter (k · = c) ↔ k l = c := fun l => (Set.ext_iff.1 e l).symm
  rw [e]
  exact ⟨⟨SupportedCoordinates.supported_finset_fg _, SupportedCoordinates.supported_of_compl_finite (by rw [compl_compl]; exact Finset.finite_toSet _)⟩,
    X.gradingOf_indicator_aux _ fun l => by simp only [SupportedCoordinates.bool_indicator_apply k hc, mem]⟩
private def cancellingSubgroup (z : Ω.F) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | (X.gradingOf k).CancelsOnSteps z}
  zero_mem' := by
    change Filtration2.CancelsOnSteps _ _ z
    rw [X.gradingOf_zero.1, X.gradingOf_zero.2]
    exact fun a => by simp [Filtration2.IsCellSplit]
  add_mem' {k k'} h h' := by
    change Filtration2.CancelsOnSteps _ _ z
    rw [(X.gradingOf_add k k').1, (X.gradingOf_add k k').2]
    exact (X.gradingOf k').up_down_opposite.cancels_on_steps_box (X.gradingOf k).up_down_opposite (X.gradingOf_cancels k' k).1 (X.gradingOf_cancels k' k).2 h' h
  neg_mem' {k} h := by
    change (X.gradingOf (-k)).CancelsOnSteps z
    rw [gradingOf_neg]
    exact Filtration2.CancelsOnSteps.symm h
theorem gradingOf_cancels_zeta {k : ℕ →₀ ℤ} {N : Condition p m} (h : isTame N) (e : SplitsByLevel k N) : (X.gradingOf k).CancelsOnSteps (X.ζ N) := by
  have mem : ∑ c ∈ k.frange, c • SupportedCoordinates.indicator2 k c ∈ X.cancellingSubgroup (X.ζ N) := sum_mem fun c hc => zsmul_mem (by
    obtain ⟨⟨fg, cof⟩, up, down2⟩ := X.boolIndicator_grading k (Finsupp.mem_frange.1 hc).1
    change Filtration2.CancelsOnSteps _ _ _
    rw [up, down2]
    exact X.complGrading_cancels fg cof (SupportedCoordinates.is_compl_supported _) h (SupportedCoordinates.eq_level_sup_compl e c)) c
  rwa [SupportedCoordinates.sum_smul_indicator_eq_self k subset_rfl] at mem
theorem gradingOf_compatible (k k' : ℕ →₀ ℤ) (f : ℝ → PrimeFieldClosure p) : (X.gradingOf k).commutesWithCalc ((X.gradingOf k').evalCalc f) :=
  GradingRep.commutesWithCalc_of_cancels (X.gradingOf_cancels k k').1 (X.gradingOf_cancels k k').2 f
private def equivariantPairs (g : LinearGroup p m) : AddSubgroup ((ℕ →₀ ℤ) × (ℕ →₀ ℤ)) where
  carrier := {q | X.actGrading g (X.gradingOf q.1) = X.gradingOf q.2}
  zero_mem' := GradingRep.ext ((congrArg (X.act.actOnFiltration g) X.gradingOf_zero.1).trans ((X.act.transfer_zero g).trans X.gradingOf_zero.1.symm))
    ((congrArg (X.act.actOnFiltration g) X.gradingOf_zero.2).trans ((X.act.transfer_zero g).trans X.gradingOf_zero.2.symm))
  add_mem' {q q'} h h' := by
    have up : ∀ {N N'}, X.actGrading g N = N' → X.act.actOnFiltration g N.up = N'.up := congrArg GradingRep.up
    have down2 : ∀ {N N'}, X.actGrading g N = N' → X.act.actOnFiltration g N.down2 = N'.down2 := congrArg GradingRep.down2
    refine GradingRep.ext ?_ ?_
    · change X.act.actOnFiltration g (X.gradingOf (q.1 + q'.1)).up = (X.gradingOf (q.2 + q'.2)).up
      rw [(X.gradingOf_add _ _).1, (X.gradingOf_add _ _).1, X.act.act_add, up h, up h']
    · change X.act.actOnFiltration g (X.gradingOf (q.1 + q'.1)).down2 = (X.gradingOf (q.2 + q'.2)).down2
      rw [(X.gradingOf_add _ _).2, (X.gradingOf_add _ _).2, X.act.act_add, down2 h, down2 h']
  neg_mem' {q} h := by
    change X.actGrading g (X.gradingOf (-q.1)) = X.gradingOf (-q.2)
    rw [gradingOf_neg, gradingOf_neg]
    exact congrArg GradingRep.neg2 h
private theorem boolIndicator_mem_equivariant {g : LinearGroup p m} {k k' : ℕ →₀ ℤ} (h : mapsLevels g k k') (c : ℤ) :
    (SupportedCoordinates.indicator2 k c, SupportedCoordinates.indicator2 k' c) ∈ X.equivariantPairs g := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [SupportedCoordinates.bool_indicator_zero, SupportedCoordinates.bool_indicator_zero]
    exact zero_mem _
  obtain ⟨⟨fg, cof⟩, up, down2⟩ := X.boolIndicator_grading k hc
  obtain ⟨-, up', hOffAux⟩ := X.boolIndicator_grading k' hc
  have off : modularAction g (SupportedCoordinates.co p m {l | k l = c}ᶜ) = SupportedCoordinates.co p m {l | k' l = c}ᶜ := by
    rw [SupportedCoordinates.supported_compl_level_eq_iSup, SupportedCoordinates.supported_compl_level_eq_iSup, modularAction, Submodule.map_iSup]
    exact iSup_congr fun c' => h c'
  refine GradingRep.ext ?_ ?_
  · change X.act.actOnFiltration g (X.gradingOf (SupportedCoordinates.indicator2 k c)).up = (X.gradingOf (SupportedCoordinates.indicator2 k' c)).up
    rw [up, up', X.hEquivariant g _ (.inl fg)]
    exact congrArg X.ζ (h c)
  · change X.act.actOnFiltration g (X.gradingOf (SupportedCoordinates.indicator2 k c)).down2 = (X.gradingOf (SupportedCoordinates.indicator2 k' c)).down2
    rw [down2, hOffAux, X.hEquivariant g _ (.inr cof), off]
theorem actGrading_gradingOf {g : LinearGroup p m} {k k' : ℕ →₀ ℤ} (h : mapsLevels g k k') : X.actGrading g (X.gradingOf k) = X.gradingOf k' := by
  have mem : ∑ c ∈ k.frange ∪ k'.frange, c • (SupportedCoordinates.indicator2 k c, SupportedCoordinates.indicator2 k' c) ∈ X.equivariantPairs g :=
    sum_mem fun c _ => zsmul_mem (X.boolIndicator_mem_equivariant h c) c
  have e : ∑ c ∈ k.frange ∪ k'.frange, c • (SupportedCoordinates.indicator2 k c, SupportedCoordinates.indicator2 k' c) = (k, k') :=
    Prod.ext (Prod.fst_sum.trans (SupportedCoordinates.sum_smul_indicator_eq_self k Finset.subset_union_left))
      (Prod.snd_sum.trans (SupportedCoordinates.sum_smul_indicator_eq_self k' Finset.subset_union_right))
  rwa [e] at mem
theorem actGrading_affineLineGrading {g : LinearGroup p m} (h : modularAction g (hyp 1 0) = hyp 1 0) {u : LevelVector p m} (hu : g.1 (basisVector 0) = basisVector 0 + u.erase 0)
    (v : LevelVector p m) : X.actGrading g (X.affineLineGrading v) = X.affineLineGrading (u + g.1 (v.erase 0)) := by
  have off : g.1 (v.erase 0) 0 = 0 :=
    mem_hyp_one_iff.1 (h.le (Submodule.mem_map_of_mem (mem_hyp_one_iff.2 Finsupp.erase_same)))
  have e : g.1 (basisVector 0 + v.erase 0) = basisVector 0 + (u + g.1 (v.erase 0)).erase 0 := by
    rw [map_add, hu, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 _) (by simpa using off), add_assoc]
  refine GradingRep.ext ?_ ?_
  · refine (X.hEquivariant g _ (.inl (Submodule.fg_span_singleton _))).trans (congrArg X.ζ ?_)
    rw [modularAction, Submodule.map_span, Set.image_singleton]
    exact congrArg spanSingleton e
  · exact (X.hEquivariant g _ (.inr (SupportedCoordinates.isCofinite_hyp 0))).trans (congrArg X.ζ h)
theorem baseGrading_cancels (v : LevelVector p m) {N : Condition p m} (h : isTame N) (hN : N ≤ hyp 1 0) : (X.affineLineGrading v).CancelsOnSteps (X.ζ N) :=
  X.isGaussianEmbedding.toIsModularEmbedding.cancels_of_le_either (Submodule.fg_span_singleton _) (SupportedCoordinates.isCofinite_hyp 0) (SupportedCoordinates.is_compl_span_hyp_of_apply_eq_one (by simp)) h (.inr hN)

variable {X} {k k' : ℕ →₀ ℤ} {y : ℕ → ι → Ω.F}
theorem bounded_add (h : PrimeEventualFamily (X.gradingOf k) p y) (h' : PrimeEventualFamily (X.gradingOf k') p y) : PrimeEventualFamily (X.gradingOf (k + k')) p y := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.gradingOf_eq (weightFunctional_add k k') ((X.weightFunctional_admissible k).add (X.weightFunctional_admissible k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i => add_of_families _ _ (hD.1 i) (hD.2 i)⟩
theorem bounded_neg (h : PrimeEventualFamily (X.gradingOf k) p y) : PrimeEventualFamily (X.gradingOf (-k)) p y := X.gradingOf_neg k ▸ h.neg2
theorem stable_torus_add (h : PrimeEventualFamily (X.gradingOf k) p y) (h' : PrimeEventualFamily (X.gradingOf k') p y) (t : ι → (PrimeFieldClosure p)ˣ) :
    UniformGeometricApprox p (fun D i => unitAction2 ((X.gradingOf (k + k')).tor p D (t i)) • y D i)
      fun D i => unitAction2 ((X.gradingOf k).tor p D (t i) * (X.gradingOf k').tor p D (t i)) • y D i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  rw [X.gradingOf_eq (weightFunctional_add k k') ((X.weightFunctional_admissible k).add (X.weightFunctional_admissible k'))]
  exact ⟨c + c', (h.and h').mono fun D hD i =>
    tor_add_approx _ _ (Fact.out : p.Prime).ne_zero (hD.1 i) (hD.2 i) (t i)⟩
theorem bounded_of_pow_smul {y : Ω.F} (e : ℕ) (h : PrimeEventualFamily (X.gradingOf ((p ^ e : ℤ) • k)) p fun _ (_ : Unit) => y) :
    PrimeEventualFamily (X.gradingOf k) p fun _ (_ : Unit) => y := by
  have hScalePow : weightFunctional ((p ^ e : ℤ) • k) = fun x => (p : ℝ) ^ e * weightFunctional k x := by
    rw [weightFunctional_smul]
    norm_cast
  rw [X.gradingOf_eq hScalePow ((X.weightFunctional_admissible k).mul _)] at h
  obtain ⟨c, h⟩ := h
  obtain ⟨D₀, h⟩ := eventually_atTop.1 h
  refine ⟨c * (p : ℝ) ^ e, (eventually_ge_atTop (D₀ + e)).mono fun D hD i => ?_⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hD)
  exact mul_pow_shift _ (Fact.out : p.Prime).ne_zero e (h D (le_of_add_le_add_right hD) i)
end EquivariantGaussianEmbedding

end AuxiliaryTheory.CoordinateModels
