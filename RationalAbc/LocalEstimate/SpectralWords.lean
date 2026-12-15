import RationalAbc.LocalEstimate.LetterLabels
import RationalAbc.LocalEstimate.WeightChanges

/-!
# A sufficient condition for a word to respect a spectral action

Archive P.M80329. Require the automorphism of subspaces to commute with
the actions of N.spectralEval f for all f and a fixed pair N. A shear at a
preserves a weight k if its direction off a is supported in weight k(a).
The torus for singlePair a commutes with the tests for weightPair k, so
the letter respects them too. Products retain this property.

The last calculation inserts a second letter after every letter in a word.
Where the selector s vanishes all new labels are zero. Elsewhere their
combined effect is the action of one shear between two nonzero coordinates.
The proof uses that the two coordinates are distinct and that neither
is coordinate zero.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open MetricCone BlockSubmodule ValuedSpace BlockLaws

section CommutesWith
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

def RespectsSpectralAction (N : OppositePair M) (e : valuePreservingAutos (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.mapEnd (N.spectralEval f)) = (e.1 S).mapEnd (N.spectralEval f)

namespace RespectsSpectralAction
variable {N : OppositePair M} {e e' : valuePreservingAutos (M.Sub Unit)}
theorem one : RespectsSpectralAction N 1 := fun _ _ => rfl
theorem mul (h : RespectsSpectralAction N e) (h' : RespectsSpectralAction N e') : RespectsSpectralAction N (e * e') := fun f S => by
  change e.1 (e'.1 _) = (e.1 (e'.1 S)).mapEnd _
  rw [h', h]
theorem prod {l : List (valuePreservingAutos (M.Sub Unit))} (h : ∀ e ∈ l, RespectsSpectralAction N e) : RespectsSpectralAction N l.prod :=
  List.prod_induction _ (fun _ _ => mul) one h
theorem of_unit {u : (SpectralOperator M)ˣ} (h : N.CommutesWith u.1) : RespectsSpectralAction N (unitAction u) := fun f S => by
  change (S.mapEnd _).mapEnd u.1 = (S.mapEnd u.1).mapEnd _
  rw [← SubmoduleModel.Sub.mapEnd_mul, ← SubmoduleModel.Sub.mapEnd_mul, (h f).eq]
theorem mapsSteps (h : RespectsSpectralAction N e) {f : ℝ → K} {x y : M.UnitFiltration} {c : ℝ} (s : MapsSteps (N.spectralEval f) x y c) :
    MapsSteps (N.spectralEval f) (e • x) (e • y) c := fun a => by
  rw [valuePreservingAutos.step_smul, valuePreservingAutos.step_smul, ← h]
  exact e.1.monotone (s a)
theorem commute_torus (h : RespectsSpectralAction N e) (p D : ℕ) (t : Kˣ) : e * unitAction (N.torus p D t) = unitAction (N.torus p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end RespectsSpectralAction

theorem UniformPeriodicBound.smul_of_commuting {N : OppositePair M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.UnitFiltration} (h : UniformPeriodicBound N p y) {e : ℕ → ι → valuePreservingAutos (M.Sub Unit)}
    (he : ∀ D i, RespectsSpectralAction N (e D i)) : UniformPeriodicBound N p fun D i => e D i • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD i f hf hp => (he D i).mapsSteps (hD i f hf hp)⟩
end CommutesWith

section CoordinateShears
variable {p m : ℕ}
theorem shear_preserves_of_support {k : ℕ →₀ ℤ} {a : ℕ} {u : BlockVector p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    CarriesWeights (BlockFrame.shear a u) k k := shear_preserves_weights (mem_weightSpace_iff.2 fun l hl => by
  by_cases hla : l = a
  · rw [hla, Finsupp.erase_same]
  · rw [Finsupp.erase_ne hla]
    exact not_not.1 fun hu => hl (h l hla hu))
theorem shear_exchange {a : ℕ} (ha : a ≠ 0) {w : BlockVector p m} (hw : w 0 = 0) (u : BlockVector p m) :
    BlockFrame.shear a w * BlockFrame.shear 0 u = BlockFrame.shear 0 (u + u a • w.erase a) * BlockFrame.shear a w := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change (BlockFrame.shear a w).1 ((BlockFrame.shear 0 u).1 v) = (BlockFrame.shear 0 (u + u a • w.erase a)).1 ((BlockFrame.shear a w).1 v)
  have h0 : (w.erase a) 0 = 0 := by rw [Finsupp.erase_ne ha.symm, hw]
  have h1 : (u a • w.erase a).erase 0 = u a • w.erase a :=
    Finsupp.erase_of_notMem_support (by simp [h0])
  simp only [BlockFrame.shear_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_ne ha, h0, Finsupp.erase_add, h1,
    smul_eq_mul, mul_zero, add_zero, add_smul, smul_add, mul_smul]
  abel
theorem line_admissible (v : BlockVector p m) : Admissible (vectorSpan v) := Or.inl (Submodule.fg_span_singleton v)
theorem basisLine_graded (k : ℕ →₀ ℤ) (a : ℕ) : GradedBy k (vectorSpan (basisVector a : BlockVector p m)) :=
  gradedBy_of_le_weightSpace (c := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (Finsupp.single_mem_supported _ _ rfl))
end CoordinateShears

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} {ops : FrameOperations Ω} (X : WeightedFrame m Ω κ ops) {ι : Type}

namespace WeightedFrame
theorem respects_of_transport_eq {g : BlockFrame p m} {N : OppositePair Ω} (h : X.transport g N = N) : RespectsSpectralAction N (X.actionHom g) := fun f S => by
  change (X.act.hom g).app Unit _ = ((X.act.hom g).app Unit S).mapEnd _
  rw [app_mapEnd, N.map_spectralEval (X.act.preservesLength g)]
  exact congrArg (fun N' : OppositePair Ω => SubmoduleModel.Sub.mapEnd (N'.spectralEval f) _) h
theorem letter_respects {k : ℕ →₀ ℤ} {a : ℕ} {u : BlockVector p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) (D : ℕ) (t : PrimeFieldClosure p) :
    RespectsSpectralAction (X.weightPair k) (X.project.letterAt a u D t) := by
  simp only [X.letter_formula]
  split_ifs with ht
  · exact RespectsSpectralAction.one
  · have hc : (X.weightPair k).CommutesWith ((X.singlePair a).torus p D (Units.mk0 t ht)).1 := X.commutesWith_weightPair _ _ _
    exact ((RespectsSpectralAction.of_unit hc.units_inv).mul (X.respects_of_transport_eq (X.transport_weightPair (shear_preserves_of_support h)))).mul (RespectsSpectralAction.of_unit hc)
theorem word_respects {k : ℕ →₀ ℤ} {𝔴 : BlockWord p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0) (D : ℕ) (i : ι) :
    RespectsSpectralAction (X.weightPair k) (X.project.familyAction 𝔴 D i) := by
  refine RespectsSpectralAction.prod fun e he => ?_
  simp only [FrameSystem.atIndex, List.map_map, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.letter_respects (h x hx) D _
theorem torus_fixed_basis (k : ℕ →₀ ℤ) (a D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    unitAction ((X.weightPair k).torus p D t) • X.assign (vectorSpan (basisVector a)) = X.assign (vectorSpan (basisVector a)) :=
  unitAction_eq_of_stable fun c => OppositePair.spectralEval_stable (X.cancels_of_graded (line_admissible _) (basisLine_graded k a) c) _

theorem familyAction_cons (x : BlockVector p m × (ι → PrimeFieldClosure p)) (𝔴 : BlockWord p m ι) (D : ℕ) (i : ι) :
    X.project.familyAction (x :: 𝔴) D i = X.project.letterAt 0 x.1 D (x.2 i) * X.project.familyAction 𝔴 D i := by simp [FrameSystem.familyAction, FrameSystem.wordAction, FrameSystem.atIndex]
theorem familyAction_nil (D : ℕ) (i : ι) : X.project.familyAction ([] : BlockWord p m ι) D i = 1 := rfl
theorem familyOrbit_eq (𝔴 : BlockWord p m ι) (D : ℕ) (i : ι) : X.project.familyOrbit 𝔴 D i = X.project.familyAction 𝔴 D i • X.assign (vectorSpan (basisVector 0)) := rfl
theorem familyOrbit_cons (x : BlockVector p m × (ι → PrimeFieldClosure p)) (𝔴 : BlockWord p m ι) (D : ℕ) (i : ι) :
    X.project.familyOrbit (x :: 𝔴) D i = X.project.letterAt 0 x.1 D (x.2 i) • X.project.familyOrbit 𝔴 D i := by rw [familyOrbit_eq, familyAction_cons, mul_smul, familyOrbit_eq]
theorem familyAction_scale (𝔴 : BlockWord p m ι) (r : ι → (PrimeFieldClosure p)ˣ) (D : ℕ) (i : ι) :
    unitAction ((X.singlePair 0).torus p D (r i))⁻¹ * X.project.familyAction 𝔴 D i * unitAction ((X.singlePair 0).torus p D (r i)) =
      X.project.familyAction (𝔴.map fun x => (x.1, (fun i => (r i : PrimeFieldClosure p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [familyAction_nil]
  | cons x 𝔴 ih =>
    rw [List.map_cons, familyAction_cons, familyAction_cons, ← ih]
    simp only [Pi.mul_apply]
    rw [← X.torus_letter, map_inv]
    group
theorem shear_letter_exchange {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : BlockVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.actionHom (BlockFrame.shear a (basisVector b)) * X.project.letterAt 0 u D t = X.project.letterAt 0 (u + u a • basisVector b) D t * X.actionHom (BlockFrame.shear a (basisVector b)) := by
  simp only [X.letter_formula]
  split_ifs with ht
  · rw [mul_one, one_mul]
  have hc : RespectsSpectralAction (X.singlePair 0) (X.actionHom (BlockFrame.shear a (basisVector b))) := X.respects_of_transport_eq (X.transport_weightPair (shear_preserves_of_support fun l _ hl => by
    obtain rfl : l = b := by
      by_contra h
      exact hl (Finsupp.single_eq_of_ne h)
    rw [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb]))
  have h₁ : Commute (X.actionHom (BlockFrame.shear a (basisVector b))) (unitAction ((X.singlePair 0).torus p D (Units.mk0 t ht))) := hc.commute_torus p D _
  have h₂ := congrArg X.actionHom (shear_exchange ha (w := basisVector b) (Finsupp.single_eq_of_ne hb.symm) u)
  rw [map_mul, map_mul, Finsupp.erase_single_ne hab] at h₂
  rw [map_inv, ← mul_assoc, ← mul_assoc, h₁.inv_right.eq, mul_assoc _ (X.actionHom _) (X.actionHom _), h₂, mul_assoc, mul_assoc,
    h₁.eq]
  simp only [mul_assoc]
open Classical in
theorem conditional_shear_orbit {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) (𝔴 : BlockWord p m ι) (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.actionHom (BlockFrame.shear a (basisVector b))) • X.project.familyOrbit 𝔴 D i =
      X.project.familyOrbit (𝔴.flatMap fun x => [x, (x.1 a • basisVector b, (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, empty_orbit]
    split_ifs
    · exact one_smul _ _
    · rw [X.action_assign _ (line_admissible _), frameImage_span, BlockFrame.shear_apply, Finsupp.single_eq_of_ne ha, zero_smul, add_zero]
  | cons x 𝔴 ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, familyOrbit_cons, familyOrbit_cons, familyOrbit_cons, ← ih]
    by_cases hs : s i = 0
    · simp [hs, FrameSystem.letterAt_zero]
    · simp only [hs, ite_false, Pi.mul_apply, one_mul, ← mul_smul]
      rw [X.shear_letter_exchange ha hb hab, X.letter_add, mul_assoc]
end WeightedFrame

end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
end
