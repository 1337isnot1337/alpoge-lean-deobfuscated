import RationalAbc.LocalEstimate.WeightProjection
import RationalAbc.LocalEstimate.BasisTori

/-!
# Restricting a periodic estimate to a hyperplane

Archive P.M24690. Say a filtration lies over a family of submodules if every
opposite pair cancelling on the assigned family also cancels on the filtration,
after any length-preserving morphism of models. For an operator the analogous
test asks for spectral commutation.

To remove an axis, use WeightedFrame.extension. It supplies a new
model and an opposite pair whose upper filtration is the assigned axis level.
Cancellation lets us remove that summand from both sides of a step estimate.
For the operator version we also need commutation.

Regularity of B at k means periodic control at k of the constant family
with value X.assign B. For finitely generated regular B, erase coordinate a from k.
Both the projection of B off the axis and its intersection with the
complementary hyperplane are regular at the new weight.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.Coordinates.GaussianGrid
open MetricCone BlockSubmodule ValuedSpace
variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {κ : ℝ} {ops : FrameOperations Ω} (X : WeightedFrame m Ω κ ops) {ι : Type}

namespace WeightedFrame
def Over (𝒩 : Set (BlockSubmodule p m)) (x : Ω.UnitFiltration) : Prop :=
  ∀ (M : ValuedSpace.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : ValuedSpace.PreservesLength Φ) (n : OppositePair M),
    (∀ N ∈ 𝒩, n.CancelsOnSteps (mapHalf h (X.assign N))) → n.CancelsOnSteps (mapHalf h x)
def OperatorOver (𝒩 : Set (BlockSubmodule p m)) (φ : SpectralOperator Ω) : Prop :=
  ∀ (M : ValuedSpace.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : ValuedSpace.PreservesLength Φ) (n : OppositePair M),
    (∀ N ∈ 𝒩, n.CancelsOnSteps (mapHalf h (X.assign N))) → n.CommutesWith (SlotTransport.operators Φ φ)
variable {X} {𝒩 otherFamily : Set (BlockSubmodule p m)} {x y : Ω.UnitFiltration} {φ ψ : SpectralOperator Ω} {c : ℝ}
theorem Over.zeta {N : BlockSubmodule p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.assign N) := fun _ _ _ _ hn => hn N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ l n hn => by
  rw [mapHalf, ValuedSpace.mapUnitFiltration_box]
  exact n.opposite.cancels_box (h M Φ l n hn) (h' M Φ l n hn)
theorem Over.zero : X.Over 𝒩 0 := fun M Φ l n _ => by
  rw [mapHalf, ValuedSpace.mapUnitFiltration_zero, ← MetricCone.zero_scale n.up]
  exact n.opposite.cancels_smul n.opposite.cancels_left 0
theorem Over.of_unitAction {u : (SpectralOperator Ω)ˣ} (hu : X.OperatorOver 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (unitAction u • x) :=
  fun M Φ l n hn => by
    rw [mapHalf_unitAction]
    exact OppositePair.CommutesWith.cancelsOnSteps_unitAction (hu M Φ l n hn) (h M Φ l n hn)
theorem OperatorOver.one : X.OperatorOver 𝒩 1 := fun M Φ l n _ f => by
  rw [map_one]
  exact Commute.one_right _
theorem OperatorOver.mul (h : X.OperatorOver 𝒩 φ) (h' : X.OperatorOver 𝒩 ψ) : X.OperatorOver 𝒩 (φ * ψ) := fun M Φ l n hn => by
  rw [map_mul]
  exact (h M Φ l n hn).mul (h' M Φ l n hn)
theorem OperatorOver.inv {u : (SpectralOperator Ω)ˣ} (h : X.OperatorOver 𝒩 u.1) : X.OperatorOver 𝒩 u⁻¹.1 :=
  fun M Φ l n hn => OppositePair.CommutesWith.units_inv (u := Units.map (SlotTransport.operators Φ).toMonoidHom u) (h M Φ l n hn)
theorem OperatorOver.spectralEval {N : OppositePair Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.down) (f : ℝ → PrimeFieldClosure p) : X.OperatorOver 𝒩 (N.spectralEval f) :=
  fun M Φ l n hn => by
    rw [N.map_spectralEval l]
    exact OppositePair.commutesWith_spectralEval (m := N.map l) (h M Φ l n hn) (h' M Φ l n hn) f
private theorem weightPair_up_add (k k' : ℕ →₀ ℤ) : (X.weightPair (k + k')).up = (X.weightPair k).up ⊞₂ (X.weightPair k').up := by
  have add : weightedCoordinate (k + k') = weightedCoordinate k + weightedCoordinate k' := funext fun v =>
    Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [Int.cast_add, add_mul]
  refine .trans (congrArg X.jointCells.levelFiltration ?_) (X.jointCells.levelFiltration_add _ _)
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_eq add)
private theorem weightPair_up_zero : (X.weightPair 0).up = 0 := by
  refine .trans (congrArg X.jointCells.levelFiltration ?_) X.jointCells.levelFiltration_zero
  have zero : weightedCoordinate 0 = 0 := funext fun v => Finsupp.sum_zero_index
  exact Lp.ext ((MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq zero).trans (Lp.coeFn_zero ℝ 2 X.jointCells.ν).symm))
private theorem weightPair_up_neg (k : ℕ →₀ ℤ) : (X.weightPair (-k)).up = (X.weightPair k).down := by rw [weightPair_neg] <;> rfl
private def weightsOver (X : WeightedFrame m Ω κ ops) (𝒩 : Set (BlockSubmodule p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.weightPair k).up ∧ X.Over 𝒩 (X.weightPair (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, weightPair_up_zero]; exact ⟨.zero, .zero⟩
  add_mem' h h' := by rw [Set.mem_ofPred_eq, neg_add, weightPair_up_add, weightPair_up_add]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem weightPair_over {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → vectorSpan (basisVector l) ∈ 𝒩 ∧ frameHyperplane 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.weightPair k).up ∧ X.Over 𝒩 (X.weightPair k).down := by
  rw [← weightPair_up_neg]
  change k ∈ weightsOver X 𝒩
  rw [← Finsupp.sum_single k]
  refine sum_mem fun l hl => ?_
  obtain ⟨line, off⟩ := h l (Finsupp.mem_support_iff.1 hl)
  rw [← mul_one (k l), ← smul_eq_mul, ← Finsupp.smul_single]
  refine (weightsOver X 𝒩).zsmul_mem ⟨?_, ?_⟩ _
  · exact X.singlePair_up l ▸ Over.zeta line
  · rw [weightPair_up_neg]
    exact X.singlePair_down l ▸ Over.zeta off

/-- The pair cancels for submodules avoiding the axis or containing it, as in AvoidsOrContains. -/
private theorem extend_at_level (X : WeightedFrame m Ω κ ops) (g : BlockFrame p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : ValuedSpace.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : ValuedSpace.PreservesLength Φ) (n : OppositePair M),
      (∀ N ∈ {N | AvoidsOrContains g l N}, n.CancelsOnSteps (mapHalf h (X.assign N))) ∧
      ∀ {N : BlockSubmodule p m} {x : Ω.UnitFiltration}, N.FG → N ≤ frameHyperplane g l → X.Over {N | AvoidsOrContains g l N} x → n.CancelsOnSteps (mapHalf h (x ⊞₂ X.assign N)) ∧
        mapHalf h (x ⊞₂ X.assign (N ⊔ levelSpan (frameVector g l) j)) = mapHalf h (x ⊞₂ X.assign N) ⊞₂ n.up := by
  obtain ⟨M, Φ, h, o, opposite, hcancel⟩ := X.extension g l j hj
  let n : OppositePair M := ⟨mapHalf h (X.assign (levelSpan (frameVector g l) j)), o, opposite⟩
  have off : ∀ N ∈ {N | AvoidsOrContains g l N}, n.CancelsOnSteps (mapHalf h (X.assign N)) := fun N hN => hcancel N (.inr hN)
  refine ⟨M, Φ, h, n, off, fun {N x} hN hN' hx => ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ h n off, ?_⟩⟩
  rw [X.assign_sup (.inl hN) (.inl (fg_levelSpan _ _)) (WeightProjection.disjoint_of_le_hyperplane hN' j)]
  simp only [mapHalf, ValuedSpace.mapUnitFiltration_box]
  exact (n.opposite.box_assoc_right (hx M Φ h n off) (off N (.inl ⟨hN, hN'⟩))).symm
section RemoveLevel
variable {g : BlockFrame p m} {l j : ℕ} (hj : j ≤ m + 1) {N : BlockSubmodule p m} (hN : N.FG) (hN' : N ≤ frameHyperplane g l)
  (hx : X.Over {N | AvoidsOrContains g l N} x) (hy : X.Over {N | AvoidsOrContains g l N} y)
include hj hN hN' hx hy
theorem remove_level_stepError (h : StepError (x ⊞₂ X.assign (N ⊔ levelSpan (frameVector g l) j)) (y ⊞₂ X.assign (N ⊔ levelSpan (frameVector g l) j)) c) :
    StepError (x ⊞₂ X.assign N) (y ⊞₂ X.assign N) c := by
  obtain ⟨M, Φ, preserves, n, -, add⟩ := extend_at_level X g l hj
  rw [← stepError_mapHalf_iff preserves, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (stepError_mapHalf_iff preserves).1 (h.remove_shift n.opposite (add hN hN' hx).1 (add hN hN' hy).1)
theorem remove_level_mapsSteps (hφ : X.OperatorOver {N | AvoidsOrContains g l N} φ)
    (h : MapsSteps φ (x ⊞₂ X.assign (N ⊔ levelSpan (frameVector g l) j)) (y ⊞₂ X.assign (N ⊔ levelSpan (frameVector g l) j)) c) :
    MapsSteps φ (x ⊞₂ X.assign N) (y ⊞₂ X.assign N) c := by
  obtain ⟨M, Φ, preserves, n, off, add⟩ := extend_at_level X g l hj
  unfold mapHalf at add; rw [← SlotTransport.map_steps preserves, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (SlotTransport.map_steps preserves).1
    (h.remove_shift n.opposite (add hN hN' hx).1 (add hN hN' hy).1 (OppositePair.commutesWith_iff_stable_steps.1 (hφ M Φ preserves n off)).2)
end RemoveLevel
theorem remove_levels_stepError (g : BlockFrame p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | AvoidsOrContains g l N} x) (hy : ∀ l ∈ s, X.Over {N | AvoidsOrContains g l N} y)
    (h : StepError (x ⊞₂ X.assign (⨆ l ∈ s, levelSpan (frameVector g l) (j l))) (y ⊞₂ X.assign (⨆ l ∈ s, levelSpan (frameVector g l) (j l))) c) :
    StepError x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.laws.bot] using h
  | insert l s hl ih =>
    have mem := Finset.mem_insert_self l s
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (fun a ha => hj a (Finset.mem_insert_of_mem ha)) (fun a ha => hx a (Finset.mem_insert_of_mem ha))
      (fun a ha => hy a (Finset.mem_insert_of_mem ha)) (remove_level_stepError (hj l mem) ?_ ?_ (hx l mem) (hy l mem) h)
    · exact Submodule.fg_biSup _ _ fun a _ => fg_levelSpan _ _
    · exact iSup₂_le fun a ha => (WeightProjection.levelSpan_le _ _).trans (WeightProjection.other_line_le_hyperplane g fun e => hl (e ▸ ha))

namespace RegularAt
variable {k k' : ℕ →₀ ℤ} {B B' : BlockSubmodule p m}
theorem of_graded (h : Admissible B) (e : GradedBy k B) : X.RegularAt k B := UniformPeriodicBound.of_cancels fun _ _ => X.cancels_of_graded h e
theorem add (h : X.RegularAt k B) (h' : X.RegularAt k' B) : X.RegularAt (k + k') B := periodic_add h h'
theorem of_prime_pow (e : ℕ) (h : X.RegularAt ((p ^ e : ℤ) • k) B) : X.RegularAt k B := periodic_of_prime_pow_mul e h
theorem map {g : BlockFrame p m} (hg : CarriesWeights g k k') (hB : Admissible B) (h : X.RegularAt k B) : X.RegularAt k' (BlockFrame.image g B) := by
  have hmapped := X.transport_periodic (g := g) h
  simp only [X.transport_weightPair hg, X.action_assign g hB] at hmapped
  exact hmapped
theorem sup_disjoint (hB : Admissible B) (hB' : Admissible B') (d : Disjoint B B') (h : X.RegularAt k B) (h' : X.RegularAt k B') :
    X.RegularAt k (B ⊔ B') := by
  rw [RegularAt, X.assign_sup hB hB' d]
  exact UniformPeriodicBound.box h h'
/-- Exchange B with B' while keeping the same join and meet with A. -/
private theorem swap {A : BlockSubmodule p m} (n : OppositePair Ω) (hn : n.up = X.assign A) (hA : Admissible A) (hB : Admissible B) (hB' : Admissible B')
    (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (hcancel : n.CancelsOnSteps (X.assign B')) (up : (X.weightPair k).CancelsOnSteps n.up)
    (hweights : n.CancelsOnSteps (X.weightPair k).up ∧ n.CancelsOnSteps (X.weightPair k).down) (h : X.RegularAt k B) : X.RegularAt k B' := by
  obtain ⟨c, hc⟩ := UniformPeriodicBound.box h (UniformPeriodicBound.of_cancels fun _ _ => up)
  have sameSum : X.assign B ⊞₂ n.up = X.assign B' ⊞₂ n.up := by rw [hn, X.laws.modular _ _ hB hA, X.laws.modular _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => OppositePair.PeriodicBound.remove_shift hcancel hweights.1 hweights.2 (sameSum ▸ hD i)⟩
private theorem erase_off_line {a : ℕ} (hB : B.FG) (off : B ≤ frameHyperplane 1 a) (line : B' ≤ vectorSpan (basisVector a)) (h : X.RegularAt k (B ⊔ B')) :
    X.RegularAt (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := WeightProjection.submodule_of_line line
  have erase : k.erase a = k + Finsupp.single a (-k a) := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := h.add (of_graded (.inl (hB.sup (fg_levelSpan _ _))) (WeightProjection.gradedBy_single off line (-k a)))
  rw [← erase] at hc
  have hpair := weightPair_over (X := X) (𝒩 := {N | AvoidsOrContains 1 a N}) (k := k.erase a) fun l hl =>
    WeightProjection.off_coordinate fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf hperiod => ?_⟩
  have hstep := remove_level_mapsSteps (g := 1) hj hB off .zero .zero (.spectralEval hpair.1 hpair.2 f)
    (by rw [zero_box]; exact hD i f hf hperiod)
  simpa only [zero_box] using hstep
theorem proj (hB : B.FG) (a : ℕ) (h : X.RegularAt k B) : X.RegularAt (k.erase a) (B.map (eraseCoordinate a)) := by
  have line : (vectorSpan (basisVector a) : BlockSubmodule p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ vectorSpan (basisVector a)) ⊓ frameHyperplane 1 a).FG := fg_of_le (hB.sup line) inf_le_left
  have adm : Admissible ((B ⊔ vectorSpan (basisVector a)) ⊓ frameHyperplane 1 a ⊔ B ⊓ vectorSpan (basisVector a)) := .inl (fg.sup (fg_of_le hB inf_le_left))
  rw [WeightProjection.image_eraseCoordinate]
  refine erase_off_line fg inf_le_right (B' := B ⊓ vectorSpan (basisVector a)) inf_le_right ?_
  exact swap (X.singlePair a) (X.singlePair_up a) (.inl line) (.inl hB) adm (WeightProjection.join_projection (WeightProjection.isCompl_basis_hyperplane a) B)
    (WeightProjection.meet_projection (WeightProjection.isCompl_basis_hyperplane a) B) (X.cancels_of_graded adm (WeightProjection.gradedBy_single inf_le_right inf_le_right 1))
    (X.weightPair_cancels k _).1 (X.weightPair_cancels _ k) h
theorem inter_hyperplane (hB : B.FG) (a : ℕ) (h : X.RegularAt k B) : X.RegularAt (k.erase a) (B ⊓ frameHyperplane 1 a) := by
  have fg : (B ⊓ frameHyperplane 1 a).FG := fg_of_le hB inf_le_left
  have adm : Admissible (B ⊓ frameHyperplane 1 a ⊔ (B ⊔ frameHyperplane 1 a) ⊓ vectorSpan (basisVector a)) :=
    .inl (fg.sup (fg_of_le (Submodule.fg_span_singleton _) inf_le_right))
  refine erase_off_line fg inf_le_right (B' := (B ⊔ frameHyperplane 1 a) ⊓ vectorSpan (basisVector a)) inf_le_right ?_
  refine swap (X.singlePair a).swap (X.singlePair_down a) (.inr (frameHyperplane_containsTail 1 a)) (.inl hB) adm ?_ ?_
    (X.cancels_of_graded adm (WeightProjection.gradedBy_single inf_le_right inf_le_right 1)).symm (X.weightPair_cancels k _).2
    ⟨(X.weightPair_cancels _ k).1.symm, (X.weightPair_cancels _ k).2.symm⟩ h
  · rw [sup_comm (B ⊓ frameHyperplane 1 a)]
    exact WeightProjection.join_projection (WeightProjection.isCompl_basis_hyperplane a).symm B
  · rw [sup_comm (B ⊓ frameHyperplane 1 a)]
    exact WeightProjection.meet_projection (WeightProjection.isCompl_basis_hyperplane a).symm B
end RegularAt
end WeightedFrame

end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
end
