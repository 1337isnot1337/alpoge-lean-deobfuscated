/- Reading edition
Defines Over and CommutesOver for Condition sets, cancels adjoined lines from
ControlledApprox and EndoShift, and proves coordinate-erasure rules for levelCompatible.
-/

module

public import P.CoordinateModels.T.TransvectionsAndIntegerGradings
import P.CoordinateModels.C.CyclicSubmodulesAndCoordinateSplitting

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : EquivariantGaussianEmbedding m Ω κ) {ι : Type}

namespace EquivariantGaussianEmbedding
def Over (𝒩 : Set (Condition p m)) (x : Ω.F) : Prop :=
  ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : FiniteRankModel.PreservesDim Φ) (n : GradingRep M),
    (∀ N ∈ 𝒩, n.CancelsOnSteps (mapFilt h (X.ζ N))) → n.CancelsOnSteps (mapFilt h x)
def CommutesOver (𝒩 : Set (Condition p m)) (φ : EndomorphismAlgebra Ω) : Prop :=
  ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : FiniteRankModel.PreservesDim Φ) (n : GradingRep M),
    (∀ N ∈ 𝒩, n.CancelsOnSteps (mapFilt h (X.ζ N))) → n.commutesWithCalc (liftEndo Φ φ)
variable {X} {𝒩 otherSet : Set (Condition p m)} {x y : Ω.F} {φ ψ : EndomorphismAlgebra Ω} {c : ℝ}
theorem Over.zeta {N : Condition p m} (h : N ∈ 𝒩) : X.Over 𝒩 (X.ζ N) := fun _ _ _ _ hn => hn N h
theorem Over.box (h : X.Over 𝒩 x) (h' : X.Over 𝒩 y) : X.Over 𝒩 (x ⊞₂ y) := fun M Φ l n hn => by
  rw [mapFilt, FiniteRankModel.mapFiltration_add]
  exact n.up_down_opposite.compatible_box (h M Φ l n hn) (h' M Φ l n hn)
theorem Over.zero_endo : X.Over 𝒩 0 := fun M Φ l n _ => by
  rw [mapFilt, FiniteRankModel.mapFiltration_zero, ← MetricCone.zero_smul2 n.up]
  exact n.up_down_opposite.compatible_smul n.up_down_opposite.compatible_left 0
theorem Over.unit_smul {u : (EndomorphismAlgebra Ω)ˣ} (hu : X.CommutesOver 𝒩 u.1) (h : X.Over 𝒩 x) : X.Over 𝒩 (unitAction2 u • x) :=
  fun M Φ l n hn => by
    rw [mapFilt_unitAction]
    exact GradingRep.commutesWithCalc.cancelsOnSteps_smul (hu M Φ l n hn) (h M Φ l n hn)
theorem CommutesOver.one2 : X.CommutesOver 𝒩 1 := fun M Φ l n _ f => by
  rw [map_one]
  exact Commute.one_right _
theorem CommutesOver.mul (h : X.CommutesOver 𝒩 φ) (h' : X.CommutesOver 𝒩 ψ) : X.CommutesOver 𝒩 (φ * ψ) := fun M Φ l n hn => by
  rw [map_mul]
  exact (h M Φ l n hn).mul (h' M Φ l n hn)
theorem CommutesOver.inv2 {u : (EndomorphismAlgebra Ω)ˣ} (h : X.CommutesOver 𝒩 u.1) : X.CommutesOver 𝒩 u⁻¹.1 :=
  fun M Φ l n hn => GradingRep.commutesWithCalc.inv2 (u := Units.map (liftEndo Φ).toMonoidHom u) (h M Φ l n hn)
theorem CommutesOver.of_evalCalc {N : GradingRep Ω} (h : X.Over 𝒩 N.up) (h' : X.Over 𝒩 N.down2) (f : ℝ → PrimeFieldClosure p) : X.CommutesOver 𝒩 (N.evalCalc f) :=
  fun M Φ l n hn => by
    rw [N.map_calc l]
    exact GradingRep.commutesWithCalc_of_cancels (m := N.map l) (h M Φ l n hn) (h' M Φ l n hn) f
private theorem weight_grading_up_add (k k' : ℕ →₀ ℤ) : (X.gradingOf (k + k')).up = (X.gradingOf k).up ⊞₂ (X.gradingOf k').up := by
  have add : weightFunctional (k + k') = weightFunctional k + weightFunctional k' := funext fun v =>
    Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [Int.cast_add, add_mul]
  refine .trans (congrArg X.C.level2 ?_) (X.C.filtration_add _ _)
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_eq add)
private theorem weight_grading_up_zero : (X.gradingOf 0).up = 0 := by
  refine .trans (congrArg X.C.level2 ?_) X.C.filtration_zero
  have zero : weightFunctional 0 = 0 := funext fun v => Finsupp.sum_zero_index
  exact Lp.ext ((MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq zero).trans (Lp.coeFn_zero ℝ 2 X.C.ν).symm))
private theorem weight_grading_up_neg (k : ℕ →₀ ℤ) : (X.gradingOf (-k)).up = (X.gradingOf k).down2 := by rw [gradingOf_neg]; rfl
private def weightsOverSubgroup (X : EquivariantGaussianEmbedding m Ω κ) (𝒩 : Set (Condition p m)) : AddSubgroup (ℕ →₀ ℤ) where
  carrier := {k | X.Over 𝒩 (X.gradingOf k).up ∧ X.Over 𝒩 (X.gradingOf (-k)).up}
  zero_mem' := by rw [Set.mem_ofPred_eq, neg_zero, weight_grading_up_zero]; exact ⟨.zero_endo, .zero_endo⟩
  add_mem' h h' := by rw [Set.mem_ofPred_eq, neg_add, weight_grading_up_add, weight_grading_up_add]; exact ⟨h.1.box h'.1, h.2.box h'.2⟩
  neg_mem' h := by rw [Set.mem_ofPred_eq, neg_neg]; exact h.symm
theorem weight_grading_over_of_support {k : ℕ →₀ ℤ} (h : ∀ l, k l ≠ 0 → spanSingleton (basisVector l) ∈ 𝒩 ∧ hyp 1 l ∈ 𝒩) :
    X.Over 𝒩 (X.gradingOf k).up ∧ X.Over 𝒩 (X.gradingOf k).down2 := by
  rw [← weight_grading_up_neg]
  change k ∈ weightsOverSubgroup X 𝒩
  rw [← Finsupp.sum_single k]
  refine sum_mem fun l hl => ?_
  obtain ⟨line, off⟩ := h l (Finsupp.mem_support_iff.1 hl)
  rw [← mul_one (k l), ← smul_eq_mul, ← Finsupp.smul_single]
  refine (weightsOverSubgroup X 𝒩).zsmul_mem ⟨?_, ?_⟩ _
  · exact X.coordGrading_up l ▸ Over.zeta line
  · rw [weight_grading_up_neg]
    exact X.coordGrading_down l ▸ Over.zeta off

private theorem exists_line_cancellation_grading (X : EquivariantGaussianEmbedding m Ω κ) (g : LinearGroup p m) (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel) (h : FiniteRankModel.PreservesDim Φ) (n : GradingRep M),
      (∀ N ∈ {N | compatibleAt g l N}, n.CancelsOnSteps (mapFilt h (X.ζ N))) ∧
      ∀ {N : Condition p m} {x : Ω.F}, N.FG → N ≤ hyp g l → X.Over {N | compatibleAt g l N} x → n.CancelsOnSteps (mapFilt h (x ⊞₂ X.ζ N)) ∧
        mapFilt h (x ⊞₂ X.ζ (N ⊔ cyclicSubmodule (PrimeCoordinates.basisImage g l) j)) = mapFilt h (x ⊞₂ X.ζ N) ⊞₂ n.up := by
  obtain ⟨M, Φ, h, o, hOpposite, hCancels⟩ := X.hExistsOpposite g l j hj
  let n : GradingRep M := ⟨mapFilt h (X.ζ (cyclicSubmodule (PrimeCoordinates.basisImage g l) j)), o, hOpposite⟩
  have off : ∀ N ∈ {N | compatibleAt g l N}, n.CancelsOnSteps (mapFilt h (X.ζ N)) := fun N hN => hCancels N (.inr hN)
  refine ⟨M, Φ, h, n, off, fun {N x} hN hN' hx => ⟨(hx.box (.zeta (.inl ⟨hN, hN'⟩))) M Φ h n off, ?_⟩⟩
  rw [X.zeta_sup_disjoint (.inl hN) (.inl (linePoint_fg _ _)) (CoordinateSplitting.disjoint_linePoint_of_le_hyp hN' j)]
  simp only [mapFilt, FiniteRankModel.mapFiltration_add]
  exact (n.up_down_opposite.box_assoc_of_compatible (hx M Φ h n off) (off N (.inl ⟨hN, hN'⟩))).symm
section CancelLine
variable {g : LinearGroup p m} {l j : ℕ} (hj : j ≤ m + 1) {N : Condition p m} (hN : N.FG) (hN' : N ≤ hyp g l)
  (hx : X.Over {N | compatibleAt g l N} x) (hy : X.Over {N | compatibleAt g l N} y)
include hj hN hN' hx hy
theorem controlled_approx_cancel_line (h : ControlledApprox (x ⊞₂ X.ζ (N ⊔ cyclicSubmodule (PrimeCoordinates.basisImage g l) j)) (y ⊞₂ X.ζ (N ⊔ cyclicSubmodule (PrimeCoordinates.basisImage g l) j)) c) :
    ControlledApprox (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, hPreservesDim, n, -, add⟩ := exists_line_cancellation_grading X g l hj
  rw [← approx_mapFilt_iff hPreservesDim, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (approx_mapFilt_iff hPreservesDim).1 (h.cancel_box_right n.up_down_opposite (add hN hN' hx).1 (add hN hN' hy).1)
theorem endoShift_cancel_line (hφ : X.CommutesOver {N | compatibleAt g l N} φ)
    (h : EndoShift φ (x ⊞₂ X.ζ (N ⊔ cyclicSubmodule (PrimeCoordinates.basisImage g l) j)) (y ⊞₂ X.ζ (N ⊔ cyclicSubmodule (PrimeCoordinates.basisImage g l) j)) c) :
    EndoShift φ (x ⊞₂ X.ζ N) (y ⊞₂ X.ζ N) c := by
  obtain ⟨M, Φ, hPreservesDim, n, off, add⟩ := exists_line_cancellation_grading X g l hj
  rw [← endoShift_mapFilt_iff hPreservesDim, (add hN hN' hx).2, (add hN hN' hy).2] at h
  exact (endoShift_mapFilt_iff hPreservesDim).1
    (h.cancel_box_right n.up_down_opposite (add hN hN' hx).1 (add hN hN' hy).1 (GradingRep.commutesWithCalc_iff.1 (hφ M Φ hPreservesDim n off)).2)
end CancelLine
theorem controlled_approx_cancel_finset_lines (g : LinearGroup p m) (s : Finset ℕ) {j : ℕ → ℕ} (hj : ∀ l ∈ s, j l ≤ m + 1)
    (hx : ∀ l ∈ s, X.Over {N | compatibleAt g l N} x) (hy : ∀ l ∈ s, X.Over {N | compatibleAt g l N} y)
    (h : ControlledApprox (x ⊞₂ X.ζ (⨆ l ∈ s, cyclicSubmodule (PrimeCoordinates.basisImage g l) (j l))) (y ⊞₂ X.ζ (⨆ l ∈ s, cyclicSubmodule (PrimeCoordinates.basisImage g l) (j l))) c) :
    ControlledApprox x y c := by
  induction s using Finset.induction_on with
  | empty => simpa [X.isGaussianEmbedding.bot] using h
  | insert l s hl ih =>
    have mem := Finset.mem_insert_self l s
    rw [Finset.iSup_insert, sup_comm] at h
    refine ih (fun a ha => hj a (Finset.mem_insert_of_mem ha)) (fun a ha => hx a (Finset.mem_insert_of_mem ha))
      (fun a ha => hy a (Finset.mem_insert_of_mem ha)) (controlled_approx_cancel_line (hj l mem) ?_ ?_ (hx l mem) (hy l mem) h)
    · exact Submodule.fg_biSup _ _ fun a _ => linePoint_fg _ _
    · exact iSup₂_le fun a ha => (CoordinateSplitting.linePoint_le_span _ _).trans (CoordinateSplitting.basisLine_le_hyp_of_ne g fun e => hl (e ▸ ha))

variable (X) in
def levelCompatible (k : ℕ →₀ ℤ) (B : Condition p m) : Prop := PrimeEventualFamily (X.gradingOf k) p fun _ (_ : Unit) => X.ζ B
namespace levelCompatible
variable {k k' : ℕ →₀ ℤ} {B B' : Condition p m}
theorem of_homogeneous (h : isTame B) (e : SplitsByLevel k B) : X.levelCompatible k B := PrimeEventualFamily.of_cancels fun _ _ => X.gradingOf_cancels_zeta h e
theorem add (h : X.levelCompatible k B) (h' : X.levelCompatible k' B) : X.levelCompatible (k + k') B := bounded_add h h'
theorem of_scalar (e : ℕ) (h : X.levelCompatible ((p ^ e : ℤ) • k) B) : X.levelCompatible k B := bounded_of_pow_smul e h
theorem map {g : LinearGroup p m} (hg : mapsLevels g k k') (hB : isTame B) (h : X.levelCompatible k B) : X.levelCompatible k' (modularAction g B) := by
  have hActionRelation := X.stable_actGrading (g := g) h
  simp only [X.actGrading_gradingOf hg, X.action_smul_zeta g hB] at hActionRelation
  exact hActionRelation
theorem sup2 (hB : isTame B) (hB' : isTame B') (d : Disjoint B B') (h : X.levelCompatible k B) (h' : X.levelCompatible k B') :
    X.levelCompatible k (B ⊔ B') := by
  rw [levelCompatible, X.zeta_sup_disjoint hB hB' d]
  exact PrimeEventualFamily.box h h'
private theorem swap {A : Condition p m} (n : GradingRep Ω) (hn : n.up = X.ζ A) (hA : isTame A) (hB : isTame B) (hB' : isTame B')
    (sup : B' ⊔ A = B ⊔ A) (inf : B' ⊓ A = B ⊓ A) (hCancelsTarget : n.CancelsOnSteps (X.ζ B')) (up : (X.gradingOf k).CancelsOnSteps n.up)
    (hCancelsGrading : n.CancelsOnSteps (X.gradingOf k).up ∧ n.CancelsOnSteps (X.gradingOf k).down2) (h : X.levelCompatible k B) : X.levelCompatible k B' := by
  obtain ⟨c, hc⟩ := PrimeEventualFamily.box h (PrimeEventualFamily.of_cancels fun _ _ => up)
  have hZetaAddEq : X.ζ B ⊞₂ n.up = X.ζ B' ⊞₂ n.up := by rw [hn, X.isGaussianEmbedding.mod _ _ hB hA, X.isGaussianEmbedding.mod _ _ hB' hA, sup, inf]
  exact ⟨c, hc.mono fun D hD i => GradingRep.PrimeFiltrationFamily.of_box_up hCancelsTarget hCancelsGrading.1 hCancelsGrading.2 (hZetaAddEq ▸ hD i)⟩
private theorem erase_of_sup_coordinate_line {a : ℕ} (hB : B.FG) (off : B ≤ hyp 1 a) (line : B' ≤ spanSingleton (basisVector a)) (h : X.levelCompatible k (B ⊔ B')) :
    X.levelCompatible (k.erase a) B := by
  obtain ⟨j, hj, rfl⟩ := CoordinateSplitting.eq_linePoint_of_le_span line
  have erase : k.erase a = k + Finsupp.single a (-k a) := by
    rw [Finsupp.single_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  obtain ⟨c, hc⟩ := h.add (of_homogeneous (.inl (hB.sup (linePoint_fg _ _))) (CoordinateSplitting.homogeneous_single_of_split off line (-k a)))
  rw [← erase] at hc
  have hEraseEstimate := weight_grading_over_of_support (X := X) (𝒩 := {N | compatibleAt 1 a N}) (k := k.erase a) fun l hl =>
    CoordinateSplitting.other_basisLine_hyp_compatible fun e => hl (e ▸ Finsupp.erase_same)
  refine ⟨c, hc.mono fun D hD i f hf hSupported2 => ?_⟩
  have hEndoShiftCancelLine := endoShift_cancel_line (g := 1) hj hB off .zero_endo .zero_endo (.of_evalCalc hEraseEstimate.1 hEraseEstimate.2 f)
    (by rw [zero_box]; exact hD i f hf hSupported2)
  simpa only [zero_box] using hEndoShiftCancelLine
theorem proj (hB : B.FG) (a : ℕ) (h : X.levelCompatible k B) : X.levelCompatible (k.erase a) (B.map (eraseCoordLinearMap a)) := by
  have line : (spanSingleton (basisVector a) : Condition p m).FG := Submodule.fg_span_singleton _
  have fg : ((B ⊔ spanSingleton (basisVector a)) ⊓ hyp 1 a).FG := fg_of_le (hB.sup line) inf_le_left
  have adm : isTame ((B ⊔ spanSingleton (basisVector a)) ⊓ hyp 1 a ⊔ B ⊓ spanSingleton (basisVector a)) := .inl (fg.sup (fg_of_le hB inf_le_left))
  rw [CoordinateSplitting.map_erase_eq_sup_inf_hyp]
  refine erase_of_sup_coordinate_line fg inf_le_right (B' := B ⊓ spanSingleton (basisVector a)) inf_le_right ?_
  exact swap (X.coordGrading a) (X.coordGrading_up a) (.inl line) (.inl hB) adm (CoordinateSplitting.split_sup_eq_sup (CoordinateSplitting.isCompl_basisLine_hyp a) B)
    (CoordinateSplitting.split_inf_eq_inf (CoordinateSplitting.isCompl_basisLine_hyp a) B) (X.gradingOf_cancels_zeta adm (CoordinateSplitting.homogeneous_single_of_split inf_le_right inf_le_right 1))
    (X.gradingOf_cancels k _).1 (X.gradingOf_cancels _ k) h
theorem inf2 (hB : B.FG) (a : ℕ) (h : X.levelCompatible k B) : X.levelCompatible (k.erase a) (B ⊓ hyp 1 a) := by
  have fg : (B ⊓ hyp 1 a).FG := fg_of_le hB inf_le_left
  have adm : isTame (B ⊓ hyp 1 a ⊔ (B ⊔ hyp 1 a) ⊓ spanSingleton (basisVector a)) :=
    .inl (fg.sup (fg_of_le (Submodule.fg_span_singleton _) inf_le_right))
  refine erase_of_sup_coordinate_line fg inf_le_right (B' := (B ⊔ hyp 1 a) ⊓ spanSingleton (basisVector a)) inf_le_right ?_
  refine swap (X.coordGrading a).neg2 (X.coordGrading_down a) (.inr (cofinite_hyp 1 a)) (.inl hB) adm ?_ ?_
    (X.gradingOf_cancels_zeta adm (CoordinateSplitting.homogeneous_single_of_split inf_le_right inf_le_right 1)).symm (X.gradingOf_cancels k _).2
    ⟨(X.gradingOf_cancels _ k).1.symm, (X.gradingOf_cancels _ k).2.symm⟩ h
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact CoordinateSplitting.split_sup_eq_sup (CoordinateSplitting.isCompl_basisLine_hyp a).symm B
  · rw [sup_comm (B ⊓ hyp 1 a)]
    exact CoordinateSplitting.split_inf_eq_inf (CoordinateSplitting.isCompl_basisLine_hyp a).symm B
theorem toPrimeEventualFamily (h : X.levelCompatible k B) (ι : Type) : PrimeEventualFamily (X.gradingOf k) p fun _ (_ : ι) => X.ζ B := h.comp fun _ _ => ()
end levelCompatible
end EquivariantGaussianEmbedding

end AuxiliaryTheory.CoordinateModels
