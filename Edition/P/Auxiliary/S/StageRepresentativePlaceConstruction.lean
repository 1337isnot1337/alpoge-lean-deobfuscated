/- Reading edition
Shows bounded-below stage representatives give a sublattice whose image closure is closed,
convex and nonempty, then builds a place from ultralimits of generated subspaces
compatible with shifts and renaming group actions.
-/

module

public import P.Auxiliary.S.StageRepresentativeRankCalculus
public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
import P.Auxiliary.U.UltrafilterDimensionsAndShiftOverlap
import P.Auxiliary.S.StageRepresentativeLatticeOperationsPart2
import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale} {d : DegreeTheory A} (R : (rankStructure d σ).Real)

theorem saturated_and_tendsto_val (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.Generated (S J)) :
    R.C.isIntegralSaturated (R.U (sub2 S h)) ∧
      Tendsto (fun J => FiniteRankModel.size2 (S J)) σ.𝒰 (𝓝 (R.C.growthRate (R.U (sub2 S h)))) := by
  exact ⟨isIntegralSaturated_U_sub R h, growthRate_U_sub R h ▸ tendsto_eval_dim S⟩
theorem image_le_of_rel_tendsto_zero {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) (h' : ∀ J, A.Generated (S' J))
    (e : Tendsto (fun J => ValuedLattice.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (sub2 S h) ≤ R.U (sub2 S' h') := by
  exact U_sub_inf_eq_of_tendsto R h h' e ▸ R.mono (sub_mono _ _ fun _ => inf_le_right)
theorem exists_bounded_sup {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) (l' : StageRepresentative A σ) :
    ∃ l'' : StageRepresentative A σ, l''.BoundedBelowByShift ∧ R.U l'' = R.U l ⊔ R.U l' := by
  exact ⟨append2 l l', h.mono (le_join_left l l'), realize_join R l l'⟩
theorem exists_bounded_inf {l l' : StageRepresentative A σ} (h : l.BoundedBelowByShift) (h' : l'.BoundedBelowByShift) :
    ∃ l'' : StageRepresentative A σ, l''.BoundedBelowByShift ∧ R.U l'' = R.U l ⊓ R.U l' := by
  exact ⟨meet2 l l', h.meet2 h', realize_meet R h h'⟩
theorem BoundedBelowByShift.shift2 {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) (ϑ : ℝ) : (shift2 ϑ l).BoundedBelowByShift := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ - ϑ, by rw [neg_sub', sub_neg_eq_add]; exact (shift_shift_equiv_shift_add (-φ) ϑ o).2.trans (shift_monotone ϑ hφ)⟩
theorem BoundedBelowByShift.modularAction {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) (g : ℕ → finiteRenamingGroup CoordSlot) : (modularAction g l).BoundedBelowByShift := by
  exact h.imp fun φ hφ => (modularAction_mono g hφ).trans' (congrArg (StageRepresentative.shift2 (-φ)) (modularAction_unit g)).ge
def points2 : Set R.C.X := {x | ∃ l : StageRepresentative A σ, l.BoundedBelowByShift ∧ x.pt.1 = R.U l}
private theorem boundedTensorSublattice_stageReps : R.C.BoundedTensorSublattice {n | ∃ l : StageRepresentative A σ, l.BoundedBelowByShift ∧ n = R.U l} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨_, o, unit_boundedBelowByShift, rfl⟩⟩ <;> rintro _ ⟨l, h, rfl⟩
  · exact (h.U R).1
  · exact (h.U R).2.1
  · rintro _ ⟨l', -, rfl⟩
    exact (exists_bounded_sup R h l').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · rintro _ ⟨l', h', rfl⟩
    exact (exists_bounded_inf R h h').imp fun _ ⟨h, e⟩ => ⟨h, e.symm⟩
  · exact fun ϑ => ⟨_, h.shift2 (-ϑ), (neg_neg ϑ ▸ R.shift4 (-ϑ) l).symm⟩
theorem closure_points_property : ClosedConvexSet (closure (points2 R)) := by
  exact (boundedTensorSublattice_stageReps R).boundedClosure_props
theorem mem_closure_zero_degree_points {x : R.C.X} (hx : x ∈ closure (points2 R))
    (h0 : R.C.toMeasuredLattice.volume3 x.pt.1 = 0) :
    x ∈ closure {x' ∈ points2 R | R.C.toMeasuredLattice.volume3 x'.pt.1 = 0} := by
  exact (boundedTensorSublattice_stageReps R).mem_closure_zero_degree_points hx h0
variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (𝔘 : CompleteValuedLattice.UltraLimit σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
include 𝔘 in
theorem mass_eq_one3 : mass2 𝔏 = 1 := by
  exact tendsto_nhds_unique 𝔘.tendsto_mass (tendsto_const_nhds.congr fun _ => A.mass.symm)
theorem exists_generated_representative (S : 𝔏) : ∃ S' : ℕ → A.M.Sub Unit, (∀ J, A.Generated (S' J)) ∧ 𝔘.cls S' = S := by
  obtain ⟨S₀, rfl⟩ := 𝔘.surj S
  choose S' hw hd using fun J => A.dense Unit (S₀ J) (|σ.u J| + 1)⁻¹ (by positivity)
  refine ⟨S', hw, (ValuedLattice.eq_of_valDist_eq_zero (tendsto_nhds_unique (𝔘.tendsto_dist S₀ S') ?_)).symm⟩
  refine squeeze_zero' (.of_forall fun J => ValuedLattice.valDist_nonneg _ _) ?_
    (by simpa using σ.tendsto_div_scale_of_sizeLogCost_bound 1)
  filter_upwards [σ.eventually_pos_scale] with J hIndexJ
  refine (hd J).le.trans ?_
  rw [abs_of_pos hIndexJ]
  exact inv_anti₀ hIndexJ (by linarith)
theorem exists_val_preserving_lift : ∃ placeImage : 𝔏 →o R.C.Sub Unit, (∀ S, R.C.isIntegralSaturated (placeImage S)) ∧
    (∀ S, R.C.growthRate (placeImage S) = val S) ∧
    ∀ S (h : ∀ J, A.Generated (S J)), placeImage (𝔘.cls S) = R.U (sub2 S h) := by
  choose rep hw hc using exists_generated_representative 𝔘
  exact ⟨⟨fun S => R.U (sub2 (rep S) (hw S)), fun S S' hS => image_le_of_rel_tendsto_zero R _ _
    (𝔘.class_le_iff_tendsto_rel_zero.1 (by simpa only [hc] using hS))⟩, fun S => isIntegralSaturated_U_sub R _,
    fun S => (growthRate_U_sub R _).trans ((𝔘.bounded7 _).symm.trans (congrArg val (hc S))),
    fun S h => le_antisymm (image_le_of_rel_tendsto_zero R _ _ (𝔘.class_le_iff_tendsto_rel_zero.1 (hc _).le))
      (image_le_of_rel_tendsto_zero R _ _ (𝔘.class_le_iff_tendsto_rel_zero.1 (hc _).ge))⟩
def ambientPlace : IndexSet 𝔏 := IndexSet.mkUniv R.C (mass_eq_one3 𝔘) (exists_val_preserving_lift R 𝔘).choose
  (exists_val_preserving_lift R 𝔘).choose_spec.1
  (exists_val_preserving_lift R 𝔘).choose_spec.2.1
private theorem exists_shifted_lift_representative (β : ℝ) (S : 𝔏) : ∃ l, R.C.scale2 (-β) ((ambientPlace R 𝔘).placeImage S) = R.U l := by
  obtain ⟨S', h, rfl⟩ := exists_generated_representative 𝔘 S
  exact ⟨shift2 β (sub2 S' h),
    (congrArg _ ((exists_val_preserving_lift R 𝔘).choose_spec.2.2 S' h)).trans (R.shift4 β _).symm⟩
private theorem finite_step_image_mem_closure {y : Filtration2 𝔏} (hy : (Set.range y.step).Finite)
    {r : ℝ} (hr : y.SupportedIn r) :
    (ambientPlace R 𝔘).lubMap y ∈ closure (points2 R) := by
  have hUTensorEquiv : ∀ ϑ (l : StageRepresentative A σ), R.U (shift2 ϑ l) = R.C.scale2 (-ϑ) (R.U l) := R.shift4
  have diffOperatorEval : R.U (o : StageRepresentative A σ) = R.C.o := R.origin2
  have lub := (ambientPlace R 𝔘).lubMapSpec y hy
  have lo : R.U (shift2 (-r) o) ≤ ((ambientPlace R 𝔘).lubMap y).pt.1 := lub.1 ⟨-r, by
    simp only [hr.low _ le_rfl, (ambientPlace R 𝔘).lift_top2, hUTensorEquiv, diffOperatorEval] <;> rfl⟩
  refine (boundedTensorSublattice_stageReps R).mem_closure_of_isLUB_below (φ := r) (lub.2 ?_) ⟨_, ⟨_, ⟨r, le_rfl⟩, rfl⟩, lo⟩
    fun b hb => lub.2 ?_ <;> rintro _ ⟨β, rfl⟩
  · show R.C.scale2 (-β) ((exists_val_preserving_lift R 𝔘).choose (y.step β)) ≤ R.C.scale2 (-r) R.C.o
    by_cases hβ : β ≤ r
    · obtain ⟨S, h, e⟩ := exists_generated_representative 𝔘 (y.step β)
      rw [← e, (exists_val_preserving_lift R 𝔘).choose_spec.2.2 S h, ← hUTensorEquiv, ← diffOperatorEval, ← hUTensorEquiv]
      exact R.mono ((shift_monotone β (sub_le_top h)).trans (shift_mono2 o hβ))
    · rw [hr.high β (lt_of_not_ge hβ)]
      exact ((congrArg _ (ambientPlace R 𝔘).lift_bot).trans (Closed2.shift_bot _)).le.trans bot_le
  · obtain ⟨l, e⟩ := exists_shifted_lift_representative R 𝔘 β (y.step β)
    obtain ⟨l'', h'', e''⟩ := exists_bounded_sup R ⟨r, le_rfl⟩ l
    exact (e.trans_le (le_sup_right.trans e''.ge)).trans (hb _ ⟨l'', h'', rfl⟩ (by
      rw [e'', ← e]
      exact sup_le lo (lub.1 ⟨β, rfl⟩)))
theorem filtration_image_mem_closure (y : Filtration2 𝔏) : (ambientPlace R 𝔘).lubMap y ∈ closure (points2 R) := by
  have cl : IsClosed {y | (ambientPlace R 𝔘).lubMap y ∈ closure (points2 R)} :=
    isClosed_closure.preimage (ambientPlace R 𝔘).lubContinuous
  exact cl.closure_subset (Metric.mem_closure_iff.2 fun ε hε =>
    let ⟨z, _, hz, hr, d⟩ := Filtration2.exists_finite_step_approx2 y hε; ⟨z, finite_step_image_mem_closure R 𝔘 hz hr, d⟩)
def stageFactor : IndexSet 𝔏 :=
  { ambientPlace R 𝔘 with
    B := closure (points2 R), closed_convex_nonempty := closure_points_property R, lifted_point_mem_C := filtration_image_mem_closure R 𝔘 }
theorem stageFactor_lift_cls (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.Generated (S J)) :
    (stageFactor R 𝔘).placeImage (𝔘.cls S) = R.U (sub2 S h) := by
  exact (exists_val_preserving_lift R 𝔘).choose_spec.2.2 S h
private theorem exists_renaming_orderHom (g : ℕ → finiteRenamingGroup CoordSlot) : ∃ γ₀ : 𝔏 →o 𝔏,
    (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
    (∀ S, val (γ₀ S) = val S) ∧
      γ₀ ⊤ = ⊤ ∧ ∀ S S', γ₀ (S ⊓ S') = γ₀ S ⊓ γ₀ S' := by
  obtain ⟨F, hF, -⟩ := 𝔘.exists_hom_of_kernel_preserving 𝔘 (fun J => (A.act.hom (g J)).app Unit) 1 (.of_forall fun J =>
    ⟨OrderHomClass.mono _, fun S S' _ => by simp only [FiniteRankModel.val_eq_dim, A.hActDim, one_mul, le_rfl]⟩)
  refine ⟨F, hF, fun S => ?_, ?_, fun S S' => ?_⟩
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    simp only [hF, 𝔘.bounded7, FiniteRankModel.val_eq_dim, A.hActDim]
  · rw [← 𝔘.class_top, hF]
    exact congrArg 𝔘.cls (funext fun J => ((A.act.hom (g J)).app Unit).map_top')
  · obtain ⟨S, rfl⟩ := 𝔘.surj S
    obtain ⟨S', rfl⟩ := 𝔘.surj S'
    simp only [← InfHomClass.map_inf 𝔘.cls, hF]
    exact congrArg 𝔘.cls (funext fun J => InfHomClass.map_inf _ (S J) (S' J))
theorem exists_equivariant_renaming_isometry (a : R.C.GroupAction2 (ℕ → finiteRenamingGroup CoordSlot)) (ha : ∀ g l, a.app g (R.U l) = R.U (modularAction g l))
    (g : ℕ → finiteRenamingGroup CoordSlot) :
    ∃ (γ₀ : 𝔏 → 𝔏) (γ : Filtration2 𝔏 → Filtration2 𝔏),
      (∀ S, γ₀ (𝔘.cls S) = 𝔘.cls fun J => (A.act.hom (g J)).app Unit (S J)) ∧
      (∀ y β, (γ y).step β = γ₀ (y.step β)) ∧ Isometry γ ∧
      ∀ y n, (stageFactor R 𝔘).nu2 (γ y) = a.actOnChains g ((stageFactor R 𝔘).nu2 y) ∧
        (stageFactor R 𝔘).b (γ y) (a.actOnChains g n) = (stageFactor R 𝔘).b y n := by
  obtain ⟨γ₀, h₀, hGammaAux, ht, hi⟩ := exists_renaming_orderHom 𝔘 g
  have hFrobeniusLiftGamma : ∀ S, (stageFactor R 𝔘).placeImage (γ₀ S) = a.app g ((stageFactor R 𝔘).placeImage S) := fun S => by
    obtain ⟨S, h, rfl⟩ := exists_generated_representative 𝔘 S
    rw [h₀, stageFactor_lift_cls R 𝔘 _ (fun J => generated_action _ (h J)), stageFactor_lift_cls R 𝔘 S h, ha, modularAction_one]
  refine ⟨γ₀, Filtration2.map2 γ₀ hGammaAux ht, h₀, fun _ _ => rfl, Filtration2.isometry_map γ₀ hGammaAux ht hi,
    fun y n => (stageFactor R 𝔘).center_equivariant _ (a.isometry_actOnChains g) _
      (Filtration2.isometry_map γ₀ hGammaAux ht hi).continuous
      (Filtration2.map_smul2 _ _ _) (fun y => ?_) (fun y hy => ?_) y n⟩
  · rw [Filtration2.center2, Filtration2.center2, Filtration2.degree_map2]
    rfl
  · have hy' : (Set.range (Filtration2.map2 γ₀ hGammaAux ht y).step).Finite :=
      (hy.image γ₀).subset (Set.range_subset_iff.2 fun β => ⟨_, ⟨β, rfl⟩, rfl⟩)
    refine ImportedChain.ext (Subtype.ext (a.app_isLUB_eq g
      (fun β => R.C.tensorPow_mem _ _ ((stageFactor R 𝔘).pure _).1)
      (R.C.closure3 _ ((stageFactor R 𝔘).lubMap y).pt.2) (R.C.closure3 _ ((stageFactor R 𝔘).lubMap _).pt.2)
      ((stageFactor R 𝔘).lubMapSpec y hy) ?_))
    simp only [a.scale2 g _ _ ((stageFactor R 𝔘).pure _).1, ← hFrobeniusLiftGamma]
    exact (stageFactor R 𝔘).lubMapSpec _ hy'
theorem renaming_mem_closure_points (a : R.C.GroupAction2 (ℕ → finiteRenamingGroup CoordSlot)) (ha : ∀ g l, a.app g (R.U l) = R.U (modularAction g l))
    (g : ℕ → finiteRenamingGroup CoordSlot)
    {x : R.C.X} (hx : x ∈ closure (points2 R)) : a.actOnChains g x ∈ closure (points2 R) := by
  exact map_mem_closure (a.isometry_actOnChains g).continuous hx fun x ⟨l, hl, e⟩ =>
    ⟨_, hl.modularAction g, by rw [← ha, ← e]; rfl⟩
end StageRepresentative
end AuxiliaryTheory
