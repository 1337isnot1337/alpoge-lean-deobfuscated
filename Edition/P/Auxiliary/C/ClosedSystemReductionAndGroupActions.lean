/- Reading edition
Builds reductions over ℚ for trivial scaling and over ℤ/Pℤ for prime P and P-adic scaling. If
ℤ → K is surjective, the group action descends to the reduction over K and preserves size.
-/

module

public import P.Auxiliary.C.ClosedSystemIsometricGroupActions
import P.Auxiliary.I.IntegralLiftsOfClosedSystems

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace LowerLift
set_option warn.classDefReducibility false
universe u

namespace Closed2

structure Reduction2 (T : Closed2) (K : Type) [Field K] where
  M : FiniteRankModel.{0} K
  mass : M.mass2 = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  dim_reduction : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → FiniteRankModel.relativeDimension (M := M) (ρ S) = T.growthRate S
  reduction_join_shifted_unit : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.joinShiftedUnit 1 S) = ρ S
  reduction_sup : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  reduction_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (intMatrixCast K t)
  reduction_comap_inf : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.joinShiftedUnit 1 S ⊓ (T.joinShiftedUnit 1 B).comap2 t) = ρ S ⊓ (ρ B).comap2 (intMatrixCast K t)
  reduction_prod : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
    ρ (S.blockSum B) = ((ρ S).blockSum (ρ B) : M.Sub (ι ⊕ κ))

section Reduction13
variable {T : Closed2} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def liftOrderHom (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.joinShiftedUnit 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem above_reduction_eq_join_low (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (liftOrderHom l S) = T.joinShiftedUnit 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.joinShiftedUnit 1 S)).2 ⟨lowSup_mem hS, le_sup_right, lowSup_le_pow ho⟩
  have e : liftOrderHom l S = X := le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 (hX ▸ hY)) (le_sSup hX.le)
  rw [e, hX]

private def reductionOfLift (l : Lift T K) : T.Reduction2 K where
  M := l.M
  mass := l.mass2
  ρ := liftOrderHom l
  surj B := ⟨l.above B, l.above_mem_closed B, l.above_le_pow B,
    l.above.injective ((above_reduction_eq_join_low l (l.above_mem_closed B) (l.above_le_pow B)).trans (lowSup_eq_of_le (l.low_le B)))⟩
  dim_reduction S hS ho := by rw [l.size2, above_reduction_eq_join_low l hS ho, growthRate, joinShiftedUnit, T.rel_sup_left, growthRate]
  reduction_join_shifted_unit S hS ho := l.above.injective <| by
    rw [above_reduction_eq_join_low l (lowSup_mem hS) (lowSup_le_pow ho), above_reduction_eq_join_low l hS ho]
    exact lowSup_eq_of_le le_sup_right
  reduction_sup {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [above_reduction_eq_join_low l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.above_sup, above_reduction_eq_join_low l hS ho, above_reduction_eq_join_low l hS' ho']
    exact sup_sup_distrib_right _ _ _
  reduction_map t S hS ho := l.above.injective <| by
    rw [above_reduction_eq_join_low l (T.mapMem t S hS) (map_le_pow_of_le t ho), l.map, above_reduction_eq_join_low l hS ho, joinShiftedUnit, joinShiftedUnit, SubmoduleModel.Sub.map_sup2,
      sup_assoc, sup_eq_right.2 (map_low_le t)]
  reduction_comap_inf t S hS ho B hB ho' := l.above.injective <| by
    rw [above_reduction_eq_join_low l (T.inf_comap t _ (lowSup_mem hS) _ (lowSup_mem hB)) (inf_le_of_left_le (lowSup_le_pow ho)), l.above_inf,
      l.comap, above_reduction_eq_join_low l hS ho, above_reduction_eq_join_low l hB ho', ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (lowSup_le_pow ho))]
    exact lowSup_eq_of_le (le_inf le_sup_right (SubmoduleModel.Sub.map_le_iff_le_comap2.1 ((map_low_le t).trans le_sup_right)))
  reduction_prod S hS ho B hB ho' := l.above.injective <| by
    rw [above_reduction_eq_join_low l (T.sumMem S hS B hB) (sum_le_pow ho ho'), l.above_sum, above_reduction_eq_join_low l hS ho,
      above_reduction_eq_join_low l hB ho', joinShiftedUnit, joinShiftedUnit, joinShiftedUnit, SubmoduleModel.Sub.prod_sup, ← low_sum]
end Reduction13

theorem nonempty_rational_reduction (T : Closed2) (h : T.isTrivialScaling) : Nonempty (T.Reduction2 ℚ) :=
  (nonempty_lift_rat h).map reductionOfLift
theorem nonempty_prime_field_reduction (T : Closed2) (P : ℕ) [Fact P.Prime] (h : T.isPadicScaling P) :
    Nonempty (T.Reduction2 (ZMod P)) := (nonempty_lift_zmod P h).map reductionOfLift

namespace Reduction2
variable {T : Closed2} {K : Type} [Field K] (r : T.Reduction2 K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem reduce_origin_pow_eq_top : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, ho, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_unique (e ▸ r.ρ.monotone ho)
theorem rel_reduce_eq_rel_join_low {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.joinShiftedUnit 1 S') := by
  have add : T.rel (S ⊔ S') (low T ι) = T.rel S (T.joinShiftedUnit 1 S') + T.rel S' (low T ι) := by
    rw [← T.rel_sup_left, sup_assoc, T.rel_add (le_sup_right : low T ι ≤ S' ⊔ low T ι) le_sup_right,
      T.rel_sup_left, T.rel_sup_left, joinShiftedUnit]
  have fin : T.rel S (T.joinShiftedUnit 1 S') ≠ ∞ := ne_top_of_le_ne_top (rel_low_ne_top ho) (T.rel_anti_right S le_sup_right)
  rw [← ENNReal.toReal_eq_toReal_iff' (FiniteRankModel.rel_ne_top _ _) fin, ← r.M.rel_sup_left,
    FiniteRankModel.rel_toReal_eq_dim_sub le_sup_right, ← r.reduction_sup S hS ho S' hS' ho', r.dim_reduction _ ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.dim_reduction _ hS' ho', growthRate, growthRate, add, ENNReal.toReal_add fin (rel_low_ne_top ho'), add_sub_cancel_right]
private theorem reduce_bot : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  simpa using r.reduction_map (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι) bot_le
theorem reduce_matrix_span (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (SubmoduleModel.Sub.matrixCombination v V) = SubmoduleModel.Sub.matrixCombination (intMatrixCast K v) fun i => r.ρ (V i) := by
  classical
  suffices part : ∀ s : Finset κ, ∀ S, S = (s.sup fun i => SubmoduleModel.Sub.mapVector (fun j => v j i) (V i)) → S ∈ T.C ι ∧
      S ≤ T.o.pow ι ∧ r.ρ S = s.sup fun i => SubmoduleModel.Sub.mapVector (fun j => intMatrixCast K v j i) (r.ρ (V i)) from
    (part Finset.univ _ rfl).2.2
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun S e => e ▸ ⟨T.bot_mem' ι, bot_le, r.reduce_bot⟩
  | insert i s _ ih =>
    rintro _ rfl
    obtain ⟨hS, ho, e⟩ := ih _ rfl
    have hc := T.mapMem (Matrix.of fun j _ => v j i) _ (h i).1
    have ho' := map_le_pow_of_le (Matrix.of fun j _ => v j i) (h i).2
    rw [Finset.sup_insert, Finset.sup_insert, ← e]
    exact ⟨(T.C ι).sup_mem hc hS, sup_le ho' ho,
      (r.reduction_sup _ hc ho' _ hS ho).trans (congrArg (· ⊔ _) (r.reduction_map _ _ (h i).1 (h i).2))⟩

private theorem reduce_le_iff_le_join_low {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.ρ S ≤ r.ρ S' ↔ S ≤ T.joinShiftedUnit 1 S' :=
  ⟨fun h => T.strict ((r.rel_reduce_eq_rel_join_low hS ho hS' ho').symm.trans (r.M.rel_eq_zero_of_le h)),
    fun h => (r.ρ.monotone h).trans (r.reduction_join_shifted_unit S' hS' ho').le⟩

section GroupAction2
variable {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) (g : Γ) {S S' : T.Sub ι}

private theorem action_le_origin_pow (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  ((a.app_le_app_iff g hS base_pow_mem_closed).2 ho).trans (a.o g ι).le
private theorem action_low : a.app g (low T ι) = low T ι := by rw [a.scale2 g 1 _ base_pow_mem_closed, a.o]
private theorem action_join_low (hS : S ∈ T.C ι) : a.app g (T.joinShiftedUnit 1 S) = T.joinShiftedUnit 1 (a.app g S) := by
  rw [joinShiftedUnit, a.sup g S hS _ low_mem, action_low, joinShiftedUnit]
private theorem rank_action (hS : S ∈ T.C ι) : T.growthRate (a.app g S) = T.growthRate S := by
  rw [growthRate, growthRate, ← a.rel g S hS _ low_mem, action_low]

private theorem reduce_action_le_of_reduce_le (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  rw [r.reduce_le_iff_le_join_low (a.mem g S hS) (action_le_origin_pow a g hS ho) (a.mem g S' hS') (action_le_origin_pow a g hS' ho'), ← action_join_low a g hS',
    a.app_le_app_iff g hS (lowSup_mem hS')]
  exact (r.reduce_le_iff_le_join_low hS ho hS' ho').1 h

private def inducedAction (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem induced_action_reduce (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : r.inducedAction a g (r.ρ S) = r.ρ (a.app g S) :=
  let ⟨hS', ho', e⟩ := (r.surj (r.ρ S)).choose_spec
  le_antisymm (r.reduce_action_le_of_reduce_le a g hS' ho' hS ho e.le) (r.reduce_action_le_of_reduce_le a g hS ho hS' ho' e.ge)

private theorem induced_action_top : r.inducedAction a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.reduce_origin_pow_eq_top, r.induced_action_reduce a g base_pow_mem_closed le_rfl, a.o]
private theorem induced_action_bot : r.inducedAction a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.reduce_bot, r.induced_action_reduce a g (T.bot_mem' ι) bot_le, a.action_app_bot]
private theorem induced_action_sup (X Y : r.M.Sub ι) : r.inducedAction a g (X ⊔ Y) = r.inducedAction a g X ⊔ r.inducedAction a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.reduction_sup S hS ho S' hS' ho', r.induced_action_reduce a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'), r.induced_action_reduce a g hS ho,
    r.induced_action_reduce a g hS' ho', a.sup g S hS S' hS',
    r.reduction_sup _ (a.mem g S hS) (action_le_origin_pow a g hS ho) _ (a.mem g S' hS') (action_le_origin_pow a g hS' ho')]
private theorem induced_action_map_int_matrix (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.inducedAction a g (X.map (intMatrixCast K t)) = (r.inducedAction a g X).map (intMatrixCast K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.reduction_map t S hS ho, r.induced_action_reduce a g (T.mapMem t S hS) (map_le_pow_of_le t ho), r.induced_action_reduce a g hS ho, a.map g t S hS,
    r.reduction_map t _ (a.mem g S hS) (action_le_origin_pow a g hS ho)]
private theorem induced_action_inf_comap (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.inducedAction a g (X ⊓ Y.comap2 (intMatrixCast K t)) = r.inducedAction a g X ⊓ (r.inducedAction a g Y).comap2 (intMatrixCast K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.reduction_comap_inf t S hS ho B hB ho',
    r.induced_action_reduce a g (T.inf_comap t _ (lowSup_mem hS) _ (lowSup_mem hB)) (inf_le_of_left_le (lowSup_le_pow ho)), r.induced_action_reduce a g hS ho,
    r.induced_action_reduce a g hB ho', a.inf_comap g t _ (lowSup_mem hS) _ (lowSup_mem hB), action_join_low a g hS, action_join_low a g hB,
    r.reduction_comap_inf t _ (a.mem g S hS) (action_le_origin_pow a g hS ho) _ (a.mem g B hB) (action_le_origin_pow a g hB ho')]
private theorem induced_action_inf (X Y : r.M.Sub ι) : r.inducedAction a g (X ⊓ Y) = r.inducedAction a g X ⊓ r.inducedAction a g Y := by
  classical
  simpa using r.induced_action_inf_comap a g (1 : Matrix ι ι ℤ) X Y
private theorem induced_action_comap_int_matrix (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.inducedAction a g (Y.comap2 (intMatrixCast K t)) = (r.inducedAction a g Y).comap2 (intMatrixCast K t) := by
  simpa only [top_inf_eq, induced_action_top] using r.induced_action_inf_comap a g t ⊤ Y
end GroupAction2

theorem exists_induced_group_action (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) :
    ∃ b : SubmoduleModel.GroupAction2 Γ r.M.toSubmoduleModel,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), FiniteRankModel.relativeDimension (M := r.M) ((b.hom g).app ι B) = FiniteRankModel.relativeDimension B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {α β : Type} (t : Matrix α β K), ∃ t', intMatrixCast K t' = t := fun t =>
    ⟨t.map (Function.surjInv hK), Matrix.ext fun _ _ => Function.surjInv_eq hK _⟩
  refine ⟨⟨fun g => ⟨fun ι _ => ⟨⟨⟨r.inducedAction a g, r.induced_action_sup a g⟩, r.induced_action_inf a g⟩, r.induced_action_top a g, r.induced_action_bot a g⟩,
    fun t X => ?_, fun t X => ?_⟩, fun ι _ X => ?_, fun g h ι _ X => ?_⟩, fun g ι _ X => ?_,
    fun g ι _ S hS ho => r.induced_action_reduce a g hS ho⟩
  · obtain ⟨t, rfl⟩ := lift t
    exact r.induced_action_map_int_matrix a g t X
  · obtain ⟨t, rfl⟩ := lift t
    exact r.induced_action_comap_int_matrix a g t X
  all_goals obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  · exact (r.induced_action_reduce a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · change r.inducedAction a (g * h) _ = r.inducedAction a g (r.inducedAction a h _)
    rw [r.induced_action_reduce a _ hS ho, r.induced_action_reduce a h hS ho, r.induced_action_reduce a g (a.mem h S hS) (action_le_origin_pow a h hS ho), a.mul g h S hS]
  · change FiniteRankModel.relativeDimension (r.inducedAction a g _) = _
    rw [r.induced_action_reduce a g hS ho, r.dim_reduction _ (a.mem g S hS) (action_le_origin_pow a g hS ho), r.dim_reduction S hS ho, rank_action a g hS]
end Reduction2
end Closed2

end AuxiliaryTheory
