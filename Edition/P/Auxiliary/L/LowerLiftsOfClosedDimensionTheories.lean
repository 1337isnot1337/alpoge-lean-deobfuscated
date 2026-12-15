/- Reading edition
Defines the lowest tensor-power subobject of a closed theory and Lift structures embedding
a dimension theory between it and the base power, builds an integer interval model, and
derives rational and mod-p lifts.
-/

module
public import P.Analytic.S.SingleModuleReexportI
public import P.Auxiliary.K.KroneckerReindexAndBlockLemmas
public import P.Auxiliary.C.ClosedFamilyRestrictedSubsystem
import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open SubmoduleModel SubmoduleModel.Sub

namespace LowerBlock
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : Closed2) (ι : Type) [Fintype ι] : T.Sub ι := T.scale2 1 (T.o.pow ι)

theorem low_mem : low T ι ∈ T.C ι := T.tensorPow_mem 1 _ Closed2.base_pow_mem_closed
theorem low_le : low T ι ≤ T.o.pow ι := T.pow_le_pow_of_le 1 zero_le_one _ Closed2.base_pow_mem_closed
theorem base_mem_closed : T.o ∈ T.C Unit := Closed2.pow_unit T.o ▸ Closed2.base_pow_mem_closed
theorem low_eq_pow : low T ι = (T.scale2 1 T.o).pow ι := Closed2.shift_pow 1 base_mem_closed
theorem map_low_le (t : Matrix κ ι ℤ) : (low T ι).map t ≤ low T κ := by
  rw [low_eq_pow, low_eq_pow]
  exact map_pow_le t _
theorem low_sum : low T (ι ⊕ κ) = (low T ι).blockSum (low T κ) := by
  rw [low_eq_pow, low_eq_pow, low_eq_pow, pow_sum_eq_block_sum]
theorem rel_low_ne_top {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.rel S (low T ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (Closed2.shift_mem_lattice 1 (T.base_mem_closed ι))).2 (T.rel_mono_left ho _)
theorem map_le_pow_of_le (t : Matrix κ ι ℤ) {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (map_mono2 t ho).trans (map_pow_le t _)
theorem sum_le_pow {S : T.Sub ι} {B : T.Sub κ} (ho : S ≤ T.o.pow ι) (ho' : B ≤ T.o.pow κ) :
    S.blockSum B ≤ T.o.pow (ι ⊕ κ) :=
  (prod_mono2 ho ho').trans_eq (pow_sum_eq_block_sum _).symm
theorem lowSup_mem {S : T.Sub ι} (hS : S ∈ T.C ι) : T.joinShiftedUnit 1 S ∈ T.C ι := (T.C ι).sup_mem hS low_mem
theorem lowSup_le_pow {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.joinShiftedUnit 1 S ≤ T.o.pow ι := sup_le ho low_le
theorem lowSup_eq_of_le {S : T.Sub ι} (h : low T ι ≤ S) : T.joinShiftedUnit 1 S = S := sup_eq_left.2 h

omit [Fintype ι] [Fintype κ] in
private theorem intMatrixCast_int (t : Matrix κ ι ℤ) : intMatrixCast ℤ t = t := Matrix.ext fun _ _ => by simp [intMatrixCast]

omit [Fintype ι] [Fintype κ] in
private theorem intMatrixCast_map_algebraMap2 {R : Type} [CommRing R] (t : Matrix κ ι ℤ) :
    (intMatrixCast ℤ t).map (algebraMap ℤ R) = intMatrixCast R t := Matrix.ext fun _ _ => by simp [intMatrixCast]

structure Lift (T : Closed2) (R : Type) [CommRing R] where
  M : FiniteRankModel.{0} R
  above : ∀ {ι : Type} [Fintype ι], M.Sub ι ↪o T.Sub ι
  range : ∀ {ι} [Fintype ι] (S : T.Sub ι), (∃ X, above X = S) ↔ S ∈ T.C ι ∧ low T ι ≤ S ∧ S ≤ T.o.pow ι
  size2 : ∀ {ι} [Fintype ι] (X : M.Sub ι), FiniteRankModel.size2 X = T.growthRate (above X)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub ι),
    above (X.map (intMatrixCast R t)) = (above X).map t ⊔ low T κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
    above (X.comap2 (intMatrixCast R t)) = (above X).comap2 t ⊓ T.o.pow ι

namespace Lift
variable {R : Type} [CommRing R] (l : Lift T R)

theorem mem_hom_iff_intertwines (X : l.M.Sub ι) : l.above X ∈ T.C ι := ((l.range _).1 ⟨X, rfl⟩).1
theorem low_le (X : l.M.Sub ι) : low T ι ≤ l.above X := ((l.range _).1 ⟨X, rfl⟩).2.1
theorem above_le_pow (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem above_top : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, e⟩ := (l.range (T.o.pow ι)).2 ⟨Closed2.base_pow_mem_closed, LowerBlock.low_le, le_rfl⟩
  refine (l.above_le_pow ⊤).antisymm ?_
  rw [← e]
  exact l.above.monotone le_top
theorem above_bot : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, e⟩ := (l.range (low T ι)).2 ⟨low_mem, le_rfl, LowerBlock.low_le⟩
  refine le_antisymm ?_ (l.low_le ⊥)
  rw [← e]
  exact l.above.monotone bot_le
theorem above_sup (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).sup_mem (l.mem_hom_iff_intertwines X) (l.mem_hom_iff_intertwines Y), le_sup_of_le_left (l.low_le X),
    sup_le (l.above_le_pow X) (l.above_le_pow Y)⟩
  refine le_antisymm ?_ (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  rw [← e]
  exact l.above.monotone (sup_le (l.above.le_iff_le.1 (e ▸ le_sup_left)) (l.above.le_iff_le.1 (e ▸ le_sup_right)))
theorem above_inf (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, e⟩ := (l.range _).2 ⟨(T.C ι).inf_mem (l.mem_hom_iff_intertwines X) (l.mem_hom_iff_intertwines Y), le_inf (l.low_le X) (l.low_le Y),
    inf_le_of_left_le (l.above_le_pow X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right)) ?_
  rw [← e]
  exact l.above.monotone (le_inf (l.above.le_iff_le.1 (e ▸ inf_le_left)) (l.above.le_iff_le.1 (e ▸ inf_le_right)))
theorem above_sum (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.blockSum Y : l.M.Sub (ι ⊕ κ)) = (l.above X).blockSum (l.above Y) := by
  have hs : ∀ {α β : Type} (f : α → β), intMatrixCast R (selectionMatrix ℤ f) = selectionMatrix R f := fun f =>
    Matrix.ext fun _ _ => by simp only [intMatrixCast, selectionMatrix, Matrix.map_apply]; split_ifs <;> simp
  rw [prod_eq_inf_comap, ← hs, ← hs, l.above_inf, l.comap, l.comap, inf_inf_inf_comm, inf_idem, prod_eq_inf_comap,
    inf_eq_left.2 (prod_eq_inf_comap (l.above X) (l.above Y) ▸ sum_le_pow (l.above_le_pow X) (l.above_le_pow Y))]
theorem mass2 : l.M.mass2 = 1 := by
  rw [FiniteRankModel.mass2, l.size2, l.above_top, Closed2.saturated_origin_pow_growth_rate.2]
  simp

def absorb_shift (l : Lift T ℤ) {N : FiniteRankModel.{0} R} (B : FiniteRankModel.ScalarExtensionEquiv l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := ⟨fun ⟨X, e⟩ => (l.range S).1 ⟨_, e⟩, fun h => let ⟨X, e⟩ := (l.range S).2 h
    ⟨B.app _ X, by simpa using e⟩⟩
  size2 X := by
    have e := B.hDimPreserved _ ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply] at e
    exact e.trans (l.size2 _)
  map t X := by
    have e := B.mapComm (intMatrixCast ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, intMatrixCast_map_algebraMap2] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.map]
  comap t X := by
    have e := B.comapComm (intMatrixCast ℤ t) ((B.app _).symm X)
    rw [OrderIso.apply_symm_apply, intMatrixCast_map_algebraMap2] at e
    simp only [RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding, ← e,
      OrderIso.symm_apply_apply, l.comap]
end Lift

theorem lowOne_le_base : T.scale2 1 T.o ≤ T.o := T.pow_le_pow_of_le 1 zero_le_one _ base_mem_closed
theorem rel_lowOne_ne_top : T.rel T.o (T.scale2 1 T.o) ≠ ∞ := by
  have h := rel_low_ne_top (T := T) (S := T.o.pow Unit) le_rfl
  rwa [low_eq_pow, Closed2.pow_unit, Closed2.pow_unit] at h

abbrev full2 (T : Closed2) : FiniteRankModel.{0} ℤ := T.toStrictMeasuredSystem.exists_lattice_matrix_factorization T.o (T.scale2 1 T.o) lowOne_le_base rel_lowOne_ne_top

def embedInterval : (full2 T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (SubobjectBounds.up ι).symm (StrictMeasuredSystem.lift X)) fun _ _ =>
    (SubobjectBounds.up ι).symm.le_iff_le.trans StrictMeasuredSystem.lift_le_lift_iff

theorem up_embedInterval (X : (full2 T).Sub ι) : SubobjectBounds.up ι (embedInterval X) = StrictMeasuredSystem.lift X :=
  (SubobjectBounds.up ι).apply_symm_apply _
theorem embed_interval_inf (X Y : (full2 T).Sub ι) : embedInterval (X ⊓ Y) = embedInterval X ⊓ embedInterval Y :=
  (SubobjectBounds.up ι).injective (by rw [OrderIso.map_inf, up_embedInterval, up_embedInterval, up_embedInterval, StrictMeasuredSystem.lift_inf3])
theorem embed_interval_sup (X Y : (full2 T).Sub ι) : embedInterval (X ⊔ Y) = embedInterval X ⊔ embedInterval Y :=
  (SubobjectBounds.up ι).injective (by rw [OrderIso.map_sup, up_embedInterval, up_embedInterval, up_embedInterval, StrictMeasuredSystem.lift_sup2])
theorem embed_interval_bot : embedInterval (⊥ : (full2 T).Sub ι) = low T ι :=
  (SubobjectBounds.up ι).injective (by rw [up_embedInterval, StrictMeasuredSystem.lift_bot2, low_eq_pow, SubobjectBounds.up_pow_eq_replicate])
theorem embed_interval_top : embedInterval (⊤ : (full2 T).Sub ι) = T.o.pow ι :=
  (SubobjectBounds.up ι).injective (by rw [up_embedInterval, StrictMeasuredSystem.lift_top3, SubobjectBounds.up_pow_eq_replicate])
theorem embed_interval_map (t : Matrix κ ι ℤ) (X : (full2 T).Sub ι) :
    embedInterval (X.map t : (full2 T).Sub κ) = (embedInterval X).map t ⊔ low T κ :=
  (SubobjectBounds.up κ).injective (by
    rw [up_embedInterval, StrictMeasuredSystem.lift_map2, OrderIso.map_sup, SubobjectBounds.up_map, up_embedInterval, low_eq_pow, SubobjectBounds.up_pow_eq_replicate])
theorem embed_interval_comap (t : Matrix κ ι ℤ) (X : (full2 T).Sub κ) :
    embedInterval (X.comap2 t : (full2 T).Sub ι) = (embedInterval X).comap2 t ⊓ T.o.pow ι :=
  (SubobjectBounds.up ι).injective (by
    rw [up_embedInterval, StrictMeasuredSystem.lift_comap, OrderIso.map_inf, SubobjectBounds.up_comap, up_embedInterval, SubobjectBounds.up_pow_eq_replicate])
theorem rel_embed_interval (X Y : (full2 T).Sub ι) : T.rel (embedInterval X) (embedInterval Y) = (full2 T).rel X Y := by
  rw [← SubobjectBounds.rel_up T.toMeasuredSystem (embedInterval X) (embedInterval Y), up_embedInterval, up_embedInterval]
  rfl
theorem exists_embedInterval_eq {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (full2 T).Sub ι, embedInterval X = S := by
  refine ⟨StrictMeasuredSystem.upper_companion (M := T.toStrictMeasuredSystem) lowOne_le_base rel_lowOne_ne_top (SubobjectBounds.up ι S), (SubobjectBounds.up ι).injective ?_⟩
  rw [up_embedInterval, StrictMeasuredSystem.lift_project, inf_eq_left.2, sup_eq_left.2]
  · rw [← SubobjectBounds.up_pow_eq_replicate, ← low_eq_pow]
    exact (SubobjectBounds.up ι).monotone h
  · rw [← SubobjectBounds.up_pow_eq_replicate]
    exact (SubobjectBounds.up ι).monotone ho

theorem is_closed_family_weight_level_set : IsClosedFamily (M := (full2 T).toSubmoduleModel) fun ι _ => {X | embedInterval X ∈ T.C ι} where
  bot _ _ := by rw [Set.mem_ofPred_eq, embed_interval_bot]; exact low_mem
  inf hA hB := by rw [Set.mem_ofPred_eq, embed_interval_inf]; exact (T.C _).inf_mem hA hB
  sup hA hB := by rw [Set.mem_ofPred_eq, embed_interval_sup]; exact (T.C _).sup_mem hA hB
  map t _ hA := by rw [Set.mem_ofPred_eq, embed_interval_map]; exact (T.C _).sup_mem (T.mapMem t _ hA) low_mem
  comap t _ hB := by
    rw [Set.mem_ofPred_eq, embed_interval_comap, inf_comm]
    exact T.inf_comap t _ Closed2.base_pow_mem_closed _ hB

theorem limitClosure_subset (ι : Type) [Fintype ι] :
    ValuedLattice.valClosure (L := (full2 T).Sub ι) {X | embedInterval X ∈ T.C ι} ⊆ {X | embedInterval X ∈ T.C ι} := by
  intro X hX
  choose Y hY hd using fun n : ℕ => hX (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine T.closure3 ι (T.closed (fun n => embedInterval (Y n)) _ (fun n => ?_) ?_)
  · have hw := T.supShiftedOriginMem 1 _ (hY n)
    rwa [sup_eq_left.2 (embed_interval_bot.symm.trans_le (embedInterval.monotone bot_le))] at hw
  · have e : ∀ n, ENNReal.ofReal (ValuedLattice.dist2 X (Y n)) =
        T.rel (embedInterval (Y n)) (embedInterval X) + T.rel (embedInterval X) (embedInterval (Y n)) := fun n => by
      rw [rel_embed_interval, rel_embed_interval, FiniteRankModel.rel_eq_ofReal, FiniteRankModel.rel_eq_ofReal,
        ← ENNReal.ofReal_add (ValuedLattice.rel_nonneg _ _) (ValuedLattice.rel_nonneg _ _), ValuedLattice.valDist_eq_rel_add_rel, add_comm]
    have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => ValuedLattice.valDist_nonneg X (Y n))
      (fun n => (hd n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    exact lim.congr e

theorem nonempty_lift_int (T : Closed2) : Nonempty (Lift T ℤ) := by
  let h := is_closed_family_weight_level_set (T := T)
  refine ⟨{ M := FiniteRankModel.of_dist_le2 _ (FiniteRankModel.subsystem_isStrictCompleteFinite h limitClosure_subset)
            above := OrderEmbedding.ofMapLEIff (fun X => embedInterval (h.genericFiberProjection.app _ X)) fun _ _ =>
              embedInterval.le_iff_le.trans ⟨fun l _ hx => l hx, fun l _ hx => l hx⟩
            range := fun S => ⟨?_, ?_⟩
            size2 := fun X => ?_
            map := fun t X => ?_
            comap := fun t X => ?_ }⟩
  · rintro ⟨X, rfl⟩
    refine ⟨h.range_projection_eq.le ⟨X, rfl⟩, ?_, ?_⟩
    · rw [← embed_interval_bot]
      exact embedInterval.monotone bot_le
    · rw [← embed_interval_top]
      exact embedInterval.monotone le_top
  · rintro ⟨hS, hl, ho⟩
    obtain ⟨Y, rfl⟩ := exists_embedInterval_eq hl ho
    obtain ⟨X, e⟩ := h.range_projection_eq.ge (show Y ∈ {X | embedInterval X ∈ T.C _} from hS)
    exact ⟨X, congrArg embedInterval e⟩
  · have e := rel_embed_interval (h.genericFiberProjection.app _ X) ⊥
    rw [embed_interval_bot] at e
    show ((full2 T).rel (h.genericFiberProjection.app _ X) (h.genericFiberProjection.app _ ⊥)).toReal = (T.rel (embedInterval (h.genericFiberProjection.app _ X)) (low T _)).toReal
    rw [e, h.genericFiberProjection.app_bot]
  · show embedInterval (h.genericFiberProjection.app _ (X.map (intMatrixCast ℤ t))) = (embedInterval (h.genericFiberProjection.app _ X)).map t ⊔ low T _
    rw [h.genericFiberProjection.mapComm, intMatrixCast_int, embed_interval_map]
  · show embedInterval (h.genericFiberProjection.app _ (X.comap2 (intMatrixCast ℤ t))) = (embedInterval (h.genericFiberProjection.app _ X)).comap2 t ⊓ T.o.pow _
    rw [h.genericFiberProjection.comapComm, intMatrixCast_int, embed_interval_comap]

theorem Lift.above_scalar_map (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = intMatrixCast ℤ (q • (1 : Matrix Unit Unit ℤ)) :=
    Matrix.ext fun i j => by
    cases i
    cases j
    simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Int.cast_id,
      Matrix.of_apply]
  rw [e, l.map, l.above_top]

theorem nonempty_lift_rat (h : T.isTrivialScaling) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := nonempty_lift_int T
  obtain ⟨N, ⟨B⟩⟩ := FiniteRankModel.exists_scalarExtension_rat l.M fun n hn => by
    have hMapTopEqTop : (⊤ : l.M.Sub Unit).map (Matrix.of fun _ _ : Unit => n) = ⊤ := l.above.injective (by
      rw [l.above_scalar_map, h _ (Closed2.base_pow_mem_closed (ι := Unit)) n hn, sup_eq_left.2 LowerBlock.low_le, l.above_top])
    have split := FiniteRankModel.dim_eq_map_add_ker (Matrix.of fun _ _ : Unit => n) (⊤ : l.M.Sub Unit)
    rw [hMapTopEqTop, top_inf_eq] at split
    exact (FiniteRankModel.eq_of_le_of_dim_le bot_le (by rw [FiniteRankModel.dim_bot]; linarith)).symm
  exact ⟨l.absorb_shift B⟩

theorem nonempty_lift_zmod (P : ℕ) [hP : Fact P.Prime] (h : T.isPadicScaling P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := nonempty_lift_int T
  have hP0 : (P : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hP.out.ne_zero
  obtain ⟨N, ⟨B⟩⟩ := FiniteRankModel.exists_scalarExtension_zmod l.M P (l.above.injective (by
    rw [l.above_scalar_map, h _ (Closed2.base_pow_mem_closed (ι := Unit)) _ hP0, padicValInt.self hP.out.one_lt, Nat.cast_one,
      l.above_bot]
    exact sup_idem _))
  exact ⟨l.absorb_shift B⟩
end LowerBlock

end AuxiliaryTheory
