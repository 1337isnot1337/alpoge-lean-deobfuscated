/- Reading edition
Builds lifts of a closed subobject system over the integers by embedding an interval
model, verifies lattice, map and comap compatibility, and derives rational and prime-field
lifts under extra hypotheses.
-/

module

public import P.AdditionalResults.S.SingleModuleReexportI
public import P.Auxiliary.S.SubmoduleReindexingAndGradedPieces
public import P.Auxiliary.C.ClosedSubmoduleSubsystems
import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open SubmoduleModel SubmoduleModel.Sub

namespace LowerLift
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev low (T : Closed2) (ι : Type) [Fintype ι] : T.Sub ι := T.scale2 1 (T.o.pow ι)

theorem lower_left_block_mem_hom : low T ι ∈ T.C ι := T.tensorPow_mem 1 _ Closed2.base_pow_mem_closed
theorem low_le : low T ι ≤ T.o.pow ι := T.tensorPow_le 1 zero_le_one _ Closed2.base_pow_mem_closed
theorem base_mem_closed : T.o ∈ T.C Unit := pow_unit T.o ▸ Closed2.base_pow_mem_closed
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
    S.blockSum B ≤ T.o.pow (ι ⊕ κ) := (prod_mono2 ho ho').trans (pow_sum_eq_block_sum _).ge
theorem lowSup_mem {S : T.Sub ι} (hS : S ∈ T.C ι) : T.joinShiftedUnit 1 S ∈ T.C ι := (T.C ι).sup_mem hS lower_left_block_mem_hom
theorem lowSup_le_pow {S : T.Sub ι} (ho : S ≤ T.o.pow ι) : T.joinShiftedUnit 1 S ≤ T.o.pow ι := sup_le ho low_le
theorem lowSup_eq_of_le {S : T.Sub ι} (h : low T ι ≤ S) : T.joinShiftedUnit 1 S = S := sup_eq_left.2 h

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
theorem embed_le_power (X : l.M.Sub ι) : l.above X ≤ T.o.pow ι := ((l.range _).1 ⟨X, rfl⟩).2.2
theorem above_top : l.above (⊤ : l.M.Sub ι) = T.o.pow ι := by
  obtain ⟨X, hX⟩ := (l.range (T.o.pow ι)).2 ⟨Closed2.base_pow_mem_closed, LowerLift.low_le, le_rfl⟩
  exact le_antisymm (l.embed_le_power ⊤) (hX ▸ l.above.monotone le_top)
theorem above_bot : l.above (⊥ : l.M.Sub ι) = low T ι := by
  obtain ⟨X, hX⟩ := (l.range (low T ι)).2 ⟨lower_left_block_mem_hom, le_rfl, LowerLift.low_le⟩
  exact le_antisymm (hX ▸ l.above.monotone bot_le) (l.low_le ⊥)
theorem above_sup (X Y : l.M.Sub ι) : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := by
  obtain ⟨Z, hDataZ⟩ := (l.range (l.above X ⊔ l.above Y)).2
    ⟨(T.C ι).sup_mem (l.mem_hom_iff_intertwines X) (l.mem_hom_iff_intertwines Y), le_sup_of_le_left (l.low_le X), sup_le (l.embed_le_power X) (l.embed_le_power Y)⟩
  refine le_antisymm (hDataZ ▸ l.above.monotone (sup_le ?_ ?_))
    (sup_le (l.above.monotone le_sup_left) (l.above.monotone le_sup_right))
  exacts [l.above.le_iff_le.1 (hDataZ ▸ le_sup_left), l.above.le_iff_le.1 (hDataZ ▸ le_sup_right)]
theorem above_inf (X Y : l.M.Sub ι) : l.above (X ⊓ Y) = l.above X ⊓ l.above Y := by
  obtain ⟨Z, hDataZ⟩ := (l.range (l.above X ⊓ l.above Y)).2
    ⟨(T.C ι).inf_mem (l.mem_hom_iff_intertwines X) (l.mem_hom_iff_intertwines Y), le_inf (l.low_le X) (l.low_le Y), inf_le_of_left_le (l.embed_le_power X)⟩
  refine le_antisymm (le_inf (l.above.monotone inf_le_left) (l.above.monotone inf_le_right))
    (hDataZ ▸ l.above.monotone (le_inf ?_ ?_))
  exacts [l.above.le_iff_le.1 (hDataZ ▸ inf_le_left), l.above.le_iff_le.1 (hDataZ ▸ inf_le_right)]
theorem above_sum (X : l.M.Sub ι) (Y : l.M.Sub κ) :
    l.above (X.blockSum Y : l.M.Sub (ι ⊕ κ)) = (l.above X).blockSum (l.above Y) := by
  have cast : ∀ {α β : Type} (f : α → β), selectionMatrix R f = intMatrixCast R (selectionMatrix ℤ f) := fun f =>
    (selection_map (Int.castRingHom R) f).symm
  rw [prod_eq_inf_comap, above_inf, cast, cast, l.comap, l.comap, ← inf_inf_distrib_right, ← prod_eq_inf_comap,
    inf_eq_left.2 (sum_le_pow (l.embed_le_power X) (l.embed_le_power Y))]
theorem mass2 : l.M.mass2 = 1 := by
  rw [FiniteRankModel.mass2, l.size2, above_top, Closed2.saturated_origin_pow_growth_rate.2, Fintype.card_unit, Nat.cast_one]

def absorb_shift (l : Lift T ℤ) {N : FiniteRankModel.{0} R} (B : FiniteRankModel.ScalarExtensionEquiv l.M N) : Lift T R where
  M := N
  above := (B.app _).symm.toOrderEmbedding.trans l.above
  range S := (B.app _).symm.surjective.exists.symm.trans (l.range S)
  size2 X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    simpa [B.hDimPreserved] using l.size2 A
  map t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.map (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).map t ⊔ _
    rw [← B.mapCompat, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.map t A
  comap t X := by
    obtain ⟨A, rfl⟩ := (B.app _).surjective X
    change l.above ((B.app _).symm (Sub.comap2 (t.map (algebraMap ℤ R)) _)) = (l.above ((B.app _).symm _)).comap2 t ⊓ _
    rw [← B.comapComm, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]
    exact l.comap t A
end Lift

theorem lowOne_le_base : T.scale2 1 T.o ≤ T.o := T.tensorPow_le 1 zero_le_one _ base_mem_closed
theorem rel_lowOne_ne_top : T.rel T.o (T.scale2 1 T.o) ≠ ∞ := by
  simpa only [low, pow_unit] using rel_low_ne_top (le_refl (T.o.pow Unit))

abbrev intervalModel (T : Closed2) : FiniteRankModel.{0} ℤ := T.toStrictMeasuredSystem.exists_lattice_matrix_factorization T.o (T.scale2 1 T.o) lowOne_le_base rel_lowOne_ne_top

def embedInterval : (intervalModel T).Sub ι ↪o T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => (DimensionConstructions.up ι).symm (StrictMeasuredSystem.lift X)) fun _ _ =>
    (DimensionConstructions.up ι).symm.le_iff_le.trans StrictMeasuredSystem.lift_le_lift_iff

theorem up_embedInterval (X : (intervalModel T).Sub ι) : DimensionConstructions.up ι (embedInterval X) = StrictMeasuredSystem.lift X := (DimensionConstructions.up ι).apply_symm_apply _
theorem embedInterval_inf (X Y : (intervalModel T).Sub ι) : embedInterval (X ⊓ Y) = embedInterval X ⊓ embedInterval Y :=
  (congrArg (DimensionConstructions.up ι).symm (StrictMeasuredSystem.lift_inf3 X Y)).trans ((DimensionConstructions.up ι).symm.map_inf _ _)
theorem embedInterval_sup (X Y : (intervalModel T).Sub ι) : embedInterval (X ⊔ Y) = embedInterval X ⊔ embedInterval Y :=
  (congrArg (DimensionConstructions.up ι).symm (StrictMeasuredSystem.lift_sup2 X Y)).trans ((DimensionConstructions.up ι).symm.map_sup _ _)
theorem embedInterval_bot : embedInterval (⊥ : (intervalModel T).Sub ι) = low T ι :=
  (DimensionConstructions.up ι).symm_apply_eq.2 <| StrictMeasuredSystem.lift_bot2.trans <| by rw [low_eq_pow, DimensionConstructions.up_pow_eq_replicate]
theorem embedInterval_top : embedInterval (⊤ : (intervalModel T).Sub ι) = T.o.pow ι :=
  (DimensionConstructions.up ι).symm_apply_eq.2 <| StrictMeasuredSystem.lift_top3.trans <| by rw [DimensionConstructions.up_pow_eq_replicate]
theorem embedInterval_map (t : Matrix κ ι ℤ) (X : (intervalModel T).Sub ι) :
    embedInterval (X.map t : (intervalModel T).Sub κ) = (embedInterval X).map t ⊔ low T κ :=
  (DimensionConstructions.up κ).symm_apply_eq.2 <| (StrictMeasuredSystem.lift_map2 t X).trans <| by
    rw [OrderIso.map_sup, DimensionConstructions.up_map, low_eq_pow, DimensionConstructions.up_pow_eq_replicate, up_embedInterval]
theorem embedInterval_comap (t : Matrix κ ι ℤ) (X : (intervalModel T).Sub κ) :
    embedInterval (X.comap2 t : (intervalModel T).Sub ι) = (embedInterval X).comap2 t ⊓ T.o.pow ι :=
  (DimensionConstructions.up ι).symm_apply_eq.2 <| (StrictMeasuredSystem.lift_comap t X).trans <| by
    rw [OrderIso.map_inf, DimensionConstructions.up_comap, DimensionConstructions.up_pow_eq_replicate, up_embedInterval]
theorem rel_embedInterval (X Y : (intervalModel T).Sub ι) : T.rel (embedInterval X) (embedInterval Y) = (intervalModel T).rel X Y := by
  rw [← DimensionConstructions.rel_up T.toMeasuredSystem, up_embedInterval, up_embedInterval]
  rfl
theorem exists_embedInterval_eq {S : T.Sub ι} (h : low T ι ≤ S) (ho : S ≤ T.o.pow ι) : ∃ X : (intervalModel T).Sub ι, embedInterval X = S :=
  ⟨StrictMeasuredSystem.upper_companion lowOne_le_base rel_lowOne_ne_top (DimensionConstructions.up ι S), (DimensionConstructions.up ι).symm_apply_eq.2 <| (DimensionConstructions.quotientEmbed_quotientOf_up lowOne_le_base S).trans <|
    by rw [inf_eq_left.2 ho, ← low_eq_pow, sup_eq_left.2 h]⟩

private theorem mem_of_eq {S S' : T.Sub ι} (e : S = S') (h : S' ∈ T.C ι) : S ∈ T.C ι := e ▸ h

theorem closedFamily_admissible : IsClosedFamily (M := (intervalModel T).toSubmoduleModel) fun ι _ => {X | embedInterval X ∈ T.C ι} where
  bot _ _ := mem_of_eq embedInterval_bot lower_left_block_mem_hom
  inf {ι} _ X Y hX hY := mem_of_eq (embedInterval_inf X Y) ((T.C ι).inf_mem hX hY)
  sup {ι} _ X Y hX hY := mem_of_eq (embedInterval_sup X Y) ((T.C ι).sup_mem hX hY)
  map {_ κ} _ _ t X hX := mem_of_eq (embedInterval_map t X) ((T.C κ).sup_mem (T.mapMem t _ hX) lower_left_block_mem_hom)
  comap t X hX :=
    mem_of_eq ((embedInterval_comap t X).trans (inf_comm _ _)) (T.inf_comap t _ Closed2.base_pow_mem_closed _ hX)

theorem limitClosure_subset (ι : Type) [Fintype ι] :
    ValuedLattice.valClosure (L := (intervalModel T).Sub ι) {X | embedInterval X ∈ T.C ι} ⊆ {X | embedInterval X ∈ T.C ι} := by
  intro X hX
  choose Y hY d using fun n : ℕ => hX (1 / (n + 1)) Nat.one_div_pos_of_nat
  refine T.baseLe ι (T.closed (fun n => embedInterval (Y n)) _ (fun n => ?_) ?_)
  · have h := T.supShiftedOriginMem 1 _ (hY n)
    rwa [sup_eq_left.2 (embedInterval_bot.ge.trans (embedInterval.monotone bot_le))] at h
  · have lim := ENNReal.tendsto_ofReal (squeeze_zero (fun n => ValuedLattice.valDist_nonneg X (Y n)) (fun n => (d n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [ENNReal.ofReal_zero] at lim
    refine lim.congr fun n => ?_
    rw [rel_embedInterval, rel_embedInterval, FiniteRankModel.rel_eq_ofReal, FiniteRankModel.rel_eq_ofReal, ValuedLattice.valDist_comm, ValuedLattice.valDist_eq_rel_add_rel,
      ENNReal.ofReal_add (ValuedLattice.rel_nonneg ..) (ValuedLattice.rel_nonneg ..)]

theorem nonempty_lift_int (T : Closed2) : Nonempty (Lift T ℤ) := by
  refine ⟨FiniteRankModel.of_dist_le2 _ (FiniteRankModel.subsystem_isStrictCompleteFinite closedFamily_admissible limitClosure_subset), fun {ι} _ => OrderEmbedding.ofMapLEIff
    (fun X => embedInterval (closedFamily_admissible.genericFiberProjection.app ι X)) fun _ _ => embedInterval.le_iff_le, fun {ι} _ S => ⟨?_, fun ⟨hS, h, ho⟩ => ?_⟩,
    fun X => ?_, fun t X => embedInterval_map t (closedFamily_admissible.genericFiberProjection.app _ X), fun t X => embedInterval_comap t (closedFamily_admissible.genericFiberProjection.app _ X)⟩
  · rintro ⟨X, rfl⟩
    exact ⟨closedFamily_admissible.range_projection_eq.le ⟨X, rfl⟩, embedInterval_bot.ge.trans (embedInterval.monotone bot_le),
      (embedInterval.monotone le_top).trans embedInterval_top.le⟩
  · obtain ⟨X, rfl⟩ := exists_embedInterval_eq h ho
    obtain ⟨Y, rfl⟩ := closedFamily_admissible.range_projection_eq.ge (show X ∈ {X | embedInterval X ∈ T.C ι} from hS)
    exact ⟨Y, rfl⟩
  · rw [Closed2.growthRate, ← low, ← embedInterval_bot]
    exact congrArg ENNReal.toReal (rel_embedInterval _ _).symm

theorem Lift.above_scalar_map (l : Lift T ℤ) (q : ℤ) : l.above (Sub.map (Matrix.of fun _ _ : Unit => q) ⊤) =
    (T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ)) ⊔ low T Unit := by
  have e : (Matrix.of fun _ _ : Unit => q) = q • (1 : Matrix Unit Unit ℤ) := by ext; simp
  rw [e, ← l.above_top]
  exact l.map _ ⊤

theorem nonempty_lift_rat (h : T.isTrivialScaling) : Nonempty (Lift T ℚ) := by
  obtain ⟨l⟩ := nonempty_lift_int T
  obtain ⟨N, ⟨B⟩⟩ := FiniteRankModel.exists_scalarExtension_rat l.M fun q hq => by
    have jet_block_map_eq_top : Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit) = ⊤ := l.above.injective <| by
      rw [l.above_scalar_map, h _ Closed2.base_pow_mem_closed q hq, l.above_top, sup_eq_left.2 low_le]
    have e := FiniteRankModel.dim_eq_map_add_ker (Matrix.of fun _ _ : Unit => q) (⊤ : l.M.Sub Unit)
    rw [jet_block_map_eq_top, top_inf_eq, left_eq_add] at e
    exact (FiniteRankModel.eq_of_le_of_dim_le bot_le (e.trans FiniteRankModel.dim_bot.symm).le).symm
  exact ⟨l.absorb_shift B⟩

theorem nonempty_lift_zmod (P : ℕ) [hP : Fact P.Prime] (h : T.isPadicScaling P) : Nonempty (Lift T (ZMod P)) := by
  obtain ⟨l⟩ := nonempty_lift_int T
  obtain ⟨N, ⟨B⟩⟩ := FiniteRankModel.exists_scalarExtension_zmod l.M P <| l.above.injective <| by
    rw [l.above_scalar_map, h _ Closed2.base_pow_mem_closed P (Int.natCast_ne_zero.2 hP.out.ne_zero), padicValInt_self, Nat.cast_one,
      l.above_bot, sup_idem]
  exact ⟨l.absorb_shift B⟩
end LowerLift

end AuxiliaryTheory
