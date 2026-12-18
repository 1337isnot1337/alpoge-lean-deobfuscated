/- Reading edition
At unit mass, lifts have relative volume equal to the first moment. First-moment modularity
gives meet lifts and step-zero bounds when the join moment is at most the join volume.
-/

module

public import P.Auxiliary.P.PlaceEmbeddingFromRankData
public import P.Auxiliary.B.BlockSpansAndShiftedUnitJoins
import P.Auxiliary.F.FiltrationFirstMomentIntegrals

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AuxiliaryTheory

theorem Filtration2.degree_sup_add_degree_inf {L : Type*} [CompleteValuedLattice L] (y y' : Filtration2 L) :
    (y ⊔ y').firstMoment + (y ⊓ y').firstMoment = y.firstMoment + y'.firstMoment := by
  simp only [Filtration2.firstMoment_eq_integral]
  rw [← integral_add (Filtration2.integrable_val_step_sub _) (Filtration2.integrable_val_step_sub _),
    ← integral_add (Filtration2.integrable_val_step_sub _) (Filtration2.integrable_val_step_sub _)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Filtration2.step_sup, Filtration2.step_inf]
  linarith [ValuedLattice.val_sup_add_val_inf2 (y.step a) (y'.step a)]

theorem Filtration2.sup_inf_zero_distrib {L : Type*} [CompleteValuedLattice L] (y y' : Filtration2 L) : (y ⊔ y') ⊓ 0 =
    y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a
  simp only [Filtration2.step_sup, Filtration2.step_inf, Filtration2.zero_step]
  split_ifs <;> simp

namespace Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem isClosedLUB.unique2 {s : Set (T.Sub ι)} (h : T.isClosedLUB s S) (h' : T.isClosedLUB s S') : S = S' :=
  le_antisymm (h.2.2 S' h'.1 h'.2.1) (h'.2.2 S h.1 h.2.1)

private theorem volume_sup_add_inf_of_mem (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toMeasuredLattice.relativeVolume (S ⊔ S') + T.toMeasuredLattice.relativeVolume (S ⊓ S') = T.toMeasuredLattice.relativeVolume S +
        T.toMeasuredLattice.relativeVolume S' :=
  MeasuredLattice.volume_sup_add_inf ⟨S, hS⟩ ⟨S', hS'⟩
end Closed2

namespace PlaceEmbedding
variable {M : FiniteRankModel.{0} ℚ} {T : Closed2} (b : PlaceEmbedding M T)

def IsFiltrationLift (y : M.F) (n : T.Sub Unit) : Prop := T.isClosedLUB (Set.range fun β => T.scale2 (-β) (b.placeImage (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

private theorem placeImage_mem_closed (S : M.Sub Unit) : b.placeImage S ∈ T.C Unit := (b.pure S).1.1

theorem IsFiltrationLift.le (h : b.IsFiltrationLift y n) (β : ℝ) : T.scale2 (-β) (b.placeImage (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem IsFiltrationLift.lift_step_zero_le (h : b.IsFiltrationLift y n) : b.placeImage (y.step 0) ≤ n := by
  simpa only [neg_zero, Closed2.shift_zero (placeImage_mem_closed _)] using h.le 0

theorem IsFiltrationLift.mono (h : b.IsFiltrationLift y n) (h' : b.IsFiltrationLift y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 _ h'.1 <| Set.forall_mem_range.2 fun β =>
    ((Closed2.scale_le_scale_iff _ (placeImage_mem_closed _) (placeImage_mem_closed _)).2 (b.placeImage.mono (le β))).trans (h'.le β)

theorem IsFiltrationLift.translate2 (h : b.IsFiltrationLift y n) (c : ℝ) : b.IsFiltrationLift (y.translate2 c) (T.scale2 (-c) n) := by
  have term : ∀ β, T.scale2 (-(β + c)) (b.placeImage ((y.translate2 c).step (β + c))) =
      T.scale2 (-c) (T.scale2 (-β) (b.placeImage (y.step β))) := fun β => by
    rw [Filtration2.step_translate, add_sub_cancel_right, ← Closed2.shift_add5 _ _ (placeImage_mem_closed _), neg_add, add_comm]
  refine ⟨T.scale_mem _ _ h.1, ?_, fun B hB up => ?_⟩
  · refine Set.forall_mem_range.2 ((add_right_surjective c).forall.2 fun β => ?_)
    rw [term]
    exact (Closed2.scale_le_scale_iff _ (T.scale_mem _ _ (placeImage_mem_closed _)) h.1).2 (h.le β)
  · have back : B = T.scale2 (-c) (T.scale2 c B) := by rw [← Closed2.shift_add5 _ _ hB, neg_add_cancel, Closed2.shift_zero hB]
    have hBSpec := T.scale_mem c B hB
    rw [back, Closed2.scale_le_scale_iff _ h.1 hBSpec]
    refine h.2.2 _ hBSpec (Set.forall_mem_range.2 fun    β => ?_)
    rw [← Closed2.scale_le_scale_iff (-c) (T.scale_mem _ _ (placeImage_mem_closed    _)) hBSpec, ← back, ← term]
    exact up _ ⟨β + c, rfl⟩

variable (hm : M.mass2 = 1)
include hm

theorem zero_has_lift : b.IsFiltrationLift 0 T.o := by
  have ho : T.o ∈ T.C Unit := SubmoduleModel.Sub.pow_unit T.o ▸ Closed2.base_pow_mem_closed
  have top : b.placeImage (⊤ : M.Sub Unit) = T.o := (b.lift_top2 hm).trans (SubmoduleModel.Sub.pow_unit _)
  refine ⟨ho, Set.forall_mem_range.2 fun β => ?_, fun B _ up => ?_⟩
  · rw [Filtration2.zero_step]
    split_ifs with hβ
    · rw [top]
      exact T.scale_le_self _ (neg_nonneg.2 hβ) _ ho
    · rw [b.lift_bot, Closed2.shift_bot]
      exact bot_le
  · simpa only [Filtration2.zero_step, le_refl, ite_true, top, neg_zero, Closed2.shift_zero ho] using up _ ⟨0, rfl⟩

variable (b) in
theorem exists_envelope_volume_eq_degree (y : M.F) : ∃ n ∈ T.L Unit, b.IsFiltrationLift y n ∧
    T.toMeasuredLattice.relativeVolume n = y.firstMoment := by
  have mass : mass2 (M.Sub Unit) = 1 := hm
  have e : (fun β => T.growthRate (b.placeImage (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then AuxiliaryTheory.mass2 (M.Sub Unit) else 0 := by
    simp only [(b.pure _).2, Fintype.card_unit, Nat.cast_one, mass, FiniteRankModel.val_eq_dim]
  rw [Filtration2.firstMoment_eq_integral, ← e]
  exact Closed2.exists_lub_volume_eq_integral (fun β => (b.pure _).1) (fun _ _ le => b.placeImage.mono (y.anti le))
    (e ▸ Filtration2.integrable_val_step_sub y)

theorem IsFiltrationLift.mem_L (h : b.IsFiltrationLift y n) : n ∈ T.L Unit :=
  let ⟨_, mem, h', _⟩ := b.exists_envelope_volume_eq_degree hm y
  Closed2.isClosedLUB.unique2 h' h ▸ mem

theorem IsFiltrationLift.relativeVolume_eq_firstMoment (h : b.IsFiltrationLift y n) : T.toMeasuredLattice.relativeVolume n = y.firstMoment :=
  let ⟨_, _, h', hLiftVolume⟩ := b.exists_envelope_volume_eq_degree hm y
  Closed2.isClosedLUB.unique2 h' h ▸ hLiftVolume

theorem IsFiltrationLift.sup_zero (h : b.IsFiltrationLift y n) : b.IsFiltrationLift (y ⊔ 0) (n ⊔ T.o) := by
  have zero := zero_has_lift (b := b) hm
  obtain ⟨N, -, hN, -⟩ := b.exists_envelope_volume_eq_degree hm (y ⊔ 0)
  suffices e : N = n ⊔ T.o from e ▸ hN
  refine le_antisymm (hN.2.2 _ ((T.C _).sup_mem h.1 zero.1) (Set.forall_mem_range.2 fun β => ?_))
    (sup_le (h.mono hN le_sup_left) (zero.mono hN le_sup_right))
  have term := zero.le β
  rw [Filtration2.zero_step] at term
  rw [Filtration2.step_sup, Filtration2.zero_step]
  split_ifs at term ⊢
  · exact le_sup_of_le_right (by rwa [sup_top_eq])
  · exact le_sup_of_le_left (by simpa only [sup_bot_eq] using h.le β)

theorem IsFiltrationLift.volume_inf_origin_eq_degree_inf_zero (h : b.IsFiltrationLift y n) :
    T.toMeasuredLattice.relativeVolume (n ⊓ T.o) = (y ⊓ 0).firstMoment := by
  have zero := zero_has_lift (b := b) hm
  have e := Closed2.volume_sup_add_inf_of_mem (h.mem_L hm) (zero.mem_L hm)
  rw [(h.sup_zero hm).relativeVolume_eq_firstMoment hm, h.relativeVolume_eq_firstMoment hm, zero.relativeVolume_eq_firstMoment hm] at e
  linarith [Filtration2.degree_sup_add_degree_inf y 0]

theorem IsFiltrationLift.inf2 (h : b.IsFiltrationLift y n) (h' : b.IsFiltrationLift y' n') (e : (y ⊔ y').firstMoment ≤
    T.toMeasuredLattice.relativeVolume (n ⊔ n')) :
    b.IsFiltrationLift (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, mem, hm', hMeetVolume⟩ := b.exists_envelope_volume_eq_degree hm (y ⊓ y')
  refine Closed2.eq_of_le_of_volume_ge mem ((T.L _).inf_mem (h.mem_L hm) (h'.mem_L hm))
    (le_inf (hm'.mono h inf_le_left) (hm'.mono h' inf_le_right)) ?_ ▸ hm'
  have hVolMod := Closed2.volume_sup_add_inf_of_mem (h.mem_L hm) (h'.mem_L hm)
  rw [h.relativeVolume_eq_firstMoment hm, h'.relativeVolume_eq_firstMoment hm] at hVolMod
  linarith [Filtration2.degree_sup_add_degree_inf y y']

theorem IsFiltrationLift.lift_sup_steps_zero_le_sup_inf_origin (h : b.IsFiltrationLift y n) (h' : b.IsFiltrationLift y' n')
    (e : (y ⊔ y').firstMoment ≤ T.toMeasuredLattice.relativeVolume (n ⊔ n')) : b.placeImage (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  have ho := (zero_has_lift (b := b) hm).mem_L hm
  have hn := (T.L _).inf_mem (h.mem_L hm) ho
  have hn' := (T.L _).inf_mem (h'.mem_L hm) ho
  obtain ⟨N, mem, hN, -⟩ := b.exists_envelope_volume_eq_degree hm (y ⊔ y')
  have eq : n ⊓ T.o ⊔ n' ⊓ T.o = N ⊓ T.o := by
    refine Closed2.eq_of_le_of_volume_ge ((T.L _).sup_mem hn hn') ((T.L _).inf_mem mem ho)
      (sup_le (inf_le_inf_right _ (h.mono hN le_sup_left)) (inf_le_inf_right _ (h'.mono hN le_sup_right))) ?_
    have hVolMod := Closed2.volume_sup_add_inf_of_mem hn hn'
    have hDegreeInf := Filtration2.degree_sup_add_degree_inf (y ⊓ 0) (y' ⊓ 0)
    rw [← inf_inf_distrib_right, h.volume_inf_origin_eq_degree_inf_zero hm, h'.volume_inf_origin_eq_degree_inf_zero hm,
        (h.inf2 hm h' e).volume_inf_origin_eq_degree_inf_zero hm] at hVolMod
    rw [← inf_inf_distrib_right, ← Filtration2.sup_inf_zero_distrib] at hDegreeInf
    rw [hN.volume_inf_origin_eq_degree_inf_zero hm]
    linarith
  rw [eq]
  exact le_inf hN.lift_step_zero_le ((b.pure _).1.2.1.trans (SubmoduleModel.Sub.pow_unit _).le)
end PlaceEmbedding

end AuxiliaryTheory
