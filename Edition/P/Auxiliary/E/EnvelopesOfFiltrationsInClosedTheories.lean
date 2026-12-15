/- Reading edition
Defines when an element is the closed least upper bound envelope of shifted Frobenius
lifts of a filtration's steps, proves existence with volume equal to the first moment, and
studies behavior under joins and meets.
-/

module
public import P.Auxiliary.P.PlaceEmbeddingOfLatticeSystems
public import P.Auxiliary.B.BlockExpressionsAndClosedLattices
import P.Auxiliary.F.FirstMomentIntegralFormula

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AuxiliaryTheory

theorem Filtration2.degree_sup_add_degree_inf {L : Type*} [CompleteValuedLattice L] (y y' : Filtration2 L) :
    (y ⊔ y').mean2 + (y ⊓ y').mean2 = y.mean2 + y'.mean2 := by
  simp only [Filtration2.firstMoment_eq_integral, ← integral_add (Filtration2.integrable_val_step_sub _) (Filtration2.integrable_val_step_sub _)]
  congr 1; funext a; have := ValuedLattice.val_sup_add_val_inf2 (y.step a) (y'.step a); simp only [Filtration2.step_sup, Filtration2.step_inf]; linarith

theorem Filtration2.sup_inf_zero_distrib {L : Type*} [CompleteValuedLattice L] (y y' : Filtration2 L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a; simp only [Filtration2.step_inf, Filtration2.step_sup, Filtration2.zero_step]; split_ifs <;> simp

namespace Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem isClosedLUB.unique2 {s : Set (T.Sub ι)} (h : T.isClosedLUB s S) (h' : T.isClosedLUB s S') : S = S' :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

private theorem volume_sup_add_volume_inf (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toMeasuredLattice.volume3 (S ⊔ S') + T.toMeasuredLattice.volume3 (S ⊓ S') = T.toMeasuredLattice.volume3 S + T.toMeasuredLattice.volume3 S' :=
  T.toMeasuredLattice.volume_sup_add_volume_inf ⟨S, hS⟩ ⟨S', hS'⟩

private theorem isClosedLUB_image_tensorPow (t : ℝ) {s : Set (T.Sub ι)} (hs : ∀ A ∈ s, A ∈ T.C ι) (h : T.isClosedLUB s S) :
    T.isClosedLUB ((fun A => T.scale2 t A) '' s) (T.scale2 t S) := by
  refine ⟨T.tensorPow_mem t S h.1, ?_, fun B hB ub => ?_⟩
  · rintro _ ⟨A, hA, rfl⟩; exact (shift_le_shift_iff t (hs A hA) h.1).2 (h.2.1 A hA)
  · have hB' := T.tensorPow_mem (-t) B hB
    have e : T.scale2 t (T.scale2 (-t) B) = B := by rw [← shift_add5 _ _ hB, add_neg_cancel, shift_zero hB]
    rw [← e, shift_le_shift_iff t h.1 hB']
    exact h.2.2 _ hB' fun A hA => (shift_le_shift_iff t (hs A hA) hB').1 (by rw [e]; exact ub _ ⟨A, hA, rfl⟩)

private theorem origin_mem_closed : T.o ∈ T.C Unit := by simpa only [pow_unit] using (base_pow_mem_closed : T.o.pow Unit ∈ T.C Unit)
private theorem origin_mem : T.o ∈ T.L Unit := by simpa only [pow_unit] using T.base_mem_closed Unit
private theorem volume_origin : T.toMeasuredLattice.volume3 T.o = 0 := by simpa only [pow_unit] using T.toMeasuredLattice.volume_origin Unit

end Closed2

namespace PlaceEmbedding
variable {M : FiniteRankModel.{0} ℚ} {T : Closed2} (b : PlaceEmbedding M T)

private theorem frobenius_lift_unit_mem (S : M.Sub Unit) : b.placeImage S ∈ T.C Unit := (b.pure S).1.1
private theorem base_le_top (S : M.Sub Unit) : b.placeImage S ≤ T.o := (b.pure S).1.2.1.trans_eq (Closed2.pow_unit _)

def IsFiltrationLift (y : M.F) (n : T.Sub Unit) : Prop := T.isClosedLUB (Set.range fun β => T.scale2 (-β) (b.placeImage (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

theorem IsFiltrationLift.le (h : b.IsFiltrationLift y n) (β : ℝ) : T.scale2 (-β) (b.placeImage (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem IsFiltrationLift.lift_step_zero_le (h : b.IsFiltrationLift y n) : b.placeImage (y.step 0) ≤ n := by
  have := h.le 0; rwa [neg_zero, Closed2.shift_zero (b.frobenius_lift_unit_mem _)] at this

theorem IsFiltrationLift.mono (h : b.IsFiltrationLift y n) (h' : b.IsFiltrationLift y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 n' h'.1 <| by
    rintro _ ⟨β, rfl⟩; exact ((Closed2.shift_le_shift_iff _ (b.frobenius_lift_unit_mem _) (b.frobenius_lift_unit_mem _)).2 (b.placeImage.mono (le β))).trans (h'.le β)

theorem IsFiltrationLift.translate2 (h : b.IsFiltrationLift y n) (c : ℝ) : b.IsFiltrationLift (y.translate2 c) (T.scale2 (-c) n) := by
  unfold IsFiltrationLift
  convert Closed2.isClosedLUB_image_tensorPow (-c) (by rintro _ ⟨β, rfl⟩; exact T.tensorPow_mem _ _ (b.frobenius_lift_unit_mem _)) h using 1
  rw [← Set.range_comp, ← (Equiv.addRight c).surjective.range_comp]
  congr 1; funext β
  show T.scale2 (-(β + c)) (b.placeImage (y.step (β + c - c))) = T.scale2 (-c) (T.scale2 (-β) (b.placeImage (y.step β)))
  rw [add_sub_cancel_right, ← Closed2.shift_add5 _ _ (b.frobenius_lift_unit_mem _), neg_add_rev]

variable (hm : M.mass2 = 1)
include hm

variable (b) in
theorem exists_envelope_volume_eq_degree (y : M.F) : ∃ n ∈ T.L Unit, b.IsFiltrationLift y n ∧ T.toMeasuredLattice.volume3 n = y.mean2 := by
  have f : (fun β => T.growthRate (b.placeImage (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then AuxiliaryTheory.mass2 (M.Sub Unit) else 0 := by
    funext β; rw [(b.pure _).2, ← FiniteRankModel.val_eq_dim, FiniteRankModel.lattice_unitDim_eq, hm, Fintype.card_unit, Nat.cast_one]
  obtain ⟨n, hn, hj, hWitness⟩ := Closed2.exists_lub_volume_eq_integral (fun β => (b.pure (y.step β)).1)
    (fun β β' h => b.placeImage.mono (y.anti h)) (by rw [f]; exact y.integrable_val_step_sub)
  exact ⟨n, hn, hj, by rw [hWitness, f, ← Filtration2.firstMoment_eq_integral]⟩

theorem zero_has_lift : b.IsFiltrationLift 0 T.o := by
  obtain ⟨n, hn, hj, hWitness⟩ := exists_envelope_volume_eq_degree b hm 0
  have := hj.lift_step_zero_le
  simp [Filtration2.zero_step, b.lift_top2 hm, Closed2.pow_unit] at this
  rwa [Closed2.eq_of_le_of_volume_ge Closed2.origin_mem hn this (by rw [hWitness, Filtration2.first_moment_eq_zero2, Closed2.volume_origin])]

theorem IsFiltrationLift.mem_hom_iff_intertwines (h : b.IsFiltrationLift y n) : n ∈ T.L Unit := by
  obtain ⟨n', hn', h', -⟩ := exists_envelope_volume_eq_degree b hm y; rwa [Closed2.isClosedLUB.unique2 h h']

theorem IsFiltrationLift.volume3 (h : b.IsFiltrationLift y n) : T.toMeasuredLattice.volume3 n = y.mean2 := by
  obtain ⟨n', -, h', hWitness⟩ := exists_envelope_volume_eq_degree b hm y; rwa [Closed2.isClosedLUB.unique2 h h']

theorem IsFiltrationLift.sup_zero (h : b.IsFiltrationLift y n) : b.IsFiltrationLift (y ⊔ 0) (n ⊔ T.o) := by
  have term : ∀ β, T.scale2 (-β) (b.placeImage ((y ⊔ 0).step β)) =
      if β ≤ 0 then T.scale2 (-β) T.o else T.scale2 (-β) (b.placeImage (y.step β)) := fun β => by
    rw [Filtration2.step_sup, Filtration2.zero_step]; split_ifs <;> simp [b.lift_top2 hm, Closed2.pow_unit]
  refine ⟨(T.C Unit).sup_mem h.1 Closed2.origin_mem_closed, ?_, fun B hB ub => sup_le (h.2.2 B hB ?_) ?_⟩
  · rintro _ ⟨β, rfl⟩; simp only [term]; split_ifs
    exacts [(T.pow_le_pow_of_le _ (by linarith) _ Closed2.origin_mem_closed).trans le_sup_right, (h.le β).trans le_sup_left]
  · rintro _ ⟨β, rfl⟩; have := ub _ ⟨β, rfl⟩; simp only [term] at this; split_ifs at this
    exacts [((Closed2.shift_le_shift_iff _ (b.frobenius_lift_unit_mem _) Closed2.origin_mem_closed).2 (b.base_le_top _)).trans this, this]
  · simpa [Closed2.shift_zero Closed2.origin_mem_closed] using (term 0).symm.trans_le (ub _ ⟨0, rfl⟩)

theorem IsFiltrationLift.volume_inf_origin_eq_degree_inf_zero (h : b.IsFiltrationLift y n) : T.toMeasuredLattice.volume3 (n ⊓ T.o) = (y ⊓ 0).mean2 := by
  have e := Closed2.volume_sup_add_volume_inf (h.mem_hom_iff_intertwines hm) Closed2.origin_mem
  have := Filtration2.degree_sup_add_degree_inf y 0
  rw [(h.sup_zero hm).volume3 hm, h.volume3 hm, Closed2.volume_origin] at e; rw [Filtration2.first_moment_eq_zero2] at this; linarith

theorem IsFiltrationLift.inf2 (h : b.IsFiltrationLift y n) (h' : b.IsFiltrationLift y' n') (e : (y ⊔ y').mean2 ≤ T.toMeasuredLattice.volume3 (n ⊔ n')) :
    b.IsFiltrationLift (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, hMCondition, hj, hWitness⟩ := exists_envelope_volume_eq_degree b hm (y ⊓ y')
  have mod := Closed2.volume_sup_add_volume_inf (h.mem_hom_iff_intertwines hm) (h'.mem_hom_iff_intertwines hm)
  have := Filtration2.degree_sup_add_degree_inf y y'
  rw [h.volume3 hm, h'.volume3 hm] at mod
  rwa [← Closed2.eq_of_le_of_volume_ge hMCondition ((T.L Unit).inf_mem (h.mem_hom_iff_intertwines hm) (h'.mem_hom_iff_intertwines hm))
    (le_inf (hj.mono h inf_le_left) (hj.mono h' inf_le_right)) (by rw [hWitness]; linarith)]

theorem IsFiltrationLift.lift_sup_steps_zero_le_sup_inf_origin (h : b.IsFiltrationLift y n) (h' : b.IsFiltrationLift y' n')
    (e : (y ⊔ y').mean2 ≤ T.toMeasuredLattice.volume3 (n ⊔ n')) : b.placeImage (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  obtain ⟨N, hN, hj, -⟩ := exists_envelope_volume_eq_degree b hm (y ⊔ y')
  have ho {x} (hx : x ∈ T.L Unit) : x ⊓ T.o ∈ T.L Unit := (T.L Unit).inf_mem hx Closed2.origin_mem
  have m1 := Closed2.volume_sup_add_volume_inf (ho (h.mem_hom_iff_intertwines hm)) (ho (h'.mem_hom_iff_intertwines hm))
  rw [inf_inf_inf_comm, inf_idem, (h.inf2 hm h' e).volume_inf_origin_eq_degree_inf_zero hm, h.volume_inf_origin_eq_degree_inf_zero hm, h'.volume_inf_origin_eq_degree_inf_zero hm] at m1
  have hInfFiltration := Filtration2.degree_sup_add_degree_inf (y ⊓ 0) (y' ⊓ 0)
  rw [← Filtration2.sup_inf_zero_distrib, inf_inf_inf_comm, inf_idem] at hInfFiltration
  rw [Closed2.eq_of_le_of_volume_ge ((T.L Unit).sup_mem (ho (h.mem_hom_iff_intertwines hm)) (ho (h'.mem_hom_iff_intertwines hm))) (ho hN)
    (sup_le (inf_le_inf_right _ (h.mono hj le_sup_left)) (inf_le_inf_right _ (h'.mono hj le_sup_right)))
    (by rw [hj.volume_inf_origin_eq_degree_inf_zero hm]; linarith), ← Filtration2.step_sup]
  exact le_inf hj.lift_step_zero_le (b.base_le_top _)
end PlaceEmbedding

end AuxiliaryTheory
