/- Reading edition
Under ¬ FourPointViolation O and edge expansion β on nonempty V, cut bounds give
AsympRestricts O of permTensor π (Fin (2^β)) to incidenceDiagonal en (Fin (2^4)).
-/

module

public import P.Auxiliary.A.AsymptoticRestrictionMonotone
public import P.Auxiliary.U.UniformSignNetworksAndIncidenceTensors
import P.Auxiliary.C.CutDominanceForTensorValuations

@[expose] public section

open Finset

namespace AuxiliaryTheory.FourPointObstruction.ExpansionBounds

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y]

def permTensor (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem permutation_int_restricts_edge (π : Equiv.Perm V) :
    IntRestricts (permTensor π Y) (edgeDiagonal (fun v b => cond b (π v) v) fun _ => Y) := by
  refine IntRestricts.sub2 (fun v x => if π v = v → x.2 = x.1 then 1 else 0) (fun v x e => if e = v then x.2 else x.1)
    fun x => ?_
  push_cast
  rw [Fintype.prod_boole, edgeDiagonal, ite_zero_mul_ite_zero, mul_one, permTensor]
  refine if_congr ?_ rfl rfl
  rw [← forall_and]
  refine forall_congr' fun v => ?_
  by_cases hFixed : π v = v
  · simp [hFixed]
  · simp [hFixed, Ne.symm hFixed]

omit [DecidableEq V] [Fintype Y] in
theorem tensor_pow_permutation_eq (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) : tensorPow n (permTensor π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = permTensor π W x := by
  rw [tensorPow, permTensor]
  simp only [permTensor, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem permutation_cut_card_le (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  have key : ∀ (S : V → Prop) [DecidablePred S], #{v | ¬ (S v ↔ S (π v))} ≤ 2 * #{v | S v} := fun S _ => by
    have h : #{v | S (π v)} = #{v | S v} := card_equiv π fun v => by simp
    rw [two_mul]
    nth_rewrite 2 [← h]
    classical
    refine (card_le_card fun v hCut => ?_).trans (card_union_le _ _)
    simp only [mem_filter, mem_union, mem_univ, true_and] at hCut ⊢
    tauto
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem permutation_asymp_restricts_of_expansion {O : GrowthClass} (h : ¬ FourPointViolation O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (hEdgeExpansion : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))}) (π : Equiv.Perm V) :
    AsympRestricts O (permTensor π (Fin (2 ^ β))) (incidenceDiagonal en (Fin (2 ^ 4))) := by
  refine AsympRestricts.of_forall_val_le incidence_diagonal_integral incidence_diagonal_ne_zero fun F hF => ?_
  refine (F.val_le_of_ratRestricts (permutation_int_restricts_edge π).toRatRestricts id).trans (le_trans ?_ (F.val_le_of_ratRestricts edge_int_restricts_incidence.toRatRestricts id))
  have key := weighted_distance_le_of_cut_le h (fun v b => cond b (π v) v) en (fun _ => β) (fun _ => 4) (fun S _ => ?_) F hF
  · have hLogCardFinPowTwo : ∀ m : ℕ, Real.log (Fintype.card (Fin (2 ^ m))) = m * Real.log 2 := fun m => by simp
    simp only [F.edgeDiagonal, hLogCardFinPowTwo, ← mul_assoc, ← sum_mul, id]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg one_le_two)
    simpa only [mul_comm, Nat.cast_ofNat, ← mul_sum] using key
  · have h1 := Nat.mul_le_mul_left β (permutation_cut_card_le π S)
    have h2 := hEdgeExpansion S
    simp only [sum_const, nsmul_eq_mul, cond]
    norm_cast
    nlinarith

end AuxiliaryTheory.FourPointObstruction.ExpansionBounds
