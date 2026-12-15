/- Reading edition
Defines the cycle-matching tensor of a permutation, proves it restricts to an edge
incidence tensor and behaves well under tensor powers, then derives asymptotic restriction
from an expansion hypothesis.
-/

module

public import P.Auxiliary.A.AsymptoticRestrictionValuationCriterion
public import P.Auxiliary.U.UniformSignNetworksIncidenceDiagonals
import P.Auxiliary.Q.QuadrilateralInequalityCutComparison

@[expose] public section

open Finset

namespace AuxiliaryTheory.ProductExpansion.FiniteConstruction

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y]
  [DecidableEq Y]

def segmentPoint (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem permutation_int_restricts_edge (π : Equiv.Perm V) :
    IntRestricts (segmentPoint π Y) (edgeDiagonal (fun v b => cond b (π v) v) fun _ => Y) := by
  refine IntRestricts.sub2 (fun v x => if π v = v → x.2 = x.1 then 1 else 0)
    (fun v x e => if e = v then x.2 else x.1) fun x => ?_
  simp only [segmentPoint, edgeDiagonal, cond_false, cond_true, if_pos, Int.cast_ite, Int.cast_one,
    Int.cast_zero, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  congr 1
  grind

omit [DecidableEq V] [Fintype Y] in
theorem tensor_pow_permutation_eq (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) :
    scale2 n (segmentPoint π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = segmentPoint π W x := by
  simp only [scale2, segmentPoint, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem permutation_cut_card_le (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  classical
  have key (T : V → Prop) [DecidablePred T] : #{v | ¬ (T v ↔ T (π v))} ≤ 2 * #{v | T v} := by
    have hc : #{v | T (π v)} = #{v | T v} := card_equiv π (by simp)
    refine (card_le_card fun v hVMem => ?_).trans ((card_union_le {v | T v} {v | T (π v)}).trans ?_)
    · simp at hVMem ⊢; tauto
    · omega
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem permutation_asymp_restricts_of_expansion {O : GrowthClass} (h : ¬ FourPointViolation O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (hEdgeExpansion : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))})
    (π : Equiv.Perm V) :
    AsympRestricts O (segmentPoint π (Fin (2 ^ β))) (incidenceDiagonal en (Fin (2 ^ 4))) := by
  refine AsympRestricts.eventually_restricts_tensorPow incidence_diagonal_integral incidence_diagonal_ne_zero fun F hF => ?_
  have hc := weighted_distance_le_of_cut_le h (fun v b => cond b (π v) v) en (fun _ => (β : ℝ)) (fun _ => 4)
    (fun S _ => ?_) F hF
  · have h1 := F.upper_companion (permutation_int_restricts_edge (Y := Fin (2 ^ β)) π).upper_companion id
    have h2 := F.upper_companion (edge_int_restricts_incidence (en := en) (Y := Fin (2 ^ 4))).upper_companion id
    rw [F.edgeDiagonal] at h1 h2
    simp only [← sum_mul, ← mul_sum, id, cond_false, cond_true, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow] at h1 h2 hc
    nlinarith [Real.log_nonneg one_le_two]
  · simp only [sum_const, nsmul_eq_mul, cond_false, cond_true]
    norm_cast
    nlinarith [permutation_cut_card_le π S, hEdgeExpansion S]

end AuxiliaryTheory.ProductExpansion.FiniteConstruction
