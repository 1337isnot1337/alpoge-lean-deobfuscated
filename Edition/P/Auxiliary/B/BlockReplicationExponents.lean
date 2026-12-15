/- Reading edition
Computes exponents of diagonal tensors, replicated blocks, interval models and point
models, and proves restriction relations between replicas indexed by options and direct
sums with a base block.
-/

module

public import P.Auxiliary.I.IndexLiftMerging

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus
open Flat (halfSupportIntegral)

theorem diagonal_T_fin_two {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → EuclideanPlane) (z : Fin 2 → M) :
    (WeightedTensor.scaleParameter M y).T z = if z 0 = z 1 then 1 else 0 := by
  refine ite_congr (propext ⟨fun h => h 0 1, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  simp [Fin.forall_fin_two, h]

theorem diagonal_weight_eq_zero {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → EuclideanPlane) (z) : (WeightedTensor.scaleParameter M y).UpperStack z = 0 := by
  simp [WeightedTensor.UpperStack, WeightedTensor.scaleParameter]

theorem upper_stack_mul (a b : WeightedTensor) (z) : (a.mul b).UpperStack z = a.UpperStack (fun v => z (.inl v)) + b.UpperStack fun v => z (.inr v) := by
  have : (a.mul b).UpperStack z = (∑ v, a.wt v (z (.inl v)) + ∑ v, b.wt v (z (.inr v))) + (a.w0 + b.w0) :=
    congrArg (· + (a.w0 + b.w0)) (Fintype.sum_sum_type _)
  rw [this]
  simp only [WeightedTensor.UpperStack]
  ring

theorem diagonal_ex_eq_exp_dist (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : EuclideanPlane) :
    (WeightedTensor.scaleParameter M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  classical
  have h0 : (WeightedTensor.scaleParameter M ![p, q]).T ≠ 0 := fun h => by
    have := (diagonal_T_fin_two _ fun _ => Classical.arbitrary M).symm.trans (congrFun h _)
    exact one_ne_zero ((ite_eq_left rfl).symm.trans this)
  rw [WeightedTensor.ex, ite_eq_right h0, WeightedTensor.value_diagonal, halfSupport_pair]

namespace Condition
variable {H : LabelSpace} {K K' : Type} [Fintype K] [Fintype K'] (F : Flat) {h s G : ℝ}

open Classical in
@[reducible] def replicate2 (J : Type) [Fintype J] (X : Condition H K) : Condition H K where
  O := J × X.O
  Z := J × X.Z
  T a b k x := if a.1 = b.1 then X.T a.2 b.2 k x else 0
  w a := X.w a.2

section replicate2
variable {J J' : Type} [Fintype J] [Fintype J'] (X : Condition H K)

omit [Fintype K] in
theorem replicate_restricts_of_injective (e : J → J') (he : Function.Injective e) : (replicate2 J X).RatRestricts (replicate2 J' X) := by
  classical
  exact .of_maps (Prod.map e id) (Prod.map e id)
    (fun _ _ => funext₂ fun _ _ => ite_congr (propext he.eq_iff.symm) (fun _ => rfl) fun _ => rfl) fun _ => le_rfl

omit [Fintype K] in
theorem replicate_option_restricts_add : (replicate2 (Option J) X).RatRestricts (X ⊞ replicate2 J X) := by
  classical
  refine .of_maps (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) ?_ ?_
  · rintro ⟨_ | j, a⟩ ⟨_ | j', b⟩ <;> funext k x
    exacts [by simp, by simp, by simp, ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl]
  · rintro ⟨_ | j, a⟩ <;> exact le_rfl

omit [Fintype K] in
theorem add_restricts_replicate_option : (X ⊞ replicate2 J X).RatRestricts (replicate2 (Option J) X) := by
  classical
  refine .of_maps (Sum.elim (Prod.mk none) (Prod.map some id)) (Sum.elim (Prod.mk none) (Prod.map some id)) ?_ ?_
  · rintro (a | ⟨j, a⟩) (b | ⟨j', b⟩) <;> funext k x
    exacts [by simp, by simp, by simp, (ite_congr (propext Option.some_inj) (fun _ => rfl) fun _ => rfl).symm]
  · rintro (a | ⟨j, a⟩) <;> exact le_rfl

theorem ex_replicate_eq [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (replicate2 J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b : WeightedTensor := (WeightedTensor.scaleParameter J ![0, !₂[0, h]]).mul (X.toTensor3 h s)
  let r : (∀ v, ((replicate2 J X).toTensor3 h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec ![(x .o).1, (x .z).1] (CellSide.assemble2 (x .o).2 (x .z).2 (x .t) fun l => x (.auxiliaryBlockCompatibility l))
  have key : ((replicate2 J X).toTensor3 h s).Reaches b ∧ b.Reaches ((replicate2 J X).toTensor3 h s) := by
    refine degenerates_both_of_injective r ?_ (fun x x' e => ?_) (fun x => ?_) (fun x _ => ?_) fun x _ => ?_
    · rintro (i | _ | _ | _ | l) x₁ x₂ e
      · fin_cases i
        exacts [congrArg Prod.fst (e .o rfl), congrArg Prod.fst (e .z rfl)]
      exacts [congrArg Prod.snd (e .o rfl), congrArg Prod.snd (e .z rfl), e .t rfl, e (.auxiliaryBlockCompatibility l) rfl]
    · funext v
      rcases v with _ | _ | _ | l
      exacts [Prod.ext (congrFun e (.inl (0 : Fin 2))) (congrFun e (.inr .o)),
        Prod.ext (congrFun e (.inl (1 : Fin 2))) (congrFun e (.inr .z)), congrFun e (.inr .t),
        congrFun e (.inr (.auxiliaryBlockCompatibility l))]
    · refine Eq.trans ?_ (congrArg (· * _) (diagonal_T_fin_two _ _).symm)
      exact (ite_congr rfl (fun _ => (one_mul _).symm) fun _ => (zero_mul _).symm).trans (ite_mul _ _ _ _).symm
    · refine ⟨CellSide.assemble2 (x (.inl (0 : Fin 2)), x (.inr .o)) (x (.inl (1 : Fin 2)), x (.inr .z)) (x (.inr .t))
        fun l => x (.inr (.auxiliaryBlockCompatibility l)), funext ?_⟩
      rintro (i | _ | _ | _ | l)
      · fin_cases i <;> rfl
      all_goals rfl
    · obtain ⟨a, c, k, x, rfl⟩ := CellSide.exists_assemble_eq x
      rw [weight_toTensor_assemble, upper_stack_mul]
      exact ((congrArg₂ (· + ·) (diagonal_weight_eq_zero _ _) (weight_toTensor_assemble X h s a.2 c.2 k x)).trans (zero_add _)).symm
  refine (le_antisymm (key.1.ex_le F hG) (key.2.ex_le F hG)).trans ?_
  rw [WeightedTensor.ex_mul, diagonal_ex_eq_exp_dist, dist_zero_vertical hh]
end replicate2

theorem ex_lift_le [Nonempty K] (P : Condition H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.liftIndex K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b : WeightedTensor := (P.toTensor3 h h).mul (WeightedTensor.scaleParameter K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.liftIndex K).toTensor3 h s).X v) → ∀ v, b.X v := fun x =>
    Sum.rec (CellSide.assemble2 (x .o) (x .z).1.1 (x .z).1.2 fun l => x (.auxiliaryBlockCompatibility l)) ![(x .z).2, x .t]
  have key : ((P.liftIndex K).toTensor3 h s).Reaches b := by
    refine comparison_of_local_map r ?_ (fun x => ?_) fun x _ => ?_
    · rintro ((_ | _ | _ | l) | i) x₁ x₂ e
      exacts [e .o rfl, congrArg (·.1.1) (e .z rfl), congrArg (·.1.2) (e .z rfl), e (.auxiliaryBlockCompatibility l) rfl,
        by fin_cases i; exacts [congrArg Prod.snd (e .z rfl), e .t rfl]]
    · refine Eq.trans ?_ (congrArg (_ * ·) (diagonal_T_fin_two _ _).symm)
      exact (ite_congr rfl (fun _ => (mul_one _).symm) fun _ => (mul_zero _).symm).trans (mul_ite _ _ _ _).symm
    · obtain ⟨a, c, k, x, rfl⟩ := CellSide.exists_assemble_eq x
      rw [weight_toTensor_assemble, upper_stack_mul]
      exact ((congrArg₂ (· + ·) (weight_toTensor_assemble P h h a c.1.1 c.1.2 x) (diagonal_weight_eq_zero _ _)).trans (add_zero _)).ge
  refine (key.ex_le F hG).trans_eq ?_
  rw [WeightedTensor.ex_mul, diagonal_ex_eq_exp_dist, dist_vertical hs]

open Classical in
@[reducible] def leftBlankBlock (H : LabelSpace) (K : Type) [Fintype K] : Condition H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem exp_le_ex_intervalModel [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (leftBlankBlock H K).ex F h s G := by
  classical
  have key : (WeightedTensor.scaleParameter K ![0, !₂[0, s]]).Reaches ((leftBlankBlock H K).toTensor3 h s) := by
    refine comparison_of_local_map (fun x : Fin 2 → K => CellSide.assemble2 (x 0) () (x 1) H.blank) ?_ (fun x => ?_) fun x _ => ?_
    · rintro (_ | _ | _ | l) x₁ x₂ e
      exacts [e (0 : Fin 2) rfl, rfl, e (1 : Fin 2) rfl, rfl]
    · exact (diagonal_T_fin_two _ _).trans (ite_congr (propext (and_iff_left rfl).symm) (fun _ => rfl) fun _ => rfl)
    · exact (diagonal_weight_eq_zero _ _).trans_le (weight_toTensor_blank (leftBlankBlock H K) h s _ _ _).ge
  refine le_of_eq_of_le ?_ (key.ex_le F hG)
  rw [diagonal_ex_eq_exp_dist, dist_zero_vertical hs]

open Classical in
@[reducible] def point2 (H : LabelSpace) (k₀ : K) (g : ℝ) : Condition H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem ex_pointToModel_eq (k₀ : K) (g : ℝ) (hG : 0 < G) : (point2 H k₀ g).ex F h s G = Real.exp (g / G) := by
  classical
  let b : WeightedTensor := (WeightedTensor.scaleParameter (V := Empty) Unit Empty.elim).up g
  have hb : ∀ x, b.T x = 1 := fun x => by simp [b, WeightedTensor.up, WeightedTensor.scaleParameter]
  have hx : ((point2 H k₀ g).toTensor3 h s).T (CellSide.assemble2 () () k₀ H.blank) = 1 := ite_eq_left ⟨rfl, rfl⟩
  have key : b.Reaches ((point2 H k₀ g).toTensor3 h s) ∧ ((point2 H k₀ g).toTensor3 h s).Reaches b := by
    refine degenerates_both_of_injective (fun _ => CellSide.assemble2 () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext fun e : Empty => e.elim) (fun x => (hb x).trans hx.symm) (fun x h0 => ?_) fun x _ => ?_
    · obtain ⟨a, c, k, x, rfl⟩ := CellSide.exists_assemble_eq x
      obtain ⟨rfl, rfl⟩ : k = k₀ ∧ x = H.blank := (ite_ne_right_iff.1 h0).1
      exact ⟨fun e : Empty => e.elim, rfl⟩
    · rw [weight_toTensor_blank]
      simp [b, WeightedTensor.UpperStack, WeightedTensor.up, WeightedTensor.scaleParameter]
  have h0 : b.T ≠ 0 := fun e => one_ne_zero ((hb fun e : Empty => e.elim).symm.trans (congrFun e _))
  refine (le_antisymm (key.2.ex_le F hG) (key.1.ex_le F hG)).trans ?_
  rw [WeightedTensor.ex, ite_eq_right h0, WeightedTensor.value_up, WeightedTensor.value_diagonal]
  simp

theorem ex_le_of_subsingleton_Z (P : Condition H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (comparison_of_local_map (a := P.toTensor3 h s) (b := P.toTensor3 h' s) id ?_ (fun _ => rfl) fun _ _ => le_rfl).ex_le F hG
  rintro (_ | _ | _ | l) x₁ x₂ e
  exacts [e .o rfl, Subsingleton.elim (α := P.Z) _ _, e .t rfl, e (.auxiliaryBlockCompatibility l) rfl]

end Condition
end AuxiliaryTheory.PlanarValuation.BlockCalculus
