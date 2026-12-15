/- Reading edition
Computes exponent values for scaled equality tensors, replicated blocks, interval blocks
and point blocks, proving replication multiplies the exponent by exp(h log|J|/G) and
giving restriction relations between sums and replications.
-/

module

public import P.Auxiliary.L.LiftedBlockMergeComparison

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus
open Flat (halfSupportIntegral)

theorem diagonal_T_fin_two {M : Type} [Fintype M] [DecidableEq M] (y : Fin 2 → EuclideanPlane) (z : Fin 2 → M) :
    (WeightedTensor.scaleParameter M y).T z = if z 0 = z 1 then 1 else 0 := by
  simp only [WeightedTensor.scaleParameter, Fin.forall_fin_two]; by_cases h : z 0 = z 1 <;> simp [h, eq_comm]

theorem diagonal_weight_eq_zero {M V : Type} [Fintype M] [Fintype V] [DecidableEq V] (y : V → EuclideanPlane) (z) :
    (WeightedTensor.scaleParameter M y).UpperStack z = 0 := by
  simp [WeightedTensor.UpperStack, WeightedTensor.scaleParameter]

theorem diagonal_ex_eq_exp_dist (F : Flat) (G : ℝ) (M : Type) [Fintype M] [Nonempty M] (p q : EuclideanPlane) :
    (WeightedTensor.scaleParameter M ![p, q]).ex F G = Real.exp (dist p q * Real.log (Fintype.card M) / G) := by
  obtain ⟨m⟩ := ‹Nonempty M›
  have h1 : (WeightedTensor.scaleParameter M ![p, q]).T (fun _ => m) = 1 := by simp [WeightedTensor.scaleParameter]
  rw [WeightedTensor.ex_eq_exp_of_ne_zero F G fun h => by rw [h] at h1; exact zero_ne_one h1, WeightedTensor.value_diagonal, halfSupport_pair]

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
  refine RatRestricts.of_maps (Prod.map e id) (Prod.map e id) (fun a b => funext fun k => funext fun x => ?_)
    fun _ => le_rfl
  by_cases h : a.1 = b.1 <;> simp [h, he.eq_iff]

omit [Fintype K] in
theorem replicate_option_restricts_add : (replicate2 (Option J) X).RatRestricts (X ⊞ replicate2 J X) := by
  refine RatRestricts.of_maps (fun a => a.1.elim (.inl a.2) fun j => .inr (j, a.2))
    (fun b => b.1.elim (.inl b.2) fun j => .inr (j, b.2)) (fun a b => ?_) fun ⟨j, _⟩ => ?_
  · obtain ⟨_ | i, a⟩ := a <;> obtain ⟨_ | j, b⟩ := b <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · cases j <;> exact le_rfl

omit [Fintype K] in
theorem add_restricts_replicate_option : (X ⊞ replicate2 J X).RatRestricts (replicate2 (Option J) X) := by
  refine RatRestricts.of_maps (Sum.elim (fun a => (none, a)) fun a => (some a.1, a.2))
    (Sum.elim (fun b => (none, b)) fun b => (some b.1, b.2)) (fun a b => ?_) fun a => ?_
  · rcases a with a | ⟨i, a⟩ <;> rcases b with b | ⟨j, b⟩ <;> funext k x <;> simp
    by_cases h : i = j <;> simp [h]
  · rcases a with a | a <;> exact le_rfl

theorem ex_replicate_eq [Nonempty J] (hG : 0 < G) (hh : 0 ≤ h) :
    (replicate2 J X).ex F h s G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
  classical
  let b := (WeightedTensor.scaleParameter J ![(0 : EuclideanPlane), !₂[0, h]]).mul (X.toTensor3 h s)
  let r : (∀ v, ((replicate2 J X).toTensor3 h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl i => ![(x CellSide.o).1, (x CellSide.z).1] i | .inr .o => (x CellSide.o).2 | .inr .z => (x CellSide.z).2
    | .inr .t => x CellSide.t | .inr (.auxiliaryBlockCompatibility l) => x (CellSide.auxiliaryBlockCompatibility l)
  have key := degenerates_both_of_injective (a := (replicate2 J X).toTensor3 h s) (b := b) r ?_ ?_ ?_ ?_ ?_
  · have hb : b.ex F G = Real.exp (h * Real.log (Fintype.card J) / G) * X.ex F h s G := by
      rw [WeightedTensor.ex_mul, diagonal_ex_eq_exp_dist, dist_zero_vertical hh]
    exact hb ▸ le_antisymm (key.1.ex_le F hG) (key.2.ex_le F hG)
  · rintro (i | (_ | _ | _ | l)) x₁ x₂ hx
    · fin_cases i <;> [exact congrArg (·.1) (hx CellSide.o rfl); exact congrArg (·.1) (hx CellSide.z rfl)]
    exacts [congrArg (·.2) (hx CellSide.o rfl), congrArg (·.2) (hx CellSide.z rfl), hx _ rfl, hx _ rfl]
  · intro x₁ x₂ hr; funext v; cases v
    exacts [Prod.ext (congrFun hr (.inl (0 : Fin 2))) (congrFun hr (.inr .o)),
      Prod.ext (congrFun hr (.inl (1 : Fin 2))) (congrFun hr (.inr .z)), congrFun hr (.inr .t),
      congrFun hr (.inr (.auxiliaryBlockCompatibility _))]
  · intro x
    by_cases hx : (x CellSide.o).1 = (x CellSide.z).1 <;>
      simp [b, r, WeightedTensor.mul, WeightedTensor.scaleParameter, Fin.forall_fin_two, hx, eq_comm]
  · intro x' _
    refine ⟨fun v => match v with
      | .o => (x' (.inl (0 : Fin 2)), x' (.inr .o)) | .z => (x' (.inl (1 : Fin 2)), x' (.inr .z))
      | .t => x' (.inr .t) | .auxiliaryBlockCompatibility l => x' (.inr (.auxiliaryBlockCompatibility l)), funext ?_⟩
    rintro (i | (_ | _ | _ | _)) <;> try fin_cases i
    all_goals rfl
  · intro x _
    simp only [WeightedTensor.UpperStack, b, WeightedTensor.mul]; erw [Fintype.sum_sum_type]; simp [WeightedTensor.scaleParameter, r, CellSide.sum_eq]
end replicate2

theorem ex_lift_le [Nonempty K] (P : Condition H K') (hG : 0 < G) (hs : h ≤ s) :
    (P.liftIndex K).ex F h s G ≤ P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
  classical
  let b := (P.toTensor3 h h).mul (WeightedTensor.scaleParameter K ![!₂[0, h], !₂[0, s]])
  let r : (∀ v, ((P.liftIndex K).toTensor3 h s).X v) → ∀ v, b.X v := fun x v => match v with
    | .inl .o => x CellSide.o | .inl .z => (x CellSide.z).1.1 | .inl .t => (x CellSide.z).1.2
    | .inl (.auxiliaryBlockCompatibility l) => x (CellSide.auxiliaryBlockCompatibility l) | .inr i => ![(x CellSide.z).2, x CellSide.t] i
  have hb : b.ex F G = P.ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G) := by
    rw [WeightedTensor.ex_mul, diagonal_ex_eq_exp_dist, dist_vertical hs]
  refine hb ▸ (comparison_of_local_map (a := (P.liftIndex K).toTensor3 h s) (b := b) r ?_ (fun x => ?_)
    fun x _ => ?_).ex_le F hG
  · rintro ((_ | _ | _ | l) | i) x₁ x₂ hx
    pick_goal 5
    · fin_cases i <;> [exact congrArg (·.2) (hx CellSide.z rfl); exact hx CellSide.t rfl]
    exacts [hx CellSide.o rfl, congrArg (·.1.1) (hx CellSide.z rfl), congrArg (·.1.2) (hx CellSide.z rfl),
      hx _ rfl]
  · by_cases hx : (x CellSide.z).2 = x CellSide.t <;>
      simp [b, r, WeightedTensor.mul, WeightedTensor.scaleParameter, Fin.forall_fin_two, hx, eq_comm]
  · simp only [WeightedTensor.UpperStack, b, WeightedTensor.mul]; erw [Fintype.sum_sum_type]; simp [WeightedTensor.scaleParameter, r, CellSide.sum_eq]

open Classical in
@[reducible] def leftBlankBlock (H : LabelSpace) (K : Type) [Fintype K] : Condition H K where
  O := K
  Z := Unit
  T a _ k x := if a = k ∧ x = H.blank then 1 else 0
  w _ := 0

theorem exp_le_ex_intervalModel [Nonempty K] (hG : 0 < G) (hs : 0 ≤ s) :
    Real.exp (s * Real.log (Fintype.card K) / G) ≤ (leftBlankBlock H K).ex F h s G := by
  classical
  have hT : ∀ x : Fin 2 → K, (WeightedTensor.scaleParameter K ![(0 : EuclideanPlane), !₂[0, s]]).T x =
      (leftBlankBlock H K).T (x 0) () (x 1) H.blank := fun x => by
    rw [diagonal_T_fin_two]; by_cases hx : x 0 = x 1 <;> simp [hx]
  have := (comparison_of_local_map (a := WeightedTensor.scaleParameter K ![(0 : EuclideanPlane), !₂[0, s]]) (b := (leftBlankBlock H K).toTensor3 h s)
    (fun (x : Fin 2 → K) => CellSide.assemble2 (x 0) () (x 1) H.blank) ?_ hT fun x _ => ?_).ex_le F hG
  · rwa [diagonal_ex_eq_exp_dist, dist_zero_vertical hs] at this
  · rintro (_ | _ | _ | _) x₁ x₂ hx
    exacts [hx (0 : Fin 2) rfl, rfl, hx (1 : Fin 2) rfl, rfl]
  · rw [diagonal_weight_eq_zero]; exact (weight_toTensor_blank (K := K) (leftBlankBlock H K) h s _ _ _).ge

open Classical in
@[reducible] def point2 (H : LabelSpace) (k₀ : K) (g : ℝ) : Condition H K where
  O := Unit
  Z := Unit
  T _ _ k x := if k = k₀ ∧ x = H.blank then 1 else 0
  w _ := g

theorem ex_pointToModel_eq (k₀ : K) (g : ℝ) (hG : 0 < G) : (point2 H k₀ g).ex F h s G = Real.exp (g / G) := by
  let a := (WeightedTensor.scaleParameter (V := Empty) Unit Empty.elim).up g
  have h1 : (WeightedTensor.scaleParameter (V := Empty) Unit Empty.elim).T Empty.elim = 1 := by simp [WeightedTensor.scaleParameter]
  have ha : a.ex F G = Real.exp (g / G) := by
    rw [WeightedTensor.ex_up, WeightedTensor.ex_eq_exp_of_ne_zero F G fun h => by rw [h] at h1; exact zero_ne_one h1, WeightedTensor.value_diagonal]
    simp
  have key : a.Reaches ((point2 H k₀ g).toTensor3 h s) ∧ ((point2 H k₀ g).toTensor3 h s).Reaches a := by
    refine degenerates_both_of_injective (fun _ => CellSide.assemble2 () () k₀ H.blank) (fun _ _ _ _ => rfl)
      (fun _ _ _ => funext (·.elim)) (fun x => by simp [a, WeightedTensor.up, WeightedTensor.scaleParameter, CellSide.assemble2])
      (fun x hx => ⟨Empty.elim, ?_⟩) fun x _ => ?_
    · obtain ⟨_, _, k, y, rfl⟩ := CellSide.exists_assemble_eq x
      have : k = k₀ ∧ y = H.blank := by by_contra hNonzero; exact hx (by simp [CellSide.assemble2, hNonzero])
      rw [this.1, this.2]
    · rw [weight_toTensor_blank]; simp [a, WeightedTensor.UpperStack, WeightedTensor.up, WeightedTensor.scaleParameter]
  exact ha ▸ le_antisymm (key.2.ex_le F hG) (key.1.ex_le F hG)

theorem ex_le_of_subsingleton_Z (P : Condition H K) [Subsingleton P.Z] (h h' s : ℝ) (hG : 0 < G) :
    P.ex F h s G ≤ P.ex F h' s G := by
  refine (comparison_of_local_map (a := P.toTensor3 h s) (b := P.toTensor3 h' s) (fun x => x) ?_ (fun _ => rfl)
    fun _ _ => le_rfl).ex_le F hG
  rintro (_ | _ | _ | _) x₁ x₂ hx
  exacts [hx _ rfl, Subsingleton.elim _ _, hx _ rfl, hx _ rfl]

end Condition
end AuxiliaryTheory.PlanarValuation.BlockCalculus
