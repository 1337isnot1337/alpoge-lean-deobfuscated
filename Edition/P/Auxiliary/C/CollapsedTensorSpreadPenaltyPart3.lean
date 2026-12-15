/- Reading edition
Introduces the spread penalty exp(πR·log 2/G) and a collapsed weighted tensor, showing
lifted and collapsed values agree up to this penalty and that ordered evaluations yield
block comparisons.
-/

module

public import P.Auxiliary.C.ControlledLiftedTensorEquivalencePart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus.Condition
open Flat (halfSupportIntegral)
variable {H : LabelSpace} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat)
  {h s G R : ℝ}

def spreadPenalty (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem spreadPenalty_pos (R G : ℝ) : 0 < spreadPenalty R G := Real.exp_pos _

theorem exp_spread_excess_le {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (hG : 0 < G) (hh : 0 ≤ h)
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((halfSupportIntegral (Sum.elim (fun v : coreSides H.L => H.stageFactor h s v) q) -
      halfSupportIntegral fun v : coreSides H.L => H.stageFactor h s v) * Real.log (Fintype.card Bool) / G) ≤
      spreadPenalty R G := by
  have hV := spread_le_add_pi_mul (Sum.elim (fun v : coreSides H.L => H.stageFactor h s v) q) hh hR (by
    rintro (⟨v, hWitness⟩ | p)
    · simp only [coreSides, mem_insert, mem_singleton] at hWitness
      rcases hWitness with rfl | rfl
      · exact .inl (by simpa [LabelSpace.stageFactor] using hR)
      · exact .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩
    · exact (hq p).imp id fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩)
  have := H.h_le_spread_core hh s
  rw [spreadPenalty, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def collapsedTensor (P : Condition H K') (Z : Condition H K) (h s : ℝ) : WeightedTensor :=
  ((rightBlankBlock H K ⊞ Z).toTensor3 h s).addWeightAt .o fun x => (branchSelector P h (component2 (rightBlankBlock H K) Z h s .o x)).eval3 F

theorem forall_ne_zero {P : Condition H K'} (hP : (P.toTensor3 h h).T ≠ 0) : ∀ m, (branchSelector P h m).T ≠ 0
  | false => triv_T_ne_zero
  | true => hP

private theorem weighted_tensor_ex_nonneg (a : WeightedTensor) : 0 ≤ WeightedTensor.ex F G a := by
  unfold WeightedTensor.ex; split_ifs <;> positivity

theorem ex_lift_le_collapsed {P : Condition H K'} (hP : (P.toTensor3 h h).T ≠ 0) (Z : Condition H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (P.liftIndex K ⊞ Z).ex F h s G ≤ (collapsedTensor F P Z h s).ex F G * spreadPenalty R G := by
  have h1 : ((P.liftIndex K ⊞ Z).toTensor3 h s).Reaches (liftedTensor P Z h s) := WeightedTensor.forward_to_copy_label _ _ _ _
  refine ((h1.trans (lifted_attached_equivalent P Z h s).1).ex_le F hG).trans ?_
  refine (WeightedTensor.ex_attach_le_ex_add_weight_mul F _ _ _ (toTensor_add_separates (rightBlankBlock H K) Z h s) (v₀ := .o) (by simp [coreSides])
    (branchSelector P h) (forall_ne_zero hP) hG).trans (mul_le_mul_of_nonneg_left ?_ (weighted_tensor_ex_nonneg F _))
  refine exp_spread_excess_le _ hG hh hR ?_
  rintro ⟨_ | _, v⟩
  · exact Empty.elim v
  · cases v with
    | o => exact .inl (by simpa [branchSelector, LabelSpace.stageFactor] using hR)
    | auxiliaryBlockCompatibility l => exact .inl (hd l)
    | _ => exact .inr rfl

theorem ex_collapsed_le_lift {P : Condition H K'} (hP : (P.toTensor3 h h).T ≠ 0) (Z : Condition H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (collapsedTensor F P Z h s).ex F G ≤ (P.liftIndex K ⊞ Z).ex F h s G * spreadPenalty R G := by
  refine (WeightedTensor.ex_add_weight_le_ex_attach F ((rightBlankBlock H K ⊞ Z).toTensor3 h s) .o (component2 (rightBlankBlock H K) Z h s .o) (branchSelector P h)
    (forall_ne_zero hP) hG).trans (((lifted_attached_equivalent P Z h s).2.ex_le F hG).trans ?_)
  exact (WeightedTensor.ex_copy_label_le F _ _ _ (toTensor_add_separates (P.liftIndex K) Z h s) (v₀ := .o) (by simp [coreSides]) H.d
    hG).trans (mul_le_mul_of_nonneg_left (exp_spread_excess_le _ hG hh hR fun l => .inl (hd l))
      (weighted_tensor_ex_nonneg F _))

theorem collapsed_degenerates {P : Condition H K'} {P' : Condition H K''} (hWitness : (P.toTensor3 h h).eval3 F ≤ (P'.toTensor3 h h).eval3 F)
    (Z : Condition H K) : (collapsedTensor F P Z h s).Reaches (collapsedTensor F P' Z h s) := by
  refine comparison_of_local_map id (fun _ _ _ e => e _ rfl) (fun _ => rfl) fun x _ => ?_
  have key : ∀ b, (branchSelector P h b).eval3 F ≤ (branchSelector P' h b).eval3 F
    | false => le_rfl
    | true => hWitness
  simp only [collapsedTensor, WeightedTensor.UpperStack, WeightedTensor.addWeightAt, WeightedTensor.withGeometry, id]
  refine add_le_add (sum_le_sum fun v _ => add_le_add le_rfl ?_) le_rfl
  split_ifs
  exacts [key _, le_rfl]

theorem le_liftIndex_of_ex_le {P : Condition H K'} {P' : Condition H K''} (hP : (P.toTensor3 h h).T ≠ 0)
    (hWitness : P.ex F h h h ≤ P'.ex F h h h) (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : Le F h s G (spreadPenalty R G ^ 2) (P.liftIndex K) (P'.liftIndex K) := by
  have hP' : (P'.toTensor3 h h).T ≠ 0 := fun e =>
    lt_irrefl 0 (((WeightedTensor.ex_pos_of_ne_zero F h hP).trans_le hWitness).trans_eq (ite_eq_left e : WeightedTensor.ex F h _ = 0))
  have hrv : (P.toTensor3 h h).eval3 F ≤ (P'.toTensor3 h h).eval3 F := by
    rw [Condition.ex, Condition.ex] at hWitness
    simpa [WeightedTensor.ex, hP, hP', div_le_div_iff_of_pos_right hh] using hWitness
  intro Z
  calc _ ≤ _ := ex_lift_le_collapsed F hP Z hG hh.le hR hd
    _ ≤ _ := mul_le_mul_of_nonneg_right (((collapsed_degenerates F hrv Z).ex_le F hG).trans
      (ex_collapsed_le_lift F hP' Z hG hh.le hR hd)) (spreadPenalty_pos R G).le
    _ = _ := by ring

end AuxiliaryTheory.PlanarValuation.BlockCalculus.Condition
