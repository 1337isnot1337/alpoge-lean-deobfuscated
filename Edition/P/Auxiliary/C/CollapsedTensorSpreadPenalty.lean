/- Reading edition
Defines an exponential spread penalty and a collapsed tensor, shows lifted blocks and
collapsed tensors have comparable exponents up to this penalty, and deduces comparisons of
lifts from exponent inequalities.
-/

module

public import P.Auxiliary.L.LiftAttachmentEquivalence

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus.Condition
open Flat (halfSupportIntegral)
variable {H : LabelSpace} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat) {h s G R : ℝ}

def spreadPenalty (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem spreadPenalty_pos (R G : ℝ) : 0 < spreadPenalty R G := Real.exp_pos _

theorem exp_spread_excess_le {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((halfSupportIntegral (Sum.elim (fun v : coreSides H.L => H.stageFactor h s v) q) - halfSupportIntegral fun v : coreSides H.L => H.stageFactor h s v) *
      Real.log (Fintype.card Bool) / G) ≤ spreadPenalty R G := by
  have h1 : halfSupportIntegral (Sum.elim (fun v : coreSides H.L => H.stageFactor h s v) q) ≤ h + Real.pi * R := by
    refine spread_le_add_pi_mul _ hh hR ?_
    rintro (⟨v, hWitness⟩ | p)
    · simp only [coreSides, mem_insert, mem_singleton] at hWitness
      rcases hWitness with rfl | rfl
      exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩]
    · exact (hq p).imp_right fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩
  have h2 := H.h_le_spread_core hh s
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [spreadPenalty, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def collapsedTensor (P : Condition H K') (Z : Condition H K) (h s : ℝ) : WeightedTensor :=
  ((rightBlankBlock H K ⊞ Z).toTensor3 h s).addWeightAt .o fun x => (branchSelector P h (component2 (rightBlankBlock H K) Z h s .o x)).eval3 F

theorem selector_T_ne_zero {P : Condition H K'} (hP : (P.toTensor3 h h).T ≠ 0) : ∀ m, (branchSelector P h m).T ≠ 0 := by
  rintro (_ | _)
  exacts [triv_T_ne_zero, hP]

theorem ex_lift_le_collapsed {P : Condition H K'} (hP : (P.toTensor3 h h).T ≠ 0) (Z : Condition H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (P.liftIndex K ⊞ Z).ex F h s G ≤ (collapsedTensor F P Z h s).ex F G * spreadPenalty R G := by
  have h1 := ((WeightedTensor.forward_to_copy_label ((P.liftIndex K ⊞ Z).toTensor3 h s) .o (component2 (P.liftIndex K) Z h s .o) H.d).trans
    (lifted_attached_equivalent P Z h s).1).ex_le F hG
  have h2 := WeightedTensor.ex_attach_le_ex_add_weight_mul F ((rightBlankBlock H K ⊞ Z).toTensor3 h s) (coreSides H.L) (component2 (rightBlankBlock H K) Z h s) (toTensor_add_separates _ _ h s) o_mem_coreSides
    (branchSelector P h) (selector_T_ne_zero hP) hG
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (exp_spread_excess_le _ hG hh hR ?_) (WeightedTensor.ex_nonneg F _ _)))
  rintro ⟨_ | _, v⟩
  · exact v.elim
  · rcases v with _ | _ | _ | l
    exacts [.inl (norm_zero.trans_le hR), .inr rfl, .inr rfl, .inl (hd l)]

theorem ex_collapsed_le_lift {P : Condition H K'} (hP : (P.toTensor3 h h).T ≠ 0) (Z : Condition H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (collapsedTensor F P Z h s).ex F G ≤ (P.liftIndex K ⊞ Z).ex F h s G * spreadPenalty R G := by
  have h1 := WeightedTensor.ex_add_weight_le_ex_attach F ((rightBlankBlock H K ⊞ Z).toTensor3 h s) .o (component2 (rightBlankBlock H K) Z h s .o) (branchSelector P h) (selector_T_ne_zero hP) hG
  have h2 := WeightedTensor.ex_copy_label_le F ((P.liftIndex K ⊞ Z).toTensor3 h s) (coreSides H.L) (component2 (P.liftIndex K) Z h s) (toTensor_add_separates _ _ h s) o_mem_coreSides H.d hG
  exact h1.trans (((lifted_attached_equivalent P Z h s).2.ex_le F hG).trans (h2.trans
    (mul_le_mul_of_nonneg_left (exp_spread_excess_le _ hG hh hR fun l => .inl (hd l)) (WeightedTensor.ex_nonneg F _ _))))

theorem collapsed_degenerates {P : Condition H K'} {P' : Condition H K''} (hWitness : (P.toTensor3 h h).eval3 F ≤ (P'.toTensor3 h h).eval3 F) (Z : Condition H K) :
    (collapsedTensor F P Z h s).Reaches (collapsedTensor F P' Z h s) := by
  refine comparison_of_local_map id (fun v _ _ e => e v rfl) (fun _ => rfl) fun x _ => ?_
  have e := fun g => weight_addVertexWeight ((rightBlankBlock H K ⊞ Z).toTensor3 h s) .o g x
  refine (e _).trans_le (le_of_le_of_eq (add_le_add le_rfl ?_) (e _).symm)
  obtain ⟨a, b, k, x, rfl⟩ := CellSide.exists_assemble_eq x
  rcases a with a | a
  exacts [hWitness, le_rfl]

theorem le_liftIndex_of_ex_le {P : Condition H K'} {P' : Condition H K''} (hP : (P.toTensor3 h h).T ≠ 0) (hWitness : P.ex F h h h ≤ P'.ex F h h h)
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (spreadPenalty R G ^ 2) (P.liftIndex K) (P'.liftIndex K) := by
  intro Z
  have hP' : (P'.toTensor3 h h).T ≠ 0 := fun h0 => (WeightedTensor.ex_pos_of_ne_zero F h hP).not_ge (hWitness.trans_eq (ite_eq_left h0))
  have hv' : (P.toTensor3 h h).eval3 F ≤ (P'.toTensor3 h h).eval3 F := by
    rwa [ex, ex, WeightedTensor.ex, WeightedTensor.ex, ite_eq_right hP, ite_eq_right hP', Real.exp_le_exp,
      div_le_div_iff_of_pos_right hh] at hWitness
  have h1 := ex_lift_le_collapsed F (s := s) hP Z hG hh.le hR hd
  have h2 := ((collapsed_degenerates F (s := s) hv' Z).ex_le F hG).trans (ex_collapsed_le_lift F hP' Z hG hh.le hR hd)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (spreadPenalty_pos R G).le).trans_eq ?_)
  ring

end AuxiliaryTheory.PlanarValuation.BlockCalculus.Condition
