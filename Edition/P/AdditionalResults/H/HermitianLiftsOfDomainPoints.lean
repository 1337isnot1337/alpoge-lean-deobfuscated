/- Reading edition
Proves that domain points admit Hermitian lifts by building an algebraically closed field
with a transcendence basis indexed by the needed parameter data.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.D.DehomogenizedGenericFormRoots
import P.AdditionalResults.L.LiftingBoundedAlgebraicFamilies
import P.AdditionalResults.C.CoordinateFieldsAndTranscendenceDegree
set_option autoImplicit false

namespace ValuationHeights3.M.P
end ValuationHeights3.M.P
namespace DynamicalHeightDescent.M.P
open ValuationHeights3 ValuationHeights3.M.P
variable [HeightEliminationData]
open MvPolynomial IntermediateField BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta SupplementaryConsequences.B.Z DynamicalHeightDescent.M.K
open SupplementaryConsequences.C (polynomialFromCoefficients)
attribute [local irreducible] SupplementaryConsequences.slotDegree

theorem simultaneous_point_specialisation : SimultaneousPointSpecialisation := fun M κ δ σ Ω _ _ β hFourthRoots I hI q S j m l hLift => by
  classical
  obtain ⟨L, _, _, _, y, tb⟩ := vertexProduct Ω (Fin m × Fin κ)
  have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  have inj : ∀ i : Fin m, Function.Injective fun p : Fin κ => (i, p) := fun i => Prod.mk_right_injective i
  have o : β (σ.h σ.μ) = 1 := (algebraMap Ω L).injective ((hFourthRoots L).one.trans (map_one _).symm)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ j := l
  have km : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding σ.e
  have c := hLift.2.1
  simp only [Fintype.card_fin] at c
  have t1 : 4 * j + 4 ≤ T 11 j := boostedConfig 2 0 (.add (.mul (j := 0) .discriminant_estimates_le_bound (.pairSub (self_le_T 0 j))) .discriminant_estimates_le_bound)
  have t2 : T 5 j ≤ T 11 j := T_mono (by omega) le_rfl
  have hTLe : T 8 (T 11 j) ≤ T 25 j := boostedConfig 9 11 (Le.T 8 (j := 0) (.pairSub le_rfl))
  let β' := algebraMap Ω L ∘ β
  obtain ⟨w, hwSucc, hw⟩ : ∃ w : Fin m → Fin (κ + 1) → L, (∀ i (p : Fin κ), w i p.succ = y (i, p)) ∧ ∀ i, eval (w i) (dehomogenizedForm (β' ∘ σ.h)) = 0 := by
    choose θ hθ using fun i => exists_root_of_pow_eq (tb.1.comp _ (inj i)) (β ∘ σ.h) σ.deg σ.pos o
    exact ⟨fun i => Fin.cons (θ i) _, fun _ _ => rfl, fun i => (aeval_dehomogenized_form _ _).symm.trans (hθ i)⟩
  let Y := fun i => Sum.elim (β' ∘ S) fun p : Fin κ => w i p.succ
  have iY : ∀ i, AlgebraicIndependent ℚ (Y i) := fun i => by
    convert (hLift.1.sumElim_comp (tb.1.comp _ (inj i))).comp _ Sum.swap_leftInverse.injective using 1
    funext t; rcases t with t | p
    exacts [rfl, hwSucc i p]
  have hBProp : ∀ i, B.StructuralData (T 11 j) (Y i) (Sum.elim β' (w i)) := fun i => ⟨iY i, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, by
    rintro (t | p)
    · obtain ⟨H, a, b, c⟩ := algOfSize_map4 (algebraMap Ω L) (hLift.2.2 t)
      exact reductionDefect (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
        ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ (by omega)
    · exact p.cases (budget (β := β') (S := S) ⟨algebraicIndependent_map_ringHom _ hLift.1, hLift.2.1, fun l => algOfSize_map4 _ (hLift.2.2 l)⟩ σ.h σ.deg (hFourthRoots L).one (hw i) (by omega) (by omega))
        fun p => exceptional_mono3 (alg_of_size_coordinate (Y i) (.inr p)) (by omega)⟩
  have al : ∀ (E : IntermediateField Ω L) i a g, (∀ p, y (i, p) ∈ E) → AlgOfSize2 g (Y i) a → IsAlgebraic E a := fun E i a g u h =>
    is_algebraic_of_alg_of_size3 (iY i) h (by
      rintro (t | p)
      exacts [⟨algebraMap Ω E (β (S t)), rfl⟩, ⟨⟨_, u p⟩, (hwSucc i p).symm⟩])
  let E := fun i => algebraicClosure (adjoin Ω (y '' {p | p.1 ≠ i})) L
  have cl : ∀ i, IsAlgClosed (E i) := fun i => (algebraicClosure.isAlgClosure _ L).isAlgClosed
  have G : ∀ i (P : FinSuccPolynomial κ (E i)), aeval (w i) P = 0 → dehomogenizedForm ((algebraMap Ω (E i) ∘ β) ∘ σ.h) ∣ P := fun i =>
    gen (E i) L κ _ (w i) (dehomogenize_eq_dehomogenized_form (K := E i) _ ▸ (hFourthRoots (E i)).dehomogenization_irreducible) (funext (hwSucc i) ▸ algebraic_independent_over_closure_adjoin tb.1 {p | p.1 ≠ i} (inj i) fun _ h => h rfl)
      ((aeval_dehomogenized_form _ _).trans (hw i))
  let a := fun i l => eval (w i) (dehomogenizedForm (β' ∘ σ.a l))
  have a0 : ∀ i, a i (σ.e 0) ≠ 0 := fun i z => (hFourthRoots (E i)).del (by
    rw [TaggedSlotIndex.IsMember2, bind₁_X_right, dehomogenize_eq_dehomogenized_form, dehomogenize_eq_dehomogenized_form]
    exact G i _ ((aeval_dehomogenized_form _ _).trans z))
  let x := fun i l => a i l / a i (σ.e 0)
  have hxSucc : ∀ i (p : Fin κ), x i (σ.e p.succ) = w i p.succ := fun i p => by
    obtain ⟨Q, e⟩ := (hFourthRoots L).boundedPolyCount_bound p
    have := congrArg (eval (w i)) e
    rw [map_sub, map_mul, map_mul, eval_X, dehomogenize_eq_dehomogenized_form, dehomogenize_eq_dehomogenized_form, dehomogenize_eq_dehomogenized_form, hw, zero_mul, sub_eq_zero] at this
    exact (div_eq_iff (a0 i)).2 (this.trans (mul_comm _ _))
  have hxProp : ∀ i l, AlgOfSize2 (T 25 j) (Y i) (x i l) := fun i l => exceptional_mono3 (B.curve_valuation_ratio_cases L _ _ _ _ _ _ (hBProp i) ⟨up (.inl ∘ σ.a l) .inr, up (.inl ∘ σ.a (σ.e 0)) .inr,
    bounded_mono183 (bounded_up _ _ (by omega) (by omega)) t2, bounded_mono183 (bounded_up _ _ (by omega) (by omega)) t2, (aeval_up2 _ _ _).trans_ne (a0 i), by
      rw [aeval_up2, aeval_up2]; exact mul_div_cancel₀ _ (a0 i)⟩) hTLe
  refine ⟨L, _, ‹_›, ‹_›, _, x, ⟨fun i => ⟨?_, _, div_self (a0 i)⟩, fun s => ?_⟩, fun i => div_self (a0 i), by simpa only [hxSucc, hwSucc] using tb,
    by simp only [hxSucc]; exact hxProp, fun b z sp h => ?_⟩
  · rw [show x i = (a i (σ.e 0))⁻¹ • a i from funext fun l => div_eq_inv_mul _ _]
    refine Compatibility.On2.smul hI.1 (fun P p => Compatibility.mem_of_homogeneous_components_mem fun n => ?_) _
    obtain ⟨Q, e⟩ := (hI.2 _ n (homogeneousComponent_isHomogeneous n P)).1 (hI.1 P p n)
    have := congrArg (aeval (w i)) e
    simp only [aeval_bind₁, map_mul, dehomogenize_eq_dehomogenized_form, aeval_dehomogenized_form] at this
    exact this.trans (mul_eq_zero_of_left (hw i) _)
  · have := TranscDegree.trdeg_range_of_algebraic_independent (tb.1.comp (fun p : s × Fin κ => (p.1.1, p.2)) (Subtype.val_injective.prodMap Function.injective_id))
    refine Eq.trans (le_antisymm (TranscDegree.trdeg_le_of_algebraic_extension ?_) (TranscDegree.trdeg_le_of_algebraic_extension ?_)) (this.trans (by simp))
    · rintro _ ⟨i, u, l, rfl⟩
      exact al _ i _ _ (fun p => subset_adjoin _ _ ⟨(⟨i, u⟩, p), rfl⟩) (hxProp i l)
    · rintro _ ⟨p, rfl⟩
      exact TranscDegree.of_mem_subring (subset_adjoin _ _ ⟨_, p.1.2, _, ((hxSucc _ _).trans (hwSucc _ _)).symm⟩)
  choose w' h1 h2 h3 using h
  simp only [dehomogenize_eq_dehomogenized_form] at h1 h2 h3
  have k : ∀ s : Finset (Fin m), Specialises2 (Sum.elim β' fun p : Fin m × Fin (κ + 1) => if p.1 ∈ s then w p.1 p.2 else 0)
      (Sum.elim b fun p => if p.1 ∈ s then w' p.1 p.2 else 0) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine denominator_mul_inv_height_pow_le (v := β') (fun f e => sp f ((map_eq_zero (algebraMap Ω L)).1 ((aeval_mem_of_total_degree_le _ _ _).trans e))) ?_
      rintro (t | p)
      exacts [⟨X t, 1, by simp, by simp, by simp⟩, ⟨0, 1, by simp, by simp, by simp⟩]
    | insert i s n ih =>
      obtain ⟨v, e⟩ : ∃ v : Fin m × Fin (κ + 1) → E i, ∀ p, (v p : L) = if p.1 ∈ s then w p.1 p.2 else 0 := ⟨fun p => ⟨if p.1 ∈ s then w p.1 p.2 else 0, by
        split_ifs with u
        exacts [mem_algebraicClosure_iff.2 (al _ p.1 _ _ (fun r => subset_adjoin _ _ ⟨(p.1, r), fun o : p.1 = i => n (o ▸ u), rfl⟩)
          ((hBProp p.1).2.2 (.inr p.2))), zero_mem _]⟩, fun _ => rfl⟩
      have e' : algebraMap (E i) L ∘ Sum.elim (algebraMap Ω (E i) ∘ β) v = Sum.elim β' fun p => if p.1 ∈ s then w p.1 p.2 else 0 :=
        funext (Sum.rec (fun _ => rfl) e)
      have := exponent_arith_bound (v := Sum.elim (algebraMap Ω (E i) ∘ β) v) (fun f z => ih f (by rw [← e', ← aeval_mem_of_total_degree_le, z, map_zero])) (.inl ∘ σ.h) σ.deg
        (hFourthRoots (E i)).one (G i) (h1 i)
      rw [e'] at this
      refine denominator_mul_inv_height_pow_le this ?_
      rintro (t | ⟨l, p⟩)
      · exact ⟨X (.inr (.inl t)), 1, by simp, by simp, by simp⟩
      rcases eq_or_ne l i with rfl | u
      exacts [⟨X (.inl p), 1, by simp, by simp, by simp⟩, ⟨X (.inr (.inr (l, p))), 1, by simp, by simp [u], by simp [u]⟩]
  have k := k Finset.univ
  simp only [Finset.mem_univ, if_true] at k
  refine denominator_mul_inv_height_pow_le k ?_
  rintro (t | ⟨i, l⟩)
  · exact ⟨X (.inl t), 1, by simp, by simp [β'], by simp⟩
  · refine ⟨up (.inl ∘ σ.a l) fun p => .inr (i, p), up (.inl ∘ σ.a (σ.e 0)) fun p => .inr (i, p), ?_⟩
    simp only [aeval_up2]
    exact ⟨h2 i, mul_div_cancel₀ _ (a0 i), (h3 i l).symm⟩

end DynamicalHeightDescent.M.P
