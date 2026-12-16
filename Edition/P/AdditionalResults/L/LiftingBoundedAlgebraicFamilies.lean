/- Reading edition
Constructs lifts with algebraically independent selected coordinates and uses nonsingular
polynomial relations to obtain specialization models controlling bounded quotients.
-/

import P.AdditionalResults.B.BoundedPolynomialRelationsAndQuotients
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SupplementaryConsequences.B
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.SubstMap Z
open ArithmeticCore.V (RationalPoint2)
open Fintype (card)
namespace Z
theorem alg_of_size_coordinate {τ A : Type} [CommRing A] (t : τ → A) (i : τ) : AlgOfSize2 2 t (t i) :=
  ⟨X none - X (some i), sub_ne_zero.2 (X_injective.ne (by simp)), bounded_sub6 (bounded_X7 _) (bounded_X7 _), by simp⟩
theorem algOfSize_map4 {τ A B : Type} [Finite τ] [CommRing A] [CommRing B] (f : A →+* B) {g} {t : τ → A} {a} (h : AlgOfSize2 g t a) :
    AlgOfSize2 g (f ∘ t) (f a) := let ⟨H, a, b, c⟩ := h; ⟨H, a, b, by rw [← comp_option_elim, ← aeval_mem_of_total_degree_le, c, map_zero]⟩
variable {F K ι π : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Fintype ι] [Fintype π] {S : Finset ι} {g G : ℕ}
theorem lift (x₀ : ι ⊕ π → F) (ρ : ι → MvPolynomial (Option S) ℤ)
    (r : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (ρ i) = 0)
    (d : ∀ i, aeval (fun o : Option S => o.elim (x₀ (.inl i)) fun t : S => x₀ (.inl t)) (pderiv none (ρ i)) ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (x : ι ⊕ π → K) (z : RationalPoint2 K F), InvMemOfValNeZero z ∧ (∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) ∧
      (∀ i ∉ S, aeval (fun o : Option S => o.elim (x (.inl i)) fun t : S => x (.inl t)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id) := by
  classical
  have hSubstRename : ∀ (p : Empty → F) (f : Option S → ι ⊕ π) P, subst p (rename (.inr ∘ f) P) = aeval (fun o => X (f o)) P :=
    fun p f P => aeval_rename _ _ _
  obtain ⟨K, _, inst, x, z, lc, -, v, s, i, -⟩ := regular_system_lift2 ℚ F Empty (ι ⊕ π) ⟨⊤, (Rat.castHom F).comp (Subring.subtype _)⟩ Empty.elim
    (S.disjSum Finset.univ) (Sum.elim (fun i => rename (.inr ∘ fun o : Option S => .inl (o.elim i Subtype.val)) (ρ i)) 0) x₀
    (fun k => k.elim) Subfield.closure_univ (by
      refine ⟨?_, fun v p q => funext fun i => if m : i ∈ S.disjSum Finset.univ then p i m else ?_⟩
      · rintro (i | i) m
        · simp only [Sum.elim_inl, hSubstRename, aeval_aeval_X_comp]
          exact (congrArg (aeval · (ρ i)) (comp_option_elim (x₀ ∘ .inl) i Subtype.val)).trans (r i)
        · simp at m
      · rcases i with i | i
        · have := q _ m
          simp only [Sum.elim_inl, hSubstRename] at this
          exact coeff_eq_zero_of_partial_relation S x₀ v i _ (d i) p this
        · simp at m)
  have := algebraRat.charZero K
  obtain rfl : inst = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  refine ⟨K, _, this, x, z, lc, v, fun i m => ?_, i.comp (fun t : S ⊕ π => ⟨Sum.map Subtype.val id t, by rcases t with t | t <;> simp⟩)
    fun _ _ h => Subtype.val_injective.sumMap Function.injective_id (congrArg Subtype.val h)⟩
  have := s (.inl i) (by simpa using m)
  simp only [Sum.elim_inl, aeval_rename] at this
  exact (congrArg (aeval · (ρ i)) (comp_option_elim (x ∘ .inl) i Subtype.val)).symm.trans this
theorem mem_valuationRing_of_quotOfSize {x : ι → K} {x₀ : ι → F} {z : RationalPoint2 K F} (lc : InvMemOfValNeZero z) (v : ∀ i, x i ∈ z.A ∧ z.val (x i) = x₀ i) {ε : π → ι}
    (hRelated4 : StructuralData G (x ∘ ε) x) (e : ¬ Exceptional2 (T 8 G) (x₀ ∘ ε)) {a} (h : QuotOfSize2 G x a) : a ∈ z.A := by
  obtain ⟨p, q, -, map_u_eq_swapped_level, n, o⟩ := h
  let x' : ι → z.A := fun i => ⟨x i, (v i).1⟩
  have hAevalCoe : ∀ P : MvPolynomial ι ℤ, ((aeval x' P : z.A) : K) = aeval x P := fun P => aeval_mem_of_total_degree_le z.A.subtype x' P
  have hValEq : ∀ a : z.A, z.val a = z.φ a := fun a => dif_pos a.2
  obtain ⟨μ, m0, hMuSpec, hIsFormulaMem⟩ := curve_valuation_ratio_cases K _ _ G _ x (aeval x q) hRelated4 ⟨q, 1, map_u_eq_swapped_level, b1, by simp, by simp⟩
  rw [← inv_mul_cancel_left₀ n a, o, ← hAevalCoe p]
  rw [← hAevalCoe q] at n hIsFormulaMem ⊢
  refine mul_mem (lc _ (aeval x' q).2 fun h => e ?_) (aeval x' p).2
  obtain ⟨j, hjSpec, hjEval⟩ := hLowMul z.φ (t := x' ∘ ε) m0 n hIsFormulaMem ((hValEq _).symm.trans h)
  exact ⟨_, hjSpec, bounded_coeff_optionEquiv hMuSpec j, by rwa [show x₀ ∘ ε = z.φ ∘ x' ∘ ε from funext fun t => (v _).2.symm.trans (hValEq (x' _))]⟩
theorem push {L : Type} [Field L] (φ : K →+* L) (z : RationalPoint2 K F) : ∃ z' : RationalPoint2 L F, ∀ a ∈ z.A, φ a ∈ z'.A ∧ z'.val (φ a) = z.val a := by
  refine ⟨⟨z.A.map φ, z.φ.comp (z.A.equivMapOfInjective φ φ.injective).symm.toRingHom⟩, fun a m => ⟨⟨a, m, rfl⟩, ?_⟩⟩
  unfold RationalPoint2.val
  rw [dif_pos ⟨a, m, rfl⟩, dif_pos m]
  exact congrArg z.φ ((z.A.equivMapOfInjective φ φ.injective).symm_apply_apply ⟨a, m⟩)
theorem weightedColumnBlocks {x : ι ⊕ π → K} (i : AlgebraicIndependent ℚ (x ∘ Sum.map (Subtype.val : S → ι) id)) (c : 2 * (card ι + card π) ≤ g) (l : 2 ≤ g)
    (A : ∀ i, AlgOfSize2 g (fun t : S => x (.inl t)) (x (.inl i))) : StructuralData g (x ∘ Sum.map (Subtype.val : S → ι) id) x := by
  have : card S ≤ card ι := Fintype.card_le_of_injective _ Subtype.val_injective
  refine ⟨i, by rw [Fintype.card_sum, Fintype.card_sum]; omega, ?_⟩
  rintro (i | p)
  · obtain ⟨H, a, b, c⟩ := A i
    exact reductionDefect (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
      ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ le_rfl
  · exact exceptional_mono3 (alg_of_size_coordinate (x ∘ Sum.map (Subtype.val : S → ι) id) (.inr p)) l
end Z
theorem definingMatrixHeightBound_of_derivRelation (of_packed_stages : NonExceptionalDerivativeRelation) : DefiningMatrixHeightBound := by
  intro F ι π _ _ _ _ c S y k G hk hG a e
  classical
  have hTPos := self_le_T 2 k
  have hTLarge : 65536 ≤ T 2 k := large_T 2 k
  choose ρ b r d using fun i => of_packed_stages F S _ (c i) k (fun h => e (reductionDefect Sum.inl_injective h (le_tower3 10))) (a i)
  obtain ⟨K, _, _, x, z, lc, v, s, i⟩ := lift (Sum.elim c y) ρ r d
  have E : ∀ {A : Type} (x : ι ⊕ π → A), Sum.elim (fun t : S => (x ∘ .inl) t) (x ∘ .inr) = x ∘ Sum.map (Subtype.val : S → ι) id :=
    fun x => funext (by rintro (_ | _) <;> rfl)
  have h2 : 2 ^ k ≤ T 1 k := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have A : ∀ i, AlgOfSize2 (T 2 k) (fun t : S => x (.inl t)) (x (.inl i)) := fun i => if m : i ∈ S then
    exceptional_mono3 (alg_of_size_coordinate (fun t : S => x (.inl t)) ⟨i, m⟩) (by omega) else ⟨ρ i, fun o => d i (by simp [o]),
      bounded_mono183 (b i) (boostedConfig 1 1 (Le.mul (j := 0) (.pairSub h2) (.pairSub (self_le_T 1 k)))), s i m⟩
  obtain ⟨L, _, _, _, φ, -⟩ := relativeAlgebraicClosure K
  obtain ⟨z', hz⟩ := push φ z
  have hzBound := fun i => (hz _ (v i).1).2.trans (v i).2
  refine ⟨⟨L, (φ ∘ x) ∘ .inl, (φ ∘ x) ∘ .inr, z', ?_, fun i => algOfSize_map4 φ (A i),
    ⟨fun i => hzBound (.inl i), fun p => hzBound (.inr p)⟩, ?_⟩⟩ <;> rw [Sum.elim_comp_inl_inr]
  · rw [E]
    exact weightedColumnBlocks (algebraicIndependent_map_ringHom φ i) (by omega) (by omega) fun i => algOfSize_map4 φ (A i)
  · rintro a ⟨p, q, bp, map_u_eq_swapped_level, n, o⟩
    rw [← aeval_mem_of_total_degree_le, ← aeval_mem_of_total_degree_le] at o
    rw [← aeval_mem_of_total_degree_le] at n
    rw [← inv_mul_cancel_left₀ n a, o, ← map_inv₀, ← map_mul]
    rw [map_ne_zero] at n
    exact (hz _ (mem_valuationRing_of_quotOfSize lc v (weightedColumnBlocks i (by omega) (by omega) fun i => exceptional_mono3 (A i) hG)
      (fun h => e (exceptional_mono3 ((E (Sum.elim c y)).symm ▸ h :) (T_mono (by omega) le_rfl))) ⟨p, q, bp, map_u_eq_swapped_level, n, mul_inv_cancel_left₀ n _⟩)).1

end SupplementaryConsequences.B
