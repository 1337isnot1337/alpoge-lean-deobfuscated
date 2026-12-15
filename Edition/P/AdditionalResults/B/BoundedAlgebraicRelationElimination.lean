/- Reading edition
Encodes polynomial equations and coefficient nonvanishing using auxiliary variables to
derive explicit algebraic size bounds under substitution and elimination.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.E.EffectiveAlgebraicBoundStatements
import P.AdditionalResults.B.BoundedPolynomialExceptionalSets
set_option autoImplicit false

namespace BoundConditions
open MvPolynomial EffectiveAlgebra.Vojta EffectiveAlgebra.Nullstellensatz2 SupplementaryConsequences SupplementaryConsequences.B.Z
open Fintype (card)
namespace HasBoundedAlgebraicRelation
theorem bound_of_parameter_bounds {j R M k : ℕ} (hM : Le j R M) (hk : Le j R k) : Le (j + 4 + 2) R (uniformCertificateBound M k) := by
  unfold uniformCertificateBound
  exact .pow (Le.mono (.add (.add hk hM) .discriminant_estimates_le_bound) (by omega)) (.mul .discriminant_estimates_le_bound (.pow (.add hM .discriminant_estimates_le_bound) .discriminant_estimates_le_bound))
theorem bounded_X_sub_X3 {σ : Type} (a b : σ) : Bounded2 1 (X a - X b : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp), (Finset.sum_le_card_nsmul _ _ 1 fun a _ => ?_).trans ?_⟩
  · simp only [coeff_sub, X, coeff_monomial]
    split_ifs <;> simp
  · simpa using (Finset.card_le_card (support_sub ..)).trans ((Finset.card_union_le _ _).trans (by simp [support_X]) : _ ≤ 2)
theorem exceptional_comp_ring_hom {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {t : σ → A} (h : Exceptional2 g t) : Exceptional2 g (φ ∘ t) :=
  let ⟨H, a, b, c⟩ := h; ⟨H, a, b, (aeval_mem_of_total_degree_le φ t H).symm.trans (by rw [c, map_zero])⟩

variable {L τ κ : Type} [Field L] [CharZero L]
noncomputable def auxiliaryPolynomialSystem2 (H : κ → MvPolynomial (Option τ) ℤ) (R : MvPolynomial (Option κ) ℤ) (j : ℕ) :
    Option κ ⊕ Option κ → MvPolynomial (Option τ ⊕ κ ⊕ Option κ) ℤ
  | .inl (some l) => rename (fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) (H l)
  | .inl none => rename (fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) R
  | .inr (some l) => rename (.inl ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff * X (.inr (.inr (some l))) - 1
  | .inr none => rename (.inr ∘ .inl) ((optionEquivLeft ℤ κ R).coeff j) * X (.inr (.inr none)) - 1
variable {H : κ → MvPolynomial (Option τ) ℤ} {R : MvPolynomial (Option κ) ℤ} {j : ℕ}
omit [CharZero L] in
theorem exists_auxiliary_solution_iff {c : Option τ → L} : (∃ z, ∀ i, aeval (Sum.elim c z) (auxiliaryPolynomialSystem2 H R j i) = 0) ↔ ∃ w : κ → L,
    (∀ l, aeval (fun o : Option τ => o.elim (w l) (c ∘ some)) (H l) = 0 ∧ aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff ≠ 0) ∧
      aeval (fun o : Option κ => o.elim (c none) w) R = 0 ∧ aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 := by
  have E : ∀ (z : κ ⊕ Option κ → L) l, (Sum.elim c z ∘ fun o : Option τ => o.elim (.inr (.inl l)) fun t => .inl (some t)) =
    fun o => o.elim (z (.inl l)) (c ∘ some) := fun z l => funext (by rintro (_ | _) <;> rfl)
  have E' : ∀ z : κ ⊕ Option κ → L, (Sum.elim c z ∘ fun o : Option κ => o.elim (.inl none) fun l => .inr (.inl l)) =
    fun o => o.elim (c none) (z ∘ .inl) := fun z => funext (by rintro (_ | _) <;> rfl)
  simp only [Sum.forall, Option.forall, auxiliaryPolynomialSystem2, Sum.elim_inr, map_sub, map_mul, aeval_rename, aeval_X, map_one, sub_eq_zero, E, E']
  exact ⟨fun ⟨z, s⟩ => ⟨z ∘ .inl, fun l => ⟨s.1.2 l, left_ne_zero_of_mul_eq_one (s.2.2 l)⟩, s.1.1, left_ne_zero_of_mul_eq_one s.2.1⟩,
    fun ⟨w, p, q⟩ => ⟨Sum.elim w fun o => o.elim (aeval w ((optionEquivLeft ℤ κ R).coeff j))⁻¹
      fun l => (aeval (c ∘ some) (optionEquivLeft ℤ τ (H l)).leadingCoeff)⁻¹, ⟨q.1, fun l => (p l).1⟩, mul_inv_cancel₀ q.2,
        fun l => mul_inv_cancel₀ (p l).2⟩⟩
theorem exists_root_of_pow_eq [Fintype τ] [Fintype κ] {y : τ → L} {w : κ → L} {a : L} {k M : ℕ} (i : AlgebraicIndependent ℚ y) (h : ∀ l, AlgOfSize2 k y (w l))
    (b : Bounded2 k R) (e : aeval (fun o : Option κ => o.elim a w) R = 0) (n : aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0)
    (hM : card κ + (card κ + 1) ≤ M) : AlgOfSize2 (uniformCertificateBound M (k + 2)) y a := by
  choose H H0 heightsBoundedBy hEval88 using h
  obtain ⟨μ, o, m, h⟩ := B.rel (Option τ) _ _ M (k + 2) (auxiliaryPolynomialSystem2 H R j) (by simpa only [Fintype.card_sum, Fintype.card_option] using hM) (by
    rintro ((_ | l) | (_ | l))
    · exact bounded_mono183 (bounded_rename23 b _)
    · exact bounded_mono183 (bounded_rename23 (heightsBoundedBy l) _)
    · exact bounded_sub6 (bounded_mul49 (bounded_rename23 (bounded_coeff_optionEquiv b _) _) (bounded_X7 _)) b1
    · exact bounded_sub6 (bounded_mul49 (bounded_rename23 (bounded_coeff_optionEquiv (heightsBoundedBy l) _) _) (bounded_X7 _)) b1)
    fun Ω _ _ c s i => by
      obtain ⟨w, p, q, r⟩ := exists_auxiliary_solution_iff.1 s
      have := left_independent_input_proof (u := c ∘ some) (algebraicIndependent_iff2.1 i) (by
        rintro (_ | t)
        exacts [algebraic_trans (by rintro _ ⟨l, rfl⟩; exact flagWeights_of_aeval_eq_zero (p l).1 (p l).2) (flagWeights_of_aeval_eq_zero q r), algebraic_of_mem ⟨t, rfl⟩])
      simp at this
  exact ⟨μ, o, m, h L _ (exists_auxiliary_solution_iff.2 ⟨w, fun l => ⟨hEval88 l, lead i (H0 l)⟩, e, n⟩)⟩
end HasBoundedAlgebraicRelation

theorem curve_valuation_ratio_cases : AlgebraicSizeClosure := fun L τ κ _ _ _ _ g y w i hIndexSpec hTorsion h => by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap SupportingFramework.AlgNumbers L).injective
  have : Algebra.IsAlgebraic ℤ SupportingFramework.AlgNumbers := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 (AlgebraicClosure.isAlgebraic ℚ)
  have hIndependentOverRat : ∀ {σ : Type} {u : σ → L}, AlgebraicIndependent SupportingFramework.AlgNumbers u → AlgebraicIndependent ℚ u := fun i =>
    algebraicIndependent_iff2.2 (i.restrictScalars (algebraMap ℤ SupportingFramework.AlgNumbers).injective_int)
  have x : ∀ {j}, Le j (T 0 g) g := .pairSub (self_le_T 0 g)
  have hLinearExprBound : Le 3 (T 0 g) (2 * g + 1 + 2) := .add (.add (.mul .discriminant_estimates_le_bound x) .discriminant_estimates_le_bound) .discriminant_estimates_le_bound
  have F : B.StructuralData (2 * g) y w := ⟨hIndependentOverRat i, by omega, fun l => exceptional_mono3 (h l).2 (by omega)⟩
  have hEvalZeroBound : ∀ (R : MvPolynomial (Option κ) ℤ) (a : L) (j : ℕ), Bounded2 (2 * g + 1) R → aeval (fun o : Option κ => o.elim a w) R = 0 →
      aeval w ((optionEquivLeft ℤ κ R).coeff j) ≠ 0 → BoundedAlgebraicPresentation y (T 20 g) a := fun R a j b e n =>
    ⟨hIndexSpec.trans (self_le_T _ _), exceptional_mono3 (HasBoundedAlgebraicRelation.exists_root_of_pow_eq (M := 2 * g + 1) (hIndependentOverRat i) (fun l => exceptional_mono3 (h l).2 (by omega)) b e n (by omega))
      (boostedConfig (3 + 4 + 2) 0 (HasBoundedAlgebraicRelation.bound_of_parameter_bounds (hLinearExprBound.of_le2 (by omega)) hLinearExprBound))⟩
  refine ⟨fun P a b n e => ?_, fun a q => ⟨hIndexSpec.trans (self_le_T _ _), exceptional_mono3 (B.curve_valuation_ratio_cases L τ κ _ y w a F (quotOfSize_of_comp (t := w) id q (by omega)))
      (boostedConfig (8 + (3 + 1)) 0 (Le.T 8 (hLinearExprBound.of_le2 (by omega))))⟩,
    fun a hASpec ⟨_, H, H0, b, e⟩ => hEvalZeroBound H a (optionEquivLeft ℤ κ H).natDegree (bounded_mono183 b) e (lead (hIndependentOverRat hASpec) H0),
    fun n => exceptional_mono3 (F.exceptional_of_dependent (u := w) (k := 2 * g + 1) (fun l => quotOfSize_var l (by omega)) (by omega) (by omega) fun i => n (i.extendScalars SupportingFramework.AlgNumbers))
      (boostedConfig (3 + 4 + 2) 0 (HasBoundedAlgebraicRelation.bound_of_parameter_bounds (.mul .discriminant_estimates_le_bound (.mul .discriminant_estimates_le_bound x)) hLinearExprBound)),
    fun g1 t => ⟨hIndexSpec, X none - X (some t), sub_ne_zero.2 (X_injective.ne nofun), bounded_mono183 (HasBoundedAlgebraicRelation.bounded_X_sub_X3 _ _), by simp⟩,
    fun c e => ⟨hIndexSpec, reductionDefect (f := fun _ : Unit => none) (fun _ _ _ => rfl) (HasBoundedAlgebraicRelation.exceptional_comp_ring_hom (algebraMap SupportingFramework.AlgNumbers L) e) le_rfl⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, aeval w (P.coeff j) ≠ 0 := not_forall.1 fun z => n (Polynomial.ext fun j => by rw [Polynomial.coeff_map]; exact z j)
  obtain ⟨R, rfl⟩ := (optionEquivLeft ℤ κ).surjective P
  exact hEvalZeroBound R a j ((shiftedVertexProduct κ κ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R b) ((eval_optionEquivLeft_eq_aeval2 a w R).symm.trans e) hj
end BoundConditions
