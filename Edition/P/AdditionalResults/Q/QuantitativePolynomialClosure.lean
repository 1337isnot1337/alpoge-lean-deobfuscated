/- Reading edition
Encodes algebraic coefficients by extra variables to bound polynomial substitution,
iteration, differentiation, evaluation, counts of bounded objects, and derivations of
bounded elements.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialMonotonicity
import P.AdditionalResults.I.IntegerPolynomialEvaluationIdentities
import P.AdditionalResults.B.BoundedAlgebraicRelationElimination
import P.AdditionalResults.A.AlgebraicSizeOverEmptyCoordinates
import P.AdditionalResults.F.FiniteSpecializedAlgebraicRootSets
import P.AdditionalResults.M.MultivariatePolynomialSizeEstimates
import P.AdditionalResults.N.NonvanishingPartialDerivativeRelation
import P.AdditionalResults.D.DerivationChainRuleForPolynomials
set_option autoImplicit false
open MvPolynomial BoundContext ArithmeticBackground BoundConditions EffectiveAlgebra.Vojta
open SupplementaryConsequences (boostedConfig le_tower3 self_le_T T_comp_le T_mono)
open SupplementaryConsequences.B.Z (bounded_mono183 bounded_X7 bounded_C3 b1 bounded_sub6 bounded_mul49 bounded_rename23 bounded_coeff_optionEquiv aeval_mem_of_total_degree_le eval_optionEquivLeft_eq_aeval2)
open Fintype (card)
open scoped Classical
noncomputable section
namespace ImportedFramework.K
namespace ArithmeticCompatibleForms

variable {ι σ κ : Type} {g g' : ℕ}
theorem bounded_aeval_int {P : MvPolynomial σ ℤ} (b : Bounded2 g P) {f : σ → MvPolynomial κ ℤ} (h : ∀ i, Bounded2 g' (f i)) :
    Bounded2 (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k, -⟩ := SupplementaryConsequences.shiftedVertexProduct σ κ g g' P P
  exact k b f h
theorem bounded_sum_and_prod5 [Fintype κ] {f : κ → MvPolynomial σ ℤ} (h : ∀ i, Bounded2 g (f i)) :
    Bounded2 (g + card κ) (∑ i, f i) ∧ Bounded2 (card κ * g) (∏ i, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := SupplementaryConsequences.shiftedVertexProduct σ κ g g 0 0
  exact k _ f fun i _ => h i
theorem bounded_coeff_sum_alg_equiv11 {R : MvPolynomial (σ ⊕ κ) ℤ} (b : Bounded2 g R) (m : σ →₀ ℕ) : Bounded2 g ((sumAlgEquiv ℤ σ κ R).coeff m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := SupplementaryConsequences.shiftedVertexProduct σ κ g g 0 0
  exact k R b m
theorem bounded_neg_and_pderiv {P : MvPolynomial σ ℤ} (b : Bounded2 g P) : Bounded2 g (-P) ∧ ∀ i, Bounded2 (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, k, -, -, -, k', -⟩ := SupplementaryConsequences.shiftedVertexProduct σ σ g g P P
  exact ⟨k b, k' b⟩
theorem add_le_tower_zero (g : ℕ) : g + 65536 ≤ SupplementaryConsequences.T 0 g := le_rfl
theorem one_le_tower (k g : ℕ) : 1 ≤ SupplementaryConsequences.T k g := le_trans (by decide : 1 ≤ 65536) (SupplementaryConsequences.large_T k g)
theorem le_uniform_of_le_tower {k a : ℕ} (h : a ≤ SupplementaryConsequences.T k g) (e : k ≤ 99 := by omega) : a ≤ U 1 g := h.trans (tower_le_U_succ (c := 0) (le_U 0 g) e)
theorem tower_comp_le (j k n : ℕ) (h : j + k + 1 ≤ n := by omega) : SupplementaryConsequences.T j (SupplementaryConsequences.T k g) ≤ SupplementaryConsequences.T n g := SupplementaryConsequences.le_T_of_le_T (T_comp_le le_rfl) h le_rfl
theorem one_le_of_isPlaneNorm {a : Qbar} (h : IsExceptionalNumber g a) : 1 ≤ g :=
  let ⟨_, o, d, _, e⟩ := AuxiliaryBoundConditions.bounded_number_iff_exists_polynomial.1 h
  (Polynomial.natDegree_pos_of_aeval_root o e fun x z => by simpa using z).trans_le d
theorem one_le_of_polynomial_bound {P : MvPolynomial σ Qbar} (h : productCoeff g P) : 1 ≤ g := one_le_of_isPlaneNorm (h.2 0)

def boundedAlgebraics (g : ℕ) : Finset Qbar := (AuxiliaryBoundConditions.left_independent_input_proof g).choose
theorem mem_bounded_algebraic_numbers {a : Qbar} : a ∈ boundedAlgebraics g ↔ IsExceptionalNumber g a := (Set.ext_iff.1 (AuxiliaryBoundConditions.left_independent_input_proof g).choose_spec.1 a).symm
theorem card_bounded_algebraic_numbers_le : card (boundedAlgebraics g) ≤ SupplementaryConsequences.T 10 g := (Fintype.card_coe _).trans_le (AuxiliaryBoundConditions.left_independent_input_proof g).choose_spec.2
theorem card_sum_le_tower2 [Fintype σ] (c : card σ ≤ g) : card (σ ⊕ boundedAlgebraics g) ≤ SupplementaryConsequences.T 11 g :=
  Fintype.card_sum.trans_le (boostedConfig 1 10 (.add (.pairSub (le_tower3 10 c)) (.pairSub card_bounded_algebraic_numbers_le)))
theorem exists_int_polynomial_encoding [Fintype σ] (c : card σ ≤ g) {Q : MvPolynomial σ Qbar} (h : productCoeff g Q) : ∃ P : MvPolynomial (σ ⊕ boundedAlgebraics g) ℤ,
    Bounded2 (SupplementaryConsequences.T 4 g) P ∧ ∀ (B : Type) [CommRing B] [Algebra Qbar B] (ξ : σ → B),
      hSplit5 (Sum.elim ξ fun n : boundedAlgebraics g => algebraMap Qbar B n) P = aeval ξ Q := by
  have x : ∀ {j}, SupplementaryConsequences.Le j (SupplementaryConsequences.T 0 g) g := .pairSub (self_le_T 0 g)
  refine ⟨∑ m ∈ Q.support, rename Sum.inl (monomial m 1) * X (.inr ⟨_, mem_bounded_algebraic_numbers.2 (h.2 m)⟩),
    bounded_mono183 (DegreeBounds11.bounded_sum29 fun m k => DegreeBounds11.bounded_rename_monomial_mul_X m ((le_totalDegree k).trans h.1) _ _) ((Nat.add_le_add_left (DegreeBounds11.card_support_le_pow_of_total_degree_le4 h.1) _).trans
      (boostedConfig 4 0 (.add (.add x .discriminant_estimates_le_bound) (.pow (.add x .discriminant_estimates_le_bound) (x.of_le2 c))))), fun B _ _ ξ => ?_⟩
  rw [map_sum]
  conv_rhs => rw [Q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_rename, aeval_monomial, aeval_monomial, aeval_X, map_one, one_mul]
  exact mul_comm _ _
theorem algebraic_bound_int_eval [Fintype ι] {c : ι → Qbar} {H : MvPolynomial ι ℤ} (l : card ι ≤ g) (h : ∀ i, IsExceptionalNumber g (c i)) (b : Bounded2 g H) :
    IsExceptionalNumber (SupplementaryConsequences.T 20 g) (hSplit5 c H) :=
  ValuationModel.exceptional_number_iff_bounded_empty.2 ((BoundConditions.curve_valuation_ratio_cases Qbar Empty ι g Empty.elim c algebraicIndependent_empty_type (Nat.zero_le _) l fun i => ValuationModel.exceptional_number_iff_bounded_empty.1 (h i)).2.1 _
    ⟨H, 1, b, b1, by rw [map_one]; exact one_ne_zero, by rw [map_one]; exact one_mul _⟩)
theorem productCoeff_subst [Fintype κ] {H : MvPolynomial ι ℤ} {f : ι → MvPolynomial κ Qbar} (c : card κ ≤ g) (b : Bounded2 g H)
    (h : ∀ i, productCoeff g (f i)) : productCoeff (SupplementaryConsequences.T 31 g) (hSplit5 f H) := by
  refine ⟨(total_degree_eval_int_poly_le f H fun i => (h i).1).trans (boostedConfig 1 0 (.mul (.pairSub (le_tower3 0 b.1)) (.pairSub (self_le_T 0 g)))), fun m => ?_⟩
  choose F hF e using fun i => exists_int_polynomial_encoding c (h i)
  have r : hSplit5 f H = hSplit5 (Sum.elim X fun n : boundedAlgebraics g => algebraMap Qbar (MvPolynomial κ Qbar) n) (aeval F H) :=
    (congrArg (fun c => hSplit5 c H) (_root_.funext fun i => ((e i _ X).trans (aeval_X_left_apply _)).symm)).trans (eval_int_poly_aeval _ F H).symm
  rw [r, coeff_eval_int_poly_sum (fun n : boundedAlgebraics g => (n : Qbar))]
  exact (algebraic_bound_int_eval card_bounded_algebraic_numbers_le (fun n => (mem_bounded_algebraic_numbers.1 n.2).mono (self_le_T 10 g)) (bounded_coeff_sum_alg_equiv11 (bounded_mono183 (bounded_aeval_int b hF)
    (boostedConfig 2 4 (.add (.pairSub (self_le_T 4 g)) (.mul (.pairSub (self_le_T 4 g)) (.pairSub le_rfl))))) m)).mono (tower_comp_le 20 10 31)
theorem polynomial_bound_bind [Fintype σ] [Fintype κ] {P : MvPolynomial σ Qbar} {f : σ → MvPolynomial κ Qbar} (c : card σ ≤ g) (c' : card κ ≤ g)
    (h : productCoeff g P) (hf : ∀ i, productCoeff g (f i)) : productCoeff (SupplementaryConsequences.T 36 g) (bind₁ f P) := by
  obtain ⟨R, b, e⟩ := exists_int_polynomial_encoding c h
  have : productCoeff (SupplementaryConsequences.T 31 (SupplementaryConsequences.T 4 g)) (aeval f P) := by
    rw [← e _ f]
    refine productCoeff_subst (le_tower3 4 c') b ?_
    rintro (i | n)
    exacts [(hf i).mono (self_le_T 4 g), (boundedPoly_C (one_le_of_polynomial_bound h) (mem_bounded_algebraic_numbers.1 n.2)).mono (self_le_T 4 g)]
  exact this.mono (tower_comp_le 31 4 36)
theorem polynomial_bound_iterate_bind [Fintype σ] {P : MvPolynomial σ Qbar} {f : σ → MvPolynomial σ Qbar} (c : card σ ≤ g) (h : productCoeff g P)
    (hf : ∀ i, productCoeff g (f i)) (b : ℕ) : productCoeff ((BoundConditions.A 0)^[b] g) ((bind₁ f)^[b] P) := by
  induction b with
  | zero => exact h
  | succ b ih =>
    have l := BoundConditions.ground_le_iterated_scale 0 b g
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (polynomial_bound_bind (c.trans l) (c.trans l) ih fun i => (hf i).mono l).mono (BoundConditions.tower_le_A 0 (by omega) le_rfl)
theorem polynomial_bound_pderiv2 {P : MvPolynomial σ Qbar} (h : productCoeff g P) (i : σ) : productCoeff (SupplementaryConsequences.T 21 g) (pderiv i P) := by
  refine ⟨(pderiv_totalDegree_le_and_coeff P i).1.trans (le_tower3 21 h.1), fun m => ?_⟩
  have := add_le_tower_zero g
  obtain e | ⟨m', n, l, e⟩ := (pderiv_totalDegree_le_and_coeff P i).2 m
  · rw [e]; exact boundedNum_zero (one_le_tower _ _)
  · rw [e]
    exact (algebraic_bound_int_eval (g := SupplementaryConsequences.T 0 g) (Fintype.card_unit.trans_le (one_le_tower _ _)) (fun _ => (h.2 m').mono (self_le_T 0 g)) (bounded_mono183 (bounded_mul49 (bounded_X7 ())
      (bounded_C3 (g := g) ((Int.natAbs_natCast n).trans_le ((l.trans h.1).trans Nat.lt_two_pow_self.le)))) (by omega))).mono (tower_comp_le 20 0 21)
theorem polynomial_bound_map_int2 {H : MvPolynomial σ ℤ} (b : Bounded2 g H) : productCoeff (g + 2) (map (algebraMap ℤ Qbar) H) :=
  ⟨(total_degree_map_le20 _ H).trans (b.1.trans le_self_add), fun m => ⟨X () - C (H.coeff m), X_sub_C_ne_zero4 _, bounded_sub6 (g := g + 1) (bounded_mono183 (bounded_X7 ()) (by omega))
    (bounded_mono183 (bounded_C3 ((natAbs_coeff_le_sum H m).trans b.2)) (by omega)), by simp [coeff_map]⟩⟩
theorem encard_bounded_polynomials_le [Fintype σ] (c : card σ ≤ g) : {P : MvPolynomial σ Qbar | productCoeff g P}.encard ≤ (SupplementaryConsequences.T 21 g : ℕ) := by
  have : {P : MvPolynomial σ Qbar | productCoeff g P} ⊆ (fun H => hSplit5 (Sum.elim X fun n : boundedAlgebraics g => algebraMap Qbar (MvPolynomial σ Qbar) n) H) ''
      {H | Bounded2 (SupplementaryConsequences.T 4 g) H} := fun P h =>
    let ⟨R, b, e⟩ := exists_int_polynomial_encoding c h; ⟨R, b, (e _ X).trans (aeval_X_left_apply _)⟩
  exact (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ((SupplementaryConsequences.B.BoundedPolynomials2.boundedPolyCount_bound2 _ _).trans (Nat.cast_le.2
    (T_comp_le (k := 12) (boostedConfig 1 11 (.add (.pairSub (T_mono (by omega) le_rfl)) (.pairSub (card_sum_le_tower2 c))))))))
theorem pull {A L K : Type} [CommRing A] [IsDomain A] [CommRing L] [CommRing K] (φ : A →+* L) (hφ : Function.Injective φ)
    (ψ : A →+* K) {β : A} {t : σ → A} (n : β ≠ 0) (z : ψ β = 0) (h : AlgOfSize2 g (φ ∘ t) (φ β)) : Exceptional2 g (ψ ∘ t) := by
  obtain ⟨H, o, b, e⟩ := h
  have e' : aeval (fun o : Option σ => o.elim β t) H = 0 := hφ (by
    rw [aeval_mem_of_total_degree_le, map_zero]
    exact (congrArg (fun c => aeval c H) (_root_.funext fun o => by cases o <;> rfl)).trans e)
  obtain ⟨j, a, d, hd⟩ := exists_nonzero_coeff_dvd_by_root _ β n _ ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 o) ((eval_optionEquivLeft_eq_aeval2 β t H).trans e')
  exact ⟨_, a, bounded_coeff_optionEquiv b j, (aeval_mem_of_total_degree_le ψ t _).symm.trans ((congrArg ψ hd).trans (by rw [map_mul, z, zero_mul]))⟩

variable {K : Type} [Field K] [Algebra Qbar K] [Fintype κ] {y : κ → K} (i : AlgebraicIndependent Qbar y) (c : card κ ≤ g)
section
include i
omit [Fintype κ] in
theorem not_exceptional_of_alg_independent : ¬ Exceptional2 g y := fun ⟨P, o, _, e⟩ =>
  o (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ Qbar).injective_int) P e)
include c
theorem size_bound_coords_and_constants : (1 ≤ g → ∀ t, BoundedAlgebraicPresentation y g (y t)) ∧ ∀ a, IsExceptionalNumber g a → BoundedAlgebraicPresentation y g (algebraMap Qbar K a) :=
  (BoundConditions.curve_valuation_ratio_cases K κ Empty g y Empty.elim i c (Nat.zero_le _) (·.elim)).2.2.2.2
theorem subfield_param_main [Fintype σ] (c' : card σ ≤ g) {w : σ → K} (hw : ∀ l, BoundedAlgebraicPresentation y g (w l)) {a : K} (h : boundedRationalExpr g w a) : BoundedAlgebraicPresentation y (SupplementaryConsequences.T 32 g) a := by
  obtain ⟨p, q, hp, hq, n, e⟩ := h
  obtain ⟨P, hPBound, hPEval⟩ := exists_int_polynomial_encoding c' hp
  obtain ⟨Q, bQ, hQEval⟩ := exists_int_polynomial_encoding c' hq
  rw [← hQEval K w] at n e
  rw [← hPEval K w] at e
  refine ((BoundConditions.curve_valuation_ratio_cases K κ (σ ⊕ boundedAlgebraics g) (SupplementaryConsequences.T 11 g) y (Sum.elim w fun n : boundedAlgebraics g => algebraMap Qbar K n) i (le_tower3 11 c) (card_sum_le_tower2 c') ?_).2.1 a
    ⟨P, Q, bounded_mono183 hPBound (T_mono (by omega) le_rfl), bounded_mono183 bQ (T_mono (by omega) le_rfl), n, e⟩).mono (tower_comp_le 20 11 32)
  rintro (l | n)
  exacts [(hw l).mono (self_le_T 11 g), ((size_bound_coords_and_constants i c).2 _ (mem_bounded_algebraic_numbers.1 n.2)).mono (self_le_T 11 g)]
theorem encard_sizeAtMost_le : {a | BoundedAlgebraicPresentation y g a}.encard ≤ (SupplementaryConsequences.T 12 g : ℕ) := by
  obtain ⟨s, l, h⟩ := FurtherBoundConditions.exists_finset_card_le_mem_of_algOfSize (c := g) (not_exceptional_of_alg_independent i)
  have x : ∀ {j}, SupplementaryConsequences.Le j (SupplementaryConsequences.T 0 g) g := .pairSub (self_le_T 0 g)
  have a : g + card (Option κ) ≤ SupplementaryConsequences.T 2 g := by
    rw [Fintype.card_option]; exact boostedConfig 2 0 (.add x (.add (x.of_le2 c) .discriminant_estimates_le_bound))
  refine (Set.encard_le_encard (t := s) fun a k => h a k.2).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact l.trans (boostedConfig 1 11 (.mul (.pairSub (T_comp_le (j := 8) (k := 2) a)) (.pairSub (self_le_T 11 g))))
theorem size_bound_derivation {a : K} (h : BoundedAlgebraicPresentation y g a) (δ : Derivation Qbar K K) (hδ : ∀ t, BoundedAlgebraicPresentation y g (δ (y t))) : BoundedAlgebraicPresentation y (SupplementaryConsequences.T 27 g) (δ a) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Qbar K).injective
  obtain ⟨ρ, b, e, n⟩ := SupplementaryConsequences.B.BoundedPolynomials2.of_packed_stages K κ y a g (not_exceptional_of_alg_independent i) h.2
  have x : ∀ {j}, SupplementaryConsequences.Le j (SupplementaryConsequences.T 0 g) g := .pairSub (self_le_T 0 g)
  have hTBound : SupplementaryConsequences.Le 4 (SupplementaryConsequences.T 0 g) (2 * (2 ^ g * g)) := .mul .discriminant_estimates_le_bound (.mul (.pow .discriminant_estimates_le_bound x) x)
  have k := SupplementaryConditions.DerivationChainRule2.derivation_aeval_chain_rule10 δ (fun o : Option κ => o.elim a y) ρ
  rw [e, map_zero, Fintype.sum_option] at k
  refine ((BoundConditions.curve_valuation_ratio_cases K κ (Option κ ⊕ κ) (SupplementaryConsequences.T 6 g) y (Sum.elim (fun o => o.elim a y) fun t => δ (y t)) i (le_tower3 6 c) ?_ ?_).2.1 (δ a)
    ⟨-∑ t, X (.inr t) * rename .inl (pderiv (some t) ρ), rename .inl (pderiv none ρ),
      bounded_mono183 (bounded_neg_and_pderiv (bounded_sum_and_prod5 fun t => bounded_mul49 (bounded_X7 _) (bounded_rename23 ((bounded_neg_and_pderiv b).2 _) _)).1).1 (boostedConfig 6 0 (.add (.add .discriminant_estimates_le_bound hTBound) (x.of_le2 c))),
      bounded_mono183 (bounded_rename23 ((bounded_neg_and_pderiv b).2 _) _) (boostedConfig 4 0 hTBound), by rw [aeval_rename]; exact n, ?_⟩).mono (tower_comp_le 20 6 27)
  · rw [Fintype.card_sum, Fintype.card_option]
    exact boostedConfig 2 0 (.add (.add (x.of_le2 c) .discriminant_estimates_le_bound) (x.of_le2 c))
  · rintro ((_ | t) | t)
    exacts [h.mono (self_le_T 6 g), (size_bound_coords_and_constants i (le_tower3 6 c)).1 (one_le_tower _ _) t, (hδ t).mono (self_le_T 6 g)]
  · simp only [map_neg, map_sum, map_mul, aeval_rename, aeval_X]
    exact (mul_comm _ _).trans (eq_neg_of_add_eq_zero_left k.symm)
end
omit [Fintype κ] in
theorem exceptional_of_bounded_poly_zero [Fintype σ] (c : card σ ≤ g) {z : σ → K} {P : MvPolynomial σ Qbar} (o : P ≠ 0) (h : productCoeff g P) (e : aeval z P = 0) :
    Exceptional2 (SupplementaryConsequences.T 33 g) z := by
  obtain ⟨L, _, _, φ, hφ, i, v⟩ := rescaleUnit Qbar σ
  have := add_le_tower_zero g
  have s := (subfield_param_main i (le_tower3 0 c) (le_tower3 0 c) ((size_bound_coords_and_constants i (le_tower3 0 c)).1 (one_le_tower _ _)) (boundedRational_aeval (h.mono (self_le_T 0 g)) (by omega))).2
  rw [v] at s
  have r := pull φ.toRingHom hφ (aeval z : MvPolynomial σ Qbar →ₐ[Qbar] K).toRingHom (t := X) o e s
  rw [show ⇑(aeval z : MvPolynomial σ Qbar →ₐ[Qbar] K).toRingHom ∘ X = z from _root_.funext (aeval_X z)] at r
  exact exceptional_mono7 (tower_comp_le 32 0 33) r
end ArithmeticCompatibleForms
open ArithmeticCompatibleForms
theorem polynomial_closure_properties2 : polynomialClosureProperties := fun K σ κ _ _ _ _ g c => by
  have hCardSigma : card σ ≤ g := by omega
  have hCardKappa : card κ ≤ g := by omega
  have := add_le_tower_zero g
  refine ⟨fun P h => ⟨fun e => ⟨(totalDegree_homogeneousComponent_le P e).trans h.1, fun m => ?_⟩, fun i => (polynomial_bound_pderiv2 h i).mono (le_uniform_of_le_tower le_rfl),
    fun f hf => (polynomial_bound_bind hCardSigma hCardKappa h hf).mono (le_uniform_of_le_tower le_rfl), fun f hf b l => (polynomial_bound_iterate_bind hCardSigma h hf b).mono
      ((BoundConditions.ground_iterate_mono_count 0 (by omega) le_rfl).trans (base_A_le_U_succ (c := 0) (le_U 0 g))), fun f => ?_, fun a ha => ?_⟩, fun f hf => ⟨?_, ?_⟩,
    fun H b => polynomial_bound_map_int2 b, (encard_bounded_polynomials_le hCardSigma).trans (Nat.cast_le.2 (le_uniform_of_le_tower le_rfl)),
    (scale2 (encard_bounded_polynomials_le hCardSigma) Ideal.span fun I h => ⟨_, fun P p => p.2, h⟩).trans
      (Nat.cast_le.2 (le_uniform_of_le_tower (k := 23) (boostedConfig 2 21 (.pow .discriminant_estimates_le_bound (.pairSub le_rfl))))),
    fun z ⟨P, o, h, e⟩ => exceptional_mono7 (le_uniform_of_le_tower le_rfl) (exceptional_of_bounded_poly_zero hCardSigma o h e), fun y i => ⟨(encard_sizeAtMost_le i hCardKappa).trans (Nat.cast_le.2 (le_uniform_of_le_tower le_rfl)),
      fun w hw => ⟨fun a h => (subfield_param_main i hCardKappa hCardSigma hw h).mono (le_uniform_of_le_tower le_rfl), fun δ hδ l => (size_bound_derivation i hCardKappa (hw l) δ hδ).mono (le_uniform_of_le_tower le_rfl)⟩⟩⟩
  · rw [coeff_homogeneousComponent]
    split_ifs
    exacts [h.2 m, boundedNum_zero (one_le_of_polynomial_bound h)]
  · rw [rename_eq_bind_X]
    exact (polynomial_bound_bind (le_tower3 0 hCardSigma) (le_tower3 0 hCardKappa) (h.mono (self_le_T 0 g)) fun i => poly_bound_X (by omega) _).mono (le_uniform_of_le_tower (tower_comp_le 36 0 37))
  · rw [← coeff_zero_bind_C (κ := σ)]
    exact ((polynomial_bound_bind hCardSigma hCardSigma h fun i => boundedPoly_C (one_le_of_polynomial_bound h) (ha i)).2 0).mono (le_uniform_of_le_tower le_rfl)
  · rw [← (eval_int_poly_sum_prod_X f).1]
    exact (productCoeff_subst (le_tower3 0 hCardSigma) (bounded_mono183 (bounded_sum_and_prod5 bounded_X7).1 (by omega)) fun l => (hf l).mono (self_le_T 0 g)).mono (le_uniform_of_le_tower (tower_comp_le 31 0 32))
  · rw [← (eval_int_poly_sum_prod_X f).2]
    exact (productCoeff_subst hCardSigma (bounded_mono183 (bounded_sum_and_prod5 bounded_X7).2 (by omega)) hf).mono (le_uniform_of_le_tower le_rfl)
end ImportedFramework.K
