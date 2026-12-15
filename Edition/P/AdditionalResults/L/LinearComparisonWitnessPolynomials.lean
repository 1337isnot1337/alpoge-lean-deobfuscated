/- Reading edition
Builds bounded-complexity witness polynomials whose vanishing detects zeros of rational
specializations, then transfers rational parameters to number fields to assemble a
homogeneous height comparison.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
import P.AdditionalResults.I.IntegerPolynomialSpecializationAndHeights
import P.AdditionalResults.B.BoundedPolynomialRelationsAndQuotients
import P.AdditionalResults.C.CountingBoundedIntegerPolynomialsPart2
import P.AdditionalResults.B.BoundedIntegerPolynomialArithmetic
set_option autoImplicit false

namespace ValuationHeights3.Presentation2
open MvPolynomial SupplementaryConsequences SupplementaryConsequences.B SupplementaryConsequences.B.Z ArithmeticCore.V.Vojta ArithmeticCore.HeightGrowth NumberField
open Fintype (card)
open Module (finrank)
attribute [local irreducible] SupplementaryConsequences.slotDegree
variable {L τ κ Λ E : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype Λ] {g : ℕ}
theorem ratIndicator {w : κ → L} {S : τ → κ} (F : StructuralData g (w ∘ S) w) (c : card Λ ≤ g) {P} (b : Bounded2 g P) :
    ∃ W : MvPolynomial (Option (τ ⊕ Λ)) ℤ, Bounded2 (T 16 g) W ∧
      (∀ (Ω : Type) [Field Ω] (φ : L →+* Ω) (u : Λ → Ω), aeval (Sum.elim (φ ∘ w) u) (hbStep S P W) = 0) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (a : Ω) (t : τ → Ω) (lam : Λ → ℚ), AlgebraicIndependent ℤ t →
        aeval (fun o : Option _ => o.elim a (Sum.elim t fun l => (lam l : Ω))) W = 0 → (a = 0 ↔ aeval (Sum.elim w fun l => (lam l : L)) P = 0) := by
  obtain ⟨K, _, _, -, φ, i⟩ := relativeAlgebraicClosure (MvPolynomial Λ L)
  have I := Presentation2.gen (algebraicIndependent_iff2.1 F.1) i
  have n := F.2.1
  have a : ∀ l, AlgOfSize2 g (φ.comp C ∘ w ∘ S) (φ (C (w l))) := fun l => (F.2.2 l).imp fun H h => ⟨h.1, h.2.1, by
    have := aeval_mem_of_total_degree_le (φ.comp C) (fun o : Option τ => o.elim (w l) (w ∘ S)) H
    rw [h.2.2, map_zero, comp_option_elim] at this
    exact this.symm⟩
  obtain ⟨H, o, s, e⟩ := B.curve_valuation_ratio_cases K _ _ (3 * g + 2) _ (Sum.elim (φ ∘ C ∘ w) (φ ∘ X)) _ ⟨algebraicIndependent_iff2.2 I, by simp only [Fintype.card_sum]; omega, by
    rintro (l | l)
    · refine reductionDefect (f := Option.map .inl) (g := g) (Option.map_injective Sum.inl_injective) ?_ (by omega)
      exact (a l).imp fun H h => ⟨h.1, h.2.1, (congrArg (aeval · H) (_root_.funext (by rintro (_ | _) <;> rfl))).trans h.2.2⟩
    · exact ⟨X none - X (some (.inr l)), sub_ne_zero.2 (X_injective.ne (by simp)), bounded_mono183 (bounded_sub6 (bounded_X7 _) (bounded_X7 _)), by simp⟩⟩
    ⟨P, 1, bounded_mono183 b, b1, by simp, by rw [map_one, one_mul]⟩
  obtain ⟨W, p, d, z⟩ := paired_common_condition_proof o e
  have x : ∀ {j}, Le j (T 0 g) g := .pairSub (self_le_T 0 g)
  have l : 3 * g + 2 ≤ T 2 g := boostedConfig 2 0 (.add (.mul .discriminant_estimates_le_bound x) .discriminant_estimates_le_bound)
  replace s : Bounded2 (T 11 g) H := bounded_mono183 s (T_comp_le l)
  refine ⟨W, bounded_mono183 (g := 3 * (T 11 g + 1) ^ Nat.card (Option (τ ⊕ Λ)) + T 11 g) ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans
    (Nat.le_add_left _ _), (kroneckerIdentity o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩ (boostedConfig 5 11 (.add (.mul .discriminant_estimates_le_bound (.pow
      (.add (.pairSub le_rfl) .discriminant_estimates_le_bound) (.pairSub (le_T_of_le_T (le_trans ?_ l))))) (.pairSub le_rfl))), fun Ω _ ψ u => ?_, fun Ω _ _ b t lam j h => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum]; omega
  · have : aeval (Sum.elim (C ∘ w) (X : Λ → MvPolynomial Λ L)) (hbStep S P W) = 0 :=
      i ((hom φ _ (fun _ => rfl) fun _ => rfl).trans (((aeval_composedWitness (φ ∘ C ∘ w) (φ ∘ X) S P W).trans z).trans (map_zero φ).symm))
    exact (hom (eval₂Hom ψ u) _ (by simp) (by simp)).symm.trans ((congrArg _ this).trans (map_zero _))
  refine (exists_root_of_pow_eq (y := φ.comp C ∘ w ∘ S) (w := φ ∘ C ∘ w) (lm := φ ∘ X) (fun l => let ⟨_, o, _, e⟩ := a l; flagWeights_of_aeval_eq_zero e (lead (algebraicIndependent_map_ringHom _ F.1) o))
    P lam j fun Q q => ?_).trans ?_
  · obtain ⟨R, rfl⟩ := coordWeight I p z q
    rw [map_mul, h, zero_mul]
  · rw [← hom (φ.comp C) (c := w) (d := fun l => lam l) (c' := φ ∘ C ∘ w) P (fun _ => rfl) fun _ => map_ratCast _ _, map_eq_zero]
omit [Fintype τ] in
theorem toSubmodule2 {k : ℕ} (h : 4 ≤ k) : certificateBound (g + 1) (T k g) ≤ T (k + 4) g := by
  have x : ∀ {j}, Le j (T 0 g) g := .pairSub (self_le_T 0 g)
  have a : 4 * (g + 3) ^ 3 ≤ T 4 g := boostedConfig 4 0 (.mul .discriminant_estimates_le_bound (.pow (.add x .discriminant_estimates_le_bound) .discriminant_estimates_le_bound))
  have b : g + 1 ≤ T 1 g := boostedConfig 1 0 (.add x .discriminant_estimates_le_bound)
  exact boostedConfig 4 k (.pow (.add (.add (.pairSub le_rfl) (.pairSub (le_T_of_le_T b))) .discriminant_estimates_le_bound) (.pairSub (le_T_of_le_T a)))
theorem exists_numberField_specialization (lam : Λ → ℚ) (c : card Λ ≤ g) : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E), BoundedFieldOfDefinition2 (T 31 g) mu ∧
    ∀ Q, Bounded2 g Q → (aeval lam Q = 0 ↔ aeval mu Q = 0) := by
  classical
  have n := Counting5.boundedPolyCount_bound Λ g
  have f := Set.finite_of_encard_le_coe n
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  have x : ∀ {j k}, Le j (T k g) g := .pairSub (self_le_T _ g)
  replace n := n.trans (T_comp_le (boostedConfig 1 0 (n := 1) (.add x (x.of_le2 c))))
  have m := fun Q => f.mem_toFinset (a := Q)
  generalize f.toFinset = U at n m
  obtain ⟨μ, b, o, c'⟩ : ∃ μ, Bounded2 (T 11 g) μ ∧ aeval lam μ ≠ 0 ∧ ∀ Q ∈ U.filter (aeval lam · ≠ 0), Q ∣ μ :=
    ⟨_, bounded_mono183 ((shiftedVertexProduct Λ _ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (U.filter (aeval lam · ≠ 0)) id fun Q h => (m Q).1 (Finset.mem_filter.1 h).1).2
      (boostedConfig 1 10 (.mul (.pairSub ((U.card_filter_le _).trans n)) x)),
      by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun Q h => (Finset.mem_filter.1 h).2, fun Q => Finset.dvd_prod_of_mem id⟩
  obtain ⟨E, _, _, A, y, d, h, v⟩ := small Empty (Option Λ) (Option (U.filter (aeval lam · = 0))) ℚ (g + 1) (T 13 g) (fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) μ - 1) fun Q => rename (.inr ∘ some) Q.1) Empty.elim
    (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
      rintro (_ | Q)
      · exact bounded_mono183 (bounded_sub6 (bounded_mul49 (bounded_X7 _) (bounded_rename23 b _)) b1) (boostedConfig 2 11 (.add (.add .discriminant_estimates_le_bound (.pairSub le_rfl)) .discriminant_estimates_le_bound))
      · exact bounded_mono183 (bounded_rename23 ((m _).1 (Finset.mem_filter.1 Q.2).1) _) (self_le_T _ _))
    ⟨algebraMap ℚ _ ∘ fun o => o.elim (aeval lam μ)⁻¹ lam, fun i => by
      rw [← Sum.comp_elim, ← aeval_mem_of_total_degree_le, map_eq_zero]
      obtain _ | Q := i
      · simp only [Option.elim_none, map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
        exact (inv_mul_cancel₀ o :)
      · exact (aeval_rename _ _ _).trans (Finset.mem_filter.1 Q.2).2⟩
  obtain rfl : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have e : _ ≤ T 17 g := toSubmodule2 (k := 13) (by omega)
  generalize certificateBound (g + 1) (T 13 g) = r at d h e
  replace d : finrank ℚ E ≤ T 19 g := d.trans (boostedConfig 2 17 (.pow (.pairSub e) (.pairSub (boostedConfig 1 0 (.add x .discriminant_estimates_le_bound)))))
  obtain ⟨K, _, _, mu, j, hj, k, D, s⟩ := exists_integral_model_bounded_discr (y ∘ some) (B := T 22 g) fun l => (mulHeight_le_exp (r := (r ^ 3 : ℕ)) ((h (some l)).trans_eq (by simp))).trans
    (le_tower_of_absBound 3 19 (.exp (.mul (.splitting_map (.pairSub (boostedConfig 2 17 (.pow (.pairSub e) .discriminant_estimates_le_bound)))) (.splitting_map (.pairSub d)))))
  have N : (T 22 g).factorial ≤ T 24 g := boostedConfig 2 22 (.factorial3 (.pairSub le_rfl))
  replace k : ∀ j, Le j (T 24 g) (finrank ℚ K) := fun _ => .pairSub (le_T_of_le_T (k.trans d))
  have t : ∀ Q : MvPolynomial Λ ℤ, aeval (y ∘ some) Q = 0 ↔ aeval mu Q = 0 := fun Q => by rw [← hj, ← aeval_mem_of_total_degree_le j mu, map_eq_zero]
  refine ⟨K, inferInstance, inferInstance, mu, ⟨boostedConfig 0 24 (k 0), (Real.log_le_self (abs_nonneg _)).trans (D.trans (Nat.cast_le.2 ?_)), _,
    Nat.factorial_pos _, le_T_of_le_T N, fun l => ⟨(s l).1, fun v => (v.norm_embedding_eq _).ge.trans ((s l).2 _)⟩⟩, fun Q q => Iff.trans
      ⟨fun z => ?_, fun z => by_contra fun o => ?_⟩ (t Q)⟩
  · have := (k 3).factorial3.mul (((Le.mul (j := 0) (.pairSub N) (.pairSub N)).pow (k 1)).pow (k 3))
    rw [sq]
    exact boostedConfig 7 24 (this.mul this)
  · exact ((aeval_rename _ _ _).symm.trans (v (some ⟨Q, Finset.mem_filter.2 ⟨(m Q).2 q, z⟩⟩)) :)
  · obtain ⟨R, rfl⟩ := c' Q (Finset.mem_filter.2 ⟨(m Q).2 q, o⟩)
    have := v none
    simp only [Option.elim_none, map_sub, map_mul, aeval_rename, map_one, sub_eq_zero] at this
    exact left_ne_zero_of_mul (right_ne_zero_of_mul_eq_one this) z
theorem fin [Field E] [NumberField E] {mu : Λ → E} (s : BoundedFieldOfDefinition2 g mu) (c : card Λ ≤ g) {ρ} (b : Bounded2 g ρ) {a}
    (o : aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a) ≠ 0) (j : E →+* L) {t : τ → L} (z : aeval (Sum.elim t (j ∘ mu)) ρ = 0) : Exceptional2 (T 9 g) t := by
  obtain ⟨d, -, N, hPos13, n, s⟩ := s
  choose m m0 hMeetEq hFinMod hEntryBound24 using fun l => right_base_of_compatible_forms (B := N * N) (s l).1 fun φ => by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((s l).2 (.mk φ)) N.cast_nonneg
  have x : ∀ {a j}, a ≤ g → Le j (T 0 g) a := fun h => .pairSub (h.trans (self_le_T 0 g))
  let Y : Option (Option Λ) → MvPolynomial (τ ⊕ Option Λ) ℤ := fun o => o.elim (rename (Sum.map id some) ρ) fun o => o.elim
    (X (.inr none) * rename (.inr ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) - 1) fun l => Polynomial.aeval (C (N : ℤ) * X (.inr (some l))) (m l)
  have k : ∀ (Ω : Type) [Field Ω] (t : τ → Ω) (u : Option Λ → Ω), (∀ i, aeval (Sum.elim t u) (Y i) = 0) ↔ aeval (Sum.elim t (u ∘ some)) ρ = 0 ∧
      u none * aeval (u ∘ some) ((sumAlgEquiv ℤ τ Λ ρ).coeff a) = 1 ∧ ∀ l, Polynomial.aeval (N * u (some l)) (m l) = 0 := fun Ω _ t u => by
    simp only [Option.forall, Y, Option.elim, aeval_rename, Sum.elim_comp_map, map_sub, map_mul, aeval_X, map_one, sub_eq_zero,
      ← Polynomial.aeval_algHom_apply, map_natCast]
    rfl
  obtain ⟨μ, p, q, r⟩ := B.rel τ _ _ (g + 1) (T 5 g) Y (by rwa [Fintype.card_option, Nat.add_le_add_iff_right]) (by
    rintro (_ | _ | l)
    · exact bounded_mono183 (bounded_rename23 b _) (self_le_T _ _)
    · exact bounded_mono183 (bounded_sub6 (bounded_mul49 (bounded_X7 _) (bounded_rename23 (C.Construction16.bounded_coeff_sumAlgEquiv2 b a) _)) b1) (boostedConfig 2 0 (.add (.add .discriminant_estimates_le_bound (x le_rfl)) .discriminant_estimates_le_bound))
    show Bounded2 _ (Polynomial.aeval _ _)
    rw [Polynomial.aeval_eq_sum_range]
    refine bounded_mono183 ((shiftedVertexProduct _ _ ((N * N + 1) * finrank ℚ E + g * (N + 1)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i h => ?_).1 (boostedConfig 5 0 (.add (.add (.mul (.add
      (.mul (x n) (x n)) .discriminant_estimates_le_bound) (x d)) (.mul (x le_rfl) (.add (x n) .discriminant_estimates_le_bound))) (Finset.card_range _ ▸ .add (x ((hFinMod l).trans d)) .discriminant_estimates_le_bound)))
    rw [smul_eq_C_mul]
    exact bounded_mul49 (bounded_C_of_natAbs_le2 (hEntryBound24 l i)) (bounded_mono183 (C.Construction16.bounded_pow3 (bounded_mul49 (bounded_C_of_natAbs_le2 (g := N) Nat.lt_two_pow_self.le) (bounded_X7 _)) i)
      (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 h).trans ((hFinMod l).trans d))))) fun Ω _ _ t ⟨u, h⟩ i => by
    obtain ⟨h, h', e⟩ := (k Ω t u).1 h
    exact right_ne_zero_of_mul_eq_one h' (scalar_descends (indicator2 (algebraicIndependent_iff2.1 i) fun l => Presentation2.curve_valuation_ratio_cases hPos13 ⟨_, m0 l, e l⟩) h a)
  refine ⟨μ, p, bounded_mono183 q (toSubmodule2 (by omega)), r L t
    ⟨fun o => o.elim (j (aeval mu ((sumAlgEquiv ℤ τ Λ ρ).coeff a)))⁻¹ (j ∘ mu), (k L _ _).2 ⟨z, ?_, fun l => ?_⟩⟩⟩
  · exact (congrArg _ (aeval_mem_of_total_degree_le j mu _).symm).trans (inv_mul_cancel₀ ((map_ne_zero j).2 o))
  · have := Polynomial.aeval_algHom_apply j.toIntAlgHom (N * mu l) (m l)
    rwa [hMeetEq, map_zero, map_mul, map_natCast] at this

theorem specialisation_preserves_relations : SpecialisationPreservesRelations := by
  intro L τ κ Λ ι _ _ _ _ _ _ g w S lam F f c b h
  choose W exponentialParameterOffset z r using fun a => ratIndicator f c (b a)
  obtain ⟨E, _, _, mu, s, p⟩ := exists_numberField_specialization lam (c.trans (self_le_T 16 g))
  obtain ⟨K, _, _, _, ψ, -⟩ := relativeAlgebraicClosure L
  have I := algebraicIndependent_iff2.1 (algebraicIndependent_map_ringHom ψ f.1)
  have l : T 31 (T 16 g) ≤ T 48 g := T_comp_le le_rfl
  replace p : ∀ a i m, aeval (fun l => (lam l : K)) ((sumAlgEquiv ℤ τ Λ ((optionEquivLeft ℤ _ (W a)).coeff i)).coeff m) = 0 ↔ aeval mu _ = 0 :=
    fun a i m => (aeval_mem_of_total_degree_le (Rat.castHom K) lam _ ▸ map_eq_zero _ :).trans (p _ (C.Construction16.bounded_coeff_sumAlgEquiv2 (bounded_coeff_optionEquiv (exponentialParameterOffset a) i) m))
  refine ⟨E, inferInstance, inferInstance, mu, ⟨le_T_of_le_T (s.1.trans l), s.2.1.trans (Nat.cast_le.2 (le_T_of_le_T l)), s.2.2.imp fun N n =>
    ⟨n.1, le_T_of_le_T (n.2.1.trans l), n.2.2⟩⟩, fun Ω _ j x e => ⟨fun a => empty2 (fun Ω _ φ j => ?_) j e, fun o => ?_⟩⟩
  all_goals have := charZero_of_injective_ringHom j.injective
  · obtain ⟨k, q⟩ := degree_le_of_bounded_shear fun c e => (r (some a) K c _ lam I ((eval_optionEquivLeft_eq_aeval2 _ _ _).symm.trans ((Polynomial.eval_map _ _).symm.trans e))).2
      ((h _).2 (Option.some_ne_none a))
    refine eq_zero_of_monomial_root (fun i => Iff.trans ?_ (q i)) ((Polynomial.eval_map _ _).trans ((eval_optionEquivLeft_eq_aeval2 _ _ _).trans ((aeval_composedWitness _ _ _ _ _).symm.trans (z _ Ω φ _))))
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨N, hPos13, -, n⟩ := s.2.2
    exact ⟨fun u => co fun m => (p _ i m).2 ((map_eq_zero j).1 ((aeval_mem_of_total_degree_le j _ _).trans (scalar_descends (indicator2 (algebraicIndependent_iff2.1 (algebraicIndependent_map_ringHom φ f.1)) fun l =>
      (Presentation2.curve_valuation_ratio_cases hPos13 (n l).1.isAlgebraic).algHom j.toIntAlgHom) u m))), fun u => co fun m => (aeval_mem_of_total_degree_le j _ _).symm.trans ((map_eq_zero j).2 ((p _ i m).1
        (scalar_descends (indicator2 I fun l => isAlgebraic_int_ratCast _) u m)))⟩
  · obtain ⟨m, q⟩ := not_forall.1 fun u => (h none).1 ((r none K 0 _ lam I ((eval_optionEquivLeft_eq_aeval2 _ _ _).symm.trans ((Polynomial.eval₂_at_zero _).trans
      (co fun m => (p none 0 m).2 (u m))))).1 rfl) rfl
    have v := empty2 (fun Ω _ φ j => z none Ω φ (j ∘ mu)) j e
    rw [aeval_composedWitness, o, ← eval_optionEquivLeft_eq_aeval2, Polynomial.eval₂_at_zero] at v
    exact exceptional_mono3 (fin s (c.trans ((self_le_T 16 g).trans (self_le_T _ _))) (bounded_mono183 (bounded_coeff_optionEquiv (exponentialParameterOffset none) 0) (self_le_T _ _)) q j v) (le_T_of_le_T (T_comp_le l))
end ValuationHeights3.Presentation2
