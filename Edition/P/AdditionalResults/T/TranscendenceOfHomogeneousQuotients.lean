/- Reading edition
Clears denominators of rational expressions in quotients of forms, constrains exponents in
constant products, and shows quotients of equal-degree forms generate a field of
transcendence degree at most two.
-/

import P.AdditionalResults.D.DynamicalPrimeReductionStatements
import P.AdditionalResults.W.WedgeMatricesAndJacobianTransport
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace SupplementaryConditions.TraceForms
open MvPolynomial hiding funext
open IntermediateField ArithmeticBackground
open BoundContext (embed2 translateWitt card_le_trdeg_of_indep_algebraic trdeg_set_le_card)
open SupplementaryConditions.ThetaHeights (Lift SpecializationProperty CancelsOnSteps opt exists_eq_of_isIntegralElem)
noncomputable section
variable {κ Ω τ : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin 3 → Ω}

theorem exists_homogeneous_clearing_denominator (hx : AlgebraicIndependent κ x) (a b : τ → ArithmeticCompatibleForms κ 2) (m : τ → ℕ)
    (h : ∀ i, (a i).IsHomogeneous (m i) ∧ (b i).IsHomogeneous (m i) ∧ b i ≠ 0) (P : MvPolynomial τ κ) :
    ∃ (N D : ArithmeticCompatibleForms κ 2) (n : ℕ), N.IsHomogeneous n ∧ D.IsHomogeneous n ∧ D ≠ 0 ∧
      aeval (fun i => aeval x (a i) / aeval x (b i)) P * aeval x D = aeval x N ∧
      ∀ y, eval y D ≠ 0 → eval (fun i => eval y (a i) / eval y (b i)) P * eval y D = eval y N := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, one_ne_zero, by simp, by simp⟩
  | add P Q p q =>
    obtain ⟨N, D, n, a1, a2, a3, hModLt4, hCompat60⟩ := p
    obtain ⟨N', D', n', hScaledLe, hTagCapacity, hFirstIndexCard, hConstructionCost, hSizeLe⟩ := q
    refine ⟨N * D' + D * N', D * D', n + n', (a1.mul hTagCapacity).add (a2.mul hScaledLe), a2.mul hTagCapacity, mul_ne_zero a3 hFirstIndexCard, ?_, fun y z => ?_⟩
    · simp only [map_add, map_mul, ← hModLt4, ← hConstructionCost]; ring
    · rw [map_mul] at z
      simp only [map_add, map_mul, ← hCompat60 y (left_ne_zero_of_mul z), ← hSizeLe y (right_ne_zero_of_mul z)]; ring
  | mul_X P i p =>
    obtain ⟨N, D, n, a1, a2, a3, hModLt4, hCompat60⟩ := p
    refine ⟨N * a i, D * b i, n + m i, a1.mul (h i).1, a2.mul (h i).2.1, mul_ne_zero a3 (h i).2.2, ?_, fun y z => ?_⟩
    · rw [map_mul, map_mul, map_mul, aeval_X, mul_mul_mul_comm, hModLt4, div_mul_cancel₀ _ ((map_ne_zero_iff _ hx).2 (h i).2.2)]
    · rw [map_mul] at z
      rw [map_mul, map_mul, map_mul, eval_X, mul_mul_mul_comm, hCompat60 y (left_ne_zero_of_mul z),
        div_mul_cancel₀ _ (right_ne_zero_of_mul z)]
theorem exponent_nonpos_of_constant_product (hx : AlgebraicIndependent κ x) (a b E : Fin 3 → ArithmeticCompatibleForms κ 2) (h0 : ∀ i, a i ≠ 0 ∧ Prime (E i) ∧ E i ∣ a i)
    (h : ∀ i j, (E i ∣ a j → i = j) ∧ ¬ E i ∣ b j) (n : Fin 3 → ℤ) (c : κ)
    (e : ∏ i, (aeval x (a i) / aeval x (b i)) ^ n i = algebraMap κ Ω c) (i) : n i ≤ 0 := not_lt.1 fun p => by
  have a0 : ∀ i, aeval x (a i) ≠ 0 := fun i => (map_ne_zero_iff _ hx).2 (h0 i).1
  have hEvalNe : ∀ i, aeval x (b i) ≠ 0 := fun i => (map_ne_zero_iff _ hx).2 fun z => (h i i).2 (z ▸ dvd_zero _)
  have c0 : c ≠ 0 := (map_ne_zero (algebraMap κ Ω)).1
    (e ▸ Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (div_ne_zero (a0 j) (hEvalNe j)))
  have : ∏ j, a j ^ (n j).toNat * b j ^ (-n j).toNat = C c * ∏ j, a j ^ (-n j).toNat * b j ^ (n j).toNat := hx (by
    rw [map_mul, aeval_C, ← e, map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := a0 j
    have := hEvalNe j
    conv_rhs => rw [← Int.toNat_sub_toNat_neg (n j), zpow_sub₀ (div_ne_zero (a0 j) (hEvalNe j)), Int.toNat_sub_toNat_neg]
    simp only [map_mul, map_pow, zpow_natCast, div_pow]
    field_simp)
  have d1 : E i ∣ ∏ j, a j ^ (n j).toNat * b j ^ (-n j).toNat :=
    ((dvd_pow (h0 i).2.2 (by omega : (n i).toNat ≠ 0)).mul_right _).trans
      (Finset.dvd_prod_of_mem (fun j => a j ^ (n j).toNat * b j ^ (-n j).toNat) (Finset.mem_univ i))
  rw [this] at d1
  obtain ⟨j, -, hj⟩ := ((h0 i).2.1.dvd_finsetProd_iff _).1 ((c0.isUnit.map C).dvd_mul_left.1 d1)
  have hj := ((h0 i).2.1.dvd_or_dvd hj).resolve_right fun z => (h i j).2 ((h0 i).2.1.dvd_of_dvd_pow z)
  obtain rfl := (h i j).1 ((h0 i).2.1.dvd_of_dvd_pow hj)
  rw [show (-n i).toNat = 0 by omega, pow_zero] at hj
  exact (h0 i).2.1.not_dvd_one hj
theorem exists_sequence_of_distinct_primes {p : ArithmeticCompatibleForms κ 2 → Prop} (h : ∀ G, G ≠ 0 → ∃ E, Prime E ∧ p E ∧ ¬ E ∣ G) :
    ∃ E : ℕ → ArithmeticCompatibleForms κ 2, (∀ i, Prime (E i) ∧ p (E i)) ∧ ∀ i j, E i ∣ E j → i = j := by
  choose! hxPolar hn using h
  let G : ℕ → ArithmeticCompatibleForms κ 2 := fun n => (fun g => g * hxPolar g)^[n] 1
  have s : ∀ n, G (n + 1) = G n * hxPolar (G n) := fun n => Function.iterate_succ_apply' _ n _
  have hGNe : ∀ n, G n ≠ 0 := fun n => by
    induction n with
    | zero => exact one_ne_zero
    | succ n ih => rw [s]; exact mul_ne_zero ih (hn _ ih).1.ne_zero
  have d : ∀ i j, i < j → ¬ hxPolar (G j) ∣ hxPolar (G i) := fun i j hLt z => (hn _ (hGNe j)).2.2 (z.trans (by
    clear z
    induction j, hLt using Nat.le_induction with
    | base => rw [s]; exact dvd_mul_left _ _
    | succ j _ ih => rw [s]; exact ih.mul_right _))
  exact ⟨fun n => hxPolar (G n), fun i => ⟨(hn _ (hGNe i)).1, (hn _ (hGNe i)).2.1⟩, fun i j z => le_antisymm (not_lt.1 fun c => d _ _ c z)
    (not_lt.1 fun c => d _ _ c ((hn _ (hGNe i)).1.associated_of_dvd (hn _ (hGNe j)).1 z).symm.dvd)⟩
theorem exists_algClosed_with_independent_triple (κ : Type) [Field κ] : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (x : Fin 3 → Ω),
    AlgebraicIndependent κ x ∧ ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := by
  haveI : Algebra.IsAlgebraic (ArithmeticCompatibleForms κ 2) (Frame2 κ) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have := ((IsTranscendenceBasis.mvPolynomial (Fin 3) κ).algebraMap_comp (A := Frame2 κ)).algebraMap_comp
    (A := AlgebraicClosure (Frame2 κ))
  exact ⟨AlgebraicClosure (Frame2 κ), inferInstance, inferInstance, inferInstance, _, this.1, this.isAlgebraic_field.1⟩
theorem hasBasicBound_pull [IsAlgClosed κ] (wittAdditionPullback : PullbackPrimeFacts) {f : HomogeneousSelfMap κ 2} {A : ArithmeticCompatibleForms κ 2} (p : hasBasicBound f A) : hasBasicBound f (f.pull A) :=
  ⟨(f.pull_form_and_total_degree p.1).1, fun E e1 e2 => by
    obtain ⟨E', c1, -, c2⟩ := (wittAdditionPullback.1 κ 2 f).1 E e1
    obtain ⟨q, m, hqSpec, hmSpec⟩ := p.2 E' c1 ((c2 A).1 e2)
    refine ⟨q, 0 + 1 + m, hqSpec, ?_⟩
    rw [HomogeneousSelfMap.pow_add2, HomogeneousSelfMap.comp_pull, HomogeneousSelfMap.pow_succ2, HomogeneousSelfMap.comp_pull, HomogeneousSelfMap.pow_zero2, HomogeneousSelfMap.one_pull]
    exact (c2 _).2 hmSpec⟩
theorem not_algebraicIndependent_of_trdeg_le_two {T : Type} [Fintype T] (W : IntermediateField κ Ω) (h : Algebra.trdeg κ W ≤ 2) (y : T → Ω)
    (a : Fintype.card T = 3) (b : ∀ t, y t ∈ W) : ¬ AlgebraicIndependent κ y := fun z => by
  have := (card_le_trdeg_of_indep_algebraic W y z fun t => isAlgebraic_algebraMap (⟨_, b t⟩ : W)).trans h
  rw [Cardinal.mk_fintype, a] at this
  norm_cast at this
theorem exists_trdeg_two_field_of_quotients (x0 : x 0 ≠ 0) : ∃ W : IntermediateField κ Ω, W ≤ adjoin κ (embed2 x) ∧ Algebra.trdeg κ W ≤ 2 ∧
    ∀ (a b : ArithmeticCompatibleForms κ 2) n, a.IsHomogeneous n → b.IsHomogeneous n → aeval x a / aeval x b ∈ W := by
  obtain ⟨W, hW⟩ : ∃ W, W = adjoin κ (Set.range fun i : Fin 2 => x i.succ / x 0) := ⟨_, rfl⟩
  have hScaledMem : ∀ i, ((x 0)⁻¹ • x) i ∈ W := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · show (x 0)⁻¹ * x 0 ∈ W
      rw [inv_mul_cancel₀ x0]
      exact W.one_mem
    · rw [hW]
      exact subset_adjoin _ _ ⟨i, div_eq_inv_mul _ _⟩
  have hAevalMem : ∀ a : ArithmeticCompatibleForms κ 2, aeval ((x 0)⁻¹ • x) a ∈ W := fun a =>
    BoundContext.aeval_mem_subring7 W.toSubfield.toSubring hScaledMem fun _ => W.algebraMap_mem _
  refine ⟨W, ?_, ?_, fun a b n p q => ?_⟩
  · rw [hW]
    exact adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, _, rfl⟩)
  · rw [hW]
    exact (trdeg_set_le_card _).trans (Cardinal.mk_range_le.trans_eq (by simp))
  · rw [← mul_div_mul_left _ _ (pow_ne_zero n (inv_ne_zero x0)), ← ArithmeticBackground.aeval_smul_of_is_homogeneous p, ← ArithmeticBackground.aeval_smul_of_is_homogeneous q]
    exact div_mem (hAevalMem a) (hAevalMem b)

end
end SupplementaryConditions.TraceForms
