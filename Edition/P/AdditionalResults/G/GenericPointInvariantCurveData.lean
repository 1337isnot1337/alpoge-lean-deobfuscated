/- Reading edition
Packages data for an endomorphism lifted to a field automorphism, with a prime form
vanishing at an algebraically independent point, and proves descent of divisibility,
lifting of zeros and density consequences.
-/

import P.AdditionalResults.I.InvariantPrimeFormsAndCoefficientFields
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.W
open MvPolynomial IntermediateField ArithmeticBackground SupplementaryConditions.TraceForms
open BoundContext (embed2 translateWitt defectIdeal)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f g : HomogeneousSelfMap κ 2} {q : ArithmeticCompatibleForms Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

structure InvariantCurveSetup (g : HomogeneousSelfMap κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (q : ArithmeticCompatibleForms Ω 2) (u : Ω) : Prop where
  ind : AlgebraicIndependent κ x
  app : φ ∘ x = g.map_mem2 x
  bi : Function.Bijective φ
  prime : Prime q
  form : CoordDual q
  on : eval x q = 0
  one : conjugationEndomorphism q ⊆ algClosureSet κ {u}
  alg : conjugationEndomorphism q ⊆ algClosureSet κ (Set.range x)
  dvd : q ∣ up Ω g (coeffMap5 φ q)
theorem eval_map_automorphism (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → κ) (q : ArithmeticCompatibleForms Ω 2) :
    eval (algebraMap κ Ω ∘ y) (coeffMap5 σ q) = σ (eval (algebraMap κ Ω ∘ y) q) := by
  rw [← eval_comp_mapAut, show σ ∘ algebraMap κ Ω ∘ y = algebraMap κ Ω ∘ y from funext fun i => σ.commutes _]
theorem map_algebraMap_comp (g : HomogeneousSelfMap κ 2) (y : Fin 3 → κ) : g.map_mem2 (algebraMap κ Ω ∘ y) = algebraMap κ Ω ∘ g.map_mem2 y :=
  funext fun i => aeval_algebraMap_apply Ω y (g.F i)
theorem dvd_of_map_dvd3 {A B : ArithmeticCompatibleForms κ 2} (h : MvPolynomial.map (algebraMap κ Ω) A ∣ MvPolynomial.map (algebraMap κ Ω) B) : A ∣ B := by
  classical
  obtain ⟨r, hr⟩ := h
  obtain ⟨π, hπ⟩ := (Algebra.linearMap κ Ω).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap κ Ω).injective)
  refine ⟨∑ β ∈ r.support, monomial β (π (r.coeff β)), MvPolynomial.ext _ _ fun α => ?_⟩
  have e := congrArg (fun p => π (p.coeff α)) hr
  simp only [coeff_mul, coeff_map, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul] at e
  rw [coeff_mul]
  refine (LinearMap.congr_fun hπ _).symm.trans (e.trans (Finset.sum_congr rfl fun p _ => congrArg _ ?_))
  by_cases h : r.coeff p.2 = 0 <;> simp [coeff_sum, coeff_monomial, h]
variable [IsAlgClosed κ]
theorem lo (g : HomogeneousSelfMap κ 2) {p p' : ArithmeticCompatibleForms κ 2} (h : ∀ a, p ∣ g.pull a → p' ∣ a) {y : Fin 3 → κ} (e : eval y p' = 0) :
    ∃ z, eval z p = 0 ∧ g.map_mem2 z = y := by
  have key : ∀ (A B : Type) [CommRing A] [CommRing B] (j : A →+* B), j.IsIntegral → ∀ (P : Ideal A) [P.IsMaximal] (I : Ideal B),
      I.comap j ≤ P → ∃ Q ≥ I, Q.IsMaximal ∧ Q.comap j = P := fun A B _ _ j hj P _ I h => by
    letI := j.toAlgebra
    haveI : Algebra.IsIntegral A B := ⟨hj⟩
    obtain ⟨Q, a, b, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P I h
    exact ⟨Q, a, Ideal.isMaximal_of_isIntegral_of_isMaximal_comap j hj Q (by rw [show Q.comap j = P from c]; infer_instance), c⟩
  obtain ⟨Q, a, b, c⟩ := key _ _ _ g.pull_is_integral (vanishingIdeal κ {y}) (Ideal.span {p}) fun A hA =>
    (mem_vanishingIdeal_singleton_iff _ _).2 (eval_eq_zero_of_dvd2 (h A (Ideal.mem_span_singleton.1 hA)) e)
  obtain ⟨z, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 b
  refine ⟨z, (mem_vanishingIdeal_singleton_iff _ _).1 (a (Ideal.mem_span_singleton_self p)), funext fun i => ?_⟩
  have := (mem_vanishingIdeal_singleton_iff _ _).1 (c.ge ((mem_vanishingIdeal_singleton_iff y (X i - C (y i))).2 (by simp)))
  simpa [sub_eq_zero] using (g.aeval_pull z _).symm.trans this
theorem hasBasicBound_of_infinite_dvd_pull (computability2 : PullbackPrimeFacts) {E H : ArithmeticCompatibleForms κ 2} (hE : Prime E) (hEGood : CoordDual E) (H0 : H ≠ 0) {S : Set ℕ} (hS : S.Infinite)
    (h : ∀ n ∈ S, E ∣ (f.pow n).pull H) : hasBasicBound f E := by
  choose P p1 p2 dyadic_theta_dependence_of_components using fun n => (computability2.1 κ 2 (f.pow n)).1 E hE
  obtain ⟨a, -, b, -, lt, e⟩ := hS.exists_lt_map_eq_of_mapsTo (f := fun n => Associates.mk (P n))
    (fun n hn => Associates.mk_dvd_mk.2 ((dyadic_theta_dependence_of_components n H).1 (h n hn))) (finite_divisors_associates H0)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine ⟨hEGood, fun E' h1 h2 => ⟨P a, a, ⟨p1 a, p2 a hEGood, c + 1, c.succ_pos, (dyadic_theta_dependence_of_components a _).1 ?_⟩, h2.trans ((dyadic_theta_dependence_of_components a _).2 dvd_rfl)⟩⟩
  rw [← HomogeneousSelfMap.comp_pull, ← HomogeneousSelfMap.pow_add2]
  exact (dyadic_theta_dependence_of_components _ _).2 (Associates.mk_eq_mk_iff_associated.1 e).symm.dvd
variable [CharZero κ]
theorem reduce2 [OneVariableFunctionField κ Ω] (v : IndexSet κ Ω) {p : ArithmeticCompatibleForms Ω 2} (h : CoordDual p) : ∃ (n : ℤ) (r : ArithmeticCompatibleForms κ 2), CoordDual r ∧ (∀ α, v.OrderGE (p.coeff α) n) ∧
    (∃ α ∈ p.support, v.ord2 (p.coeff α) = n) ∧ ∀ y, v.OrderGE (eval (algebraMap κ Ω ∘ y) p) n ∧
      (v.OrderGE (eval (algebraMap κ Ω ∘ y) p) (n + 1) ↔ eval y r = 0) := by
  classical
  obtain ⟨β, hβ, m⟩ := p.support.exists_min_image (fun α => v.ord2 (p.coeff α)) (support_nonempty.2 h.1)
  have hCoeffNe := mem_support_iff.1 hβ
  have ge : ∀ α, v.OrderGE (p.coeff α) (v.ord2 (p.coeff β)) := fun α => (v.ordGe_iff).2 ((em _).imp_right fun c => m α (mem_support_iff.2 c))
  have sc : ∀ a n, v.OrderGE ((p.coeff β)⁻¹ * a) n ↔ v.OrderGE a (v.ord2 (p.coeff β) + n) := fun a n => by
    rw [IndexSet.ordGe_mul_iff (inv_ne_zero hCoeffNe), IndexSet.order_inv2, sub_neg_eq_add, add_comm]
  choose c hc using fun α => v.exists_const_order_sub_ge_one ((sc _ 0).2 (by simpa using ge α))
  have c1 : c β = 1 := (sub_eq_zero.1 ((v.ordGe_one_algebraMap_iff).1 (by simpa [hCoeffNe] using hc β))).symm
  refine ⟨_, ∑ α ∈ p.support, monomial α (c α), (CoordDual.of_homogeneous_ne_zero (.sum _ _ _ fun α a => isHomogeneous_monomial _
    (by_contra fun n => mem_support_iff.1 a (h.2.coeff_eq_zero n))) fun e => ?_).1, ge, ⟨β, hβ, rfl⟩, fun y => ?_⟩
  · simpa [coeff_sum, coeff_monomial, hCoeffNe, c1] using congrArg (·.coeff β) e
  have k : v.OrderGE ((p.coeff β)⁻¹ * eval (algebraMap κ Ω ∘ y) p - algebraMap κ Ω (eval y (∑ α ∈ p.support, monomial α (c α)))) 1 := by
    convert IndexSet.OrderGE.sum2 fun α (_ : α ∈ p.support) => (hc α).smul (∏ i, y i ^ α i) using 1
    rw [eval_eq', map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by simp [eval_monomial, Algebra.smul_def]; ring
  generalize eval y (∑ α ∈ p.support, monomial α (c α)) = d at k ⊢
  rw [← sc, ← v.ordGe_one_algebraMap_iff]
  exact ⟨by simpa using (sc _ 0).1 (by simpa using (k.mono zero_le_one).add (v.ordGe_zero_algebraMap d)),
    fun a => by simpa using a.sub2 k, fun a => by simpa using k.add a⟩
variable [IsAlgClosed Ω]
theorem InvariantCurveSetup.eq_of_comp_equiv_symm_eq (computability2 : PullbackPrimeFacts) (w : InvariantCurveSetup g x φ q u) (y : Fin 3 → κ) (h : eval (algebraMap κ Ω ∘ g.map_mem2 y) q = 0) :
    eval (algebraMap κ Ω ∘ y) q = 0 := by
  have p := prime_mapAut w.bi w.prime
  obtain ⟨r, r1, r2, add_le_mul_add_div⟩ := exists_prime_factor_vanishing (algebraMap κ Ω ∘ y) (up Ω g (coeffMap5 φ q)) ((baseChange11 Ω g).pull_form_and_total_degree (map_form_and_totalDegree _ w.form).1).1.1
    ((eval_pullback g _ _).trans (by rw [map_algebraMap_comp, eval_map_automorphism, h, map_zero]))
  obtain ⟨s, s1, -, s2⟩ := (computability2.1 Ω 2 (baseChange11 Ω g)).1 r r1
  obtain ⟨z, hzMem, hzEq⟩ := lo (baseChange11 Ω g) (fun a => (s2 a).1) (y := g.map_mem2 x) (eval_eq_zero_of_dvd2 (s1.associated_of_dvd p ((s2 _).1 r2)).symm.dvd (by
    rw [← w.app, eval_comp_mapAut, w.on, map_zero]))
  rw [baseChange_map_eq] at hzEq
  obtain ⟨σ, rfl, k⟩ := pull w.ind w.app w.bi w.prime w.form w.on w.one w.alg w.dvd hzEq
  have a := associated_of_common_generic_zero (u := φ u) (.of_algebraicIndependent (w.ind.map' (f := σ.toAlgHom) σ.injective)) r1 (prime_mapAut (σ := σ.toAlgHom) σ.bijective w.prime) hzMem
    (by rw [eval_comp_mapAut, w.on, map_zero]) p (map_form_and_totalDegree _ w.form).1
    (coeffs_mapAut_subset_closure φ w.one) r2 ((_root_.map_dvd _ w.dvd).trans
      (((scalar_invariant_of_coeffs_subset p.ne_zero subset_rfl).up g).associated_map _ (by rintro _ ⟨α, β, rfl⟩; rw [coeff_ratio_map]; exact k _ ⟨α, β, rfl⟩)).dvd)
  exact (map_eq_zero σ.toAlgHom).1 ((eval_map_automorphism _ y q).symm.trans (eval_eq_zero_of_dvd2 a.dvd add_le_mul_add_div))

theorem InvariantCurveSetup.alg_closed_points_very_dense (computability2 : PullbackPrimeFacts) (den : ThetaHeights.PeriodicPointsDense) (d2 : 2 ≤ f.d) {l : ℕ} (hlPos11 : 0 < l) (w : InvariantCurveSetup (f.pow l) x φ q u) : ManyInvariantPrimes f := by
  classical
  have hNotSubset := not_defined_over_base (.of_algebraicIndependent w.ind) w.form w.on
  obtain ⟨t, t1, t2⟩ := Set.not_subset.1 hNotSubset
  haveI := (coeffSet_finite q).to_subtype
  haveI : OneVariableFunctionField κ (adjoin κ (conjugationEndomorphism q)) := of_finite_generated_trdeg (fun c : conjugationEndomorphism q => ⟨c, subset_adjoin _ _ c.2⟩)
    (map_injective (adjoin κ (conjugationEndomorphism q)).val (by
      rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]; exact congrArg _ Subtype.range_coe))
    (trdeg_eq_one_iff.2 ⟨t, subset_adjoin _ _ t1, mt mem_closure_empty_iff.2 t2, w.one.trans (closure_subset_closure_of_subset2 (Set.singleton_subset_iff.2 (by
      simpa using Matroid.mem_closure_insert t2 (by simpa using w.one t1))))⟩).le (t := ⟨t, subset_adjoin _ _ t1⟩)
    fun c => t2 (mem_closure_empty_iff.2 (c.algebraMap (A := Ω)))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : adjoin κ (conjugationEndomorphism q) →ₐ[κ] adjoin κ (conjugationEndomorphism q), ∀ a, (ψ a : Ω) = φ a :=
    ⟨(φ.comp (adjoin κ (conjugationEndomorphism q)).val).codRestrict (adjoin κ (conjugationEndomorphism q)).toSubalgebra fun a =>
      (adjoin_le_iff (T := (adjoin κ (conjugationEndomorphism q)).comap φ)).2 (by
        rintro _ ⟨α, β, rfl⟩
        exact coeffs_subset_adjoin_of_dvd_pullback computability2 w.prime (prime_mapAut w.bi w.prime) w.dvd ⟨α, β, (coeff_ratio_map _ q α β).symm⟩) a.2, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
  obtain ⟨Q, hQ⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap (adjoin κ (conjugationEndomorphism q)) Ω)) :=
    mem_range_map_iff_coeffs_subset.2 fun a ha => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
      exact ⟨⟨_, subset_adjoin _ _ ⟨α, β, rfl⟩⟩, by rw [coeff_C_mul, ← div_eq_inv_mul]; rfl⟩
  have aQ : Associated (MvPolynomial.map (algebraMap _ Ω) Q) q := hQ ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  clear hQ
  generalize adjoin κ (conjugationEndomorphism q) = L at *
  have hDualQ : CoordDual Q := (CoordDual.of_homogeneous_ne_zero (.of_map (algebraMap L Ω).injective (w.form.of_dvd3 aQ.dvd).2) fun z =>
    aQ.ne_zero_iff.2 w.form.1 (by rw [z, map_zero])).1
  have ev : ∀ y, eval (algebraMap κ L ∘ y) Q = 0 ↔ eval (algebraMap κ Ω ∘ y) q = 0 := fun y => by
    rw [← map_eq_zero (algebraMap L Ω), map_eval]
    exact ⟨eval_eq_zero_of_dvd2 aQ.dvd, eval_eq_zero_of_dvd2 aQ.symm.dvd⟩
  obtain ⟨R, hR⟩ : Q ∣ up L (f.pow l) (coeffMap5 ψ Q) := dvd_of_map_dvd3 (Ω := Ω) (aQ.dvd.trans (w.dvd.trans ((_root_.map_dvd _
    (_root_.map_dvd _ aQ.symm.dvd)).trans (dvd_of_eq (by
      simp only [up, map_bind₁, MvPolynomial.map_map]
      congr 3
      exact RingHom.ext fun a => (hψ a).symm)))))
  have hDualR : CoordDual R := CoordDual.of_dvd3 (CoordDual.of_homogeneous_ne_zero ((baseChange11 L (f.pow l)).pull_is_homogeneous (map_form_and_totalDegree (ψ : L →+* L) hDualQ).1.2)
    fun e => by
      obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval (algebraMap κ Ω ∘ z) q = 0 => w.form.1 (funext_set
        (fun _ => Set.range (algebraMap κ Ω)) (fun _ => Set.infinite_range_of_injective (algebraMap κ Ω).injective) fun z hz => by
          choose z' hz' using fun i => hz i trivial
          exact (funext hz' : algebraMap κ Ω ∘ z' = z) ▸ h z')
      refine hz (w.eq_of_comp_equiv_symm_eq computability2 z ((ev _).1 ((map_eq_zero ψ).1 ?_)))
      rw [← eval_map_automorphism, ← map_algebraMap_comp, ← eval_pullback]
      exact (congrArg _ e).trans (map_zero _)).1 (Dvd.intro_left Q hR.symm)
  choose n r r1 r2 add_le_mul_add_div mul_add_sq_le_pow using fun v : IndexSet κ L => reduce2 v hDualQ
  have step : ∀ v y, eval y (r v) = 0 → eval ((f.pow l).map_mem2 y) (r (upper_companion ψ v)) = 0 := fun v y h => by
    obtain ⟨m, s, s1, -, -, s2⟩ := reduce2 v hDualR
    have e : ∀ y, ψ (eval (algebraMap κ L ∘ (f.pow l).map_mem2 y) Q) = eval (algebraMap κ L ∘ y) Q * eval (algebraMap κ L ∘ y) R :=
      fun y => by rw [← eval_map_automorphism, ← map_algebraMap_comp, ← eval_pullback, hR, map_mul]
    obtain ⟨z, hz⟩ := not_forall.1 fun h : ∀ z, eval z (r v * s) = 0 => ((r1 v).mul s1).1 (MvPolynomial.funext h)
    rw [map_mul, mul_eq_zero, not_or, ← (mul_add_sq_le_pow v z).2, ← (s2 z).2] at hz
    have le : ramificationBound ψ v * n (upper_companion ψ v) ≤ n v + m := not_lt.1 fun c => hz.2 (IndexSet.OrderGE.of_const_mul_error
      ((e z ▸ (ordGe_map_iff ψ v _ _).2 (mul_add_sq_le_pow _ _).1).mono (by omega)) hz.1)
    have := e y ▸ ((mul_add_sq_le_pow v y).2.2 h).mul (s2 y).1
    rw [IndexSet.ordGe_iff, order_map, map_eq_zero] at this
    exact (mul_add_sq_le_pow _ _).2.1 ((IndexSet.ordGe_iff _).2 (this.imp_right fun c => lt_of_mul_lt_mul_left (by omega) (Int.natCast_nonneg (ramificationBound ψ v))))
  have zero : ∀ a : L, Transcendental κ a → ∃ v : IndexSet κ L, 0 < v.ord2 a := fun a ha => by_contra fun c =>
    (index_weight_pos_of_transcendental ha).ne' (Int.natCast_eq_zero.1 ((finsum_pos_part_ord_eq_degree a).symm.trans
      (finsum_eq_zero_of_forall_eq_zero fun v => max_eq_right (not_lt.1 fun h => c ⟨v, h⟩))))
  obtain ⟨v₀, -⟩ := zero _ (OneVariableFunctionField.out (k := κ) (Φ := L)).choose_spec.1
  intro G hG
  obtain ⟨y, a, b, lt, cyc, hy⟩ := den κ (Fin 3) _ (f.pow l).F ⟨(f.pow_degree l).symm ▸ d2.trans (Nat.le_self_pow hlPos11.ne' _),
    (f.pow l).hom, (f.pow l).hSolutions⟩ _ (mul_ne_zero hG (r1 v₀).1)
  change (f.pow l).map_mem2^[a] y = (f.pow l).map_mem2^[b] y at cyc
  rw [map_mul, mul_ne_zero_iff] at hy
  have nb : ∀ i, eval (algebraMap κ L ∘ (f.pow l).map_mem2^[i] y) Q ≠ 0 := fun i => by
    induction i with
    | zero => exact fun e => hy.2 ((mul_add_sq_le_pow v₀ y).2.1 (e.symm ▸ v₀.order_ge_zero_left _))
    | succ i ih => rw [Function.iterate_succ_apply']; exact fun e => ih ((ev _).2 (w.eq_of_comp_equiv_symm_eq computability2 _ ((ev _).1 e)))
  have fin : (⋃ i < a, {v | eval ((f.pow l).map_mem2^[i] y) (r v) = 0}).Finite := (Set.finite_lt_nat a).biUnion fun i _ =>
    ((finite_ord_ne_zero _).union (Q.support.finite_toSet.biUnion fun α _ => finite_ord_ne_zero (Q.coeff α))).subset fun v hWitness =>
      or_iff_not_imp_left.2 fun c => by
        obtain ⟨α, h1, h2⟩ := add_le_mul_add_div v
        have := (v.ordGe_iff_le_ord (nb i)).1 ((mul_add_sq_le_pow v _).2.2 hWitness)
        rw [not_not.1 c] at this
        exact Set.mem_biUnion h1 (show v.ord2 _ ≠ 0 by omega)
  have le_mul_pow_zero_of_le : eval (algebraMap κ L ∘ y) Q ≠ 0 := nb 0
  obtain ⟨α, hα⟩ : ∃ α, Transcendental κ (eval (algebraMap κ L ∘ y) Q / Q.coeff α) := not_forall.1 fun h => hNotSubset (by
    rintro _ ⟨α, β, rfl⟩
    rw [coeff_ratio_eq_of_associated aQ, coeff_map, coeff_map, ← map_div₀, ← div_div_div_cancel_left' _ _ le_mul_pow_zero_of_le, div_eq_mul_inv (_ / _)]
    exact mem_closure_empty_iff.2 (((h β).mul (h α).inv).algebraMap))
  obtain ⟨v, hWitness⟩ := zero _ hα
  have a0 : Q.coeff α ≠ 0 := fun e => by simp [e] at hWitness
  rw [v.order_div2 le_mul_pow_zero_of_le a0] at hWitness
  obtain ⟨E, e1, e2, hE2⟩ := exists_prime_factor_vanishing y (r v) (r1 v).1 ((mul_add_sq_le_pow v y).2.1 ((v.ordGe_iff_le_ord le_mul_pow_zero_of_le).2 (by
    have := (v.ordGe_iff_le_ord a0).1 (r2 v α); omega)))
  have it : ∀ i z, eval z E = 0 → eval ((f.pow l).map_mem2^[i] z) (r ((upper_companion ψ)^[i] v)) = 0 := fun i z h => by
    induction i with
    | zero => exact eval_eq_zero_of_dvd2 e2 h
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  have low : ∀ i, ∃ j < a, (f.pow l).map_mem2^[i] y = (f.pow l).map_mem2^[j] y := fun i => by
    induction i with
    | zero => exact ⟨0, by omega, rfl⟩
    | succ i ih =>
      obtain ⟨j, h, e⟩ := ih
      rw [Function.iterate_succ_apply', e, ← Function.iterate_succ_apply' (f.pow l).map_mem2]
      exact (Nat.succ_le_of_lt h).eq_or_lt.elim (fun c => ⟨b, lt, c.symm ▸ cyc⟩) fun c => ⟨_, c, rfl⟩
  refine ⟨E, e1, hasBasicBound_of_infinite_dvd_pull computability2 e1 ((r1 v).of_dvd3 e2) (Finset.prod_ne_zero_iff.2 fun v (_ : v ∈ fin.toFinset) => (r1 v).1)
    (Set.infinite_range_of_injective (mul_right_injective₀ hlPos11.ne')) ?_, fun d => hy.1 (eval_eq_zero_of_dvd2 d hE2)⟩
  rintro _ ⟨i, rfl⟩
  haveI := (Ideal.span_singleton_prime e1.ne_zero).2 e1
  refine Ideal.mem_span_singleton.1 ((IsPrime.vanishingIdeal_zeroLocus (K := κ) _).le fun z hz => ?_)
  obtain ⟨j, h, e⟩ := low i
  rw [HomogeneousSelfMap.aeval_pull, HomogeneousSelfMap.pow_eval_eq_iterate, Function.iterate_mul, ← funext (f.pow_eval_eq_iterate (L := κ) l)]
  exact eval_eq_zero_of_dvd2 (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 (Set.mem_biUnion h (show eval _ _ = 0 from e ▸ it i y hE2))))
    (it i z (hz E (Ideal.mem_span_singleton_self E)))

end
end SupplementaryConditions.W
