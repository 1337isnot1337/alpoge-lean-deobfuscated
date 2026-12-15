/- Reading edition
Represents elements of the projective function field as quotients of equal-degree coprime
forms and uses transcendence and a generator argument to deduce an invariant fibration
from a rational relation between pulled-back quotients.
-/

import P.AdditionalResults.D.DynamicalPrimeReductionStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.TraceForms
open MvPolynomial IntermediateField ArithmeticBackground
open BoundContext (embed2)
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {x : Fin (2 + 1) → Ω}

theorem exists_homogeneous_quotient_repr {a : Ω} (ha : a ∈ adjoin κ (embed2 x)) : ∃ (A B : ArithmeticCompatibleForms κ 2) (m : ℕ), A.IsHomogeneous m ∧ B.IsHomogeneous m ∧
    aeval x B ≠ 0 ∧ a = aeval x A / aeval x B := by
  have z : ∃ (A B : ArithmeticCompatibleForms κ 2) (m : ℕ), A.IsHomogeneous m ∧ B.IsHomogeneous m ∧ aeval x B ≠ 0 ∧ 0 = aeval x A / aeval x B :=
    ⟨0, 1, 0, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp⟩
  induction ha using adjoin_induction with
  | mem a h =>
    obtain ⟨i, j, rfl⟩ := h
    by_cases e : x j = 0
    exacts [by rwa [e, div_zero], ⟨X i, X j, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simpa using e, by simp⟩]
  | algebraMap c => exact ⟨C c, 1, 0, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add a b _ _ h h' =>
    obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := h
    obtain ⟨A', B', m', b1, b2, first_index_card_le_two_pow_T, rfl⟩ := h'
    exact ⟨A * B' + B * A', B * B', _, (a1.mul b2).add (a2.mul b1), a2.mul b2, by simp [a3, first_index_card_le_two_pow_T], by simp [div_add_div _ _ a3 first_index_card_le_two_pow_T]⟩
  | inv a _ h =>
    obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := h
    by_cases e : aeval x A = 0
    exacts [by rwa [e, zero_div, _root_.inv_zero], ⟨B, A, m, a2, a1, e, inv_div _ _⟩]
  | mul a b _ _ h h' =>
    obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := h
    obtain ⟨A', B', m', b1, b2, first_index_card_le_two_pow_T, rfl⟩ := h'
    exact ⟨A * A', B * B', _, a1.mul b1, a2.mul b2, by simp [a3, first_index_card_le_two_pow_T], by simp [div_mul_div_comm]⟩
theorem exists_coprime_homogeneous_quotient_repr {a : Ω} (ha : a ∈ adjoin κ (embed2 x)) (a0 : a ≠ 0) : ∃ A B : ArithmeticCompatibleForms κ 2, CoordDual A ∧ CoordDual B ∧
    A.totalDegree = B.totalDegree ∧ IsRelPrime A B ∧ aeval x B ≠ 0 ∧ a = aeval x A / aeval x B := by
  obtain ⟨A, B, m, a1, a2, a3, rfl⟩ := exists_homogeneous_quotient_repr ha
  have hANe : A ≠ 0 := fun e => a0 (by simp [e])
  have hBNe8 : B ≠ 0 := fun e => a3 (by simp [e])
  obtain ⟨A, B, c, h, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors A hANe B
  have e := (a1.totalDegree hANe).trans (a2.totalDegree hBNe8).symm
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hANe) (right_ne_zero_of_mul hANe),
    totalDegree_mul_of_isDomain (left_ne_zero_of_mul hBNe8) (right_ne_zero_of_mul hBNe8)] at e
  rw [map_mul] at a3
  exact ⟨A, B, (CoordDual.of_homogeneous_ne_zero a1 hANe).1.of_dvd3 (dvd_mul_left _ _), (CoordDual.of_homogeneous_ne_zero a2 hBNe8).1.of_dvd3 (dvd_mul_left _ _),
    add_left_cancel e, h, right_ne_zero_of_mul a3, by rw [map_mul, map_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul a3)]⟩
theorem homogeneous_quotient_mem_adjoin {A B : ArithmeticCompatibleForms κ 2} {m : ℕ} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (h : x 0 ≠ 0) :
    aeval x A / aeval x B ∈ adjoin κ (embed2 x) := by
  have k : ∀ P : ArithmeticCompatibleForms κ 2, aeval ((x 0)⁻¹ • x) P ∈ adjoin κ (embed2 x) := fun P => (Algebra.adjoin_le (S := (adjoin κ (embed2 x)).toSubalgebra)
    (Set.range_subset_iff.2 fun i => subset_adjoin κ (embed2 x) ⟨i, 0, (div_eq_inv_mul _ _).symm⟩))
      ((Algebra.adjoin_range_eq_range_aeval κ ((x 0)⁻¹ • x)).ge ⟨P, rfl⟩)
  rw [← mul_div_mul_left _ _ (pow_ne_zero m (inv_ne_zero h)), ← aeval_smul_of_is_homogeneous hA, ← aeval_smul_of_is_homogeneous hB]
  exact div_mem (k A) (k B)
variable [IsAlgClosed κ]
theorem exists_algebraMap_eq_of_isAlgebraic {a : Ω} (h : IsAlgebraic κ a) : ∃ c, algebraMap κ Ω c = a := minpoly.mem_range_of_degree_eq_one κ a
  (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible h.isIntegral))
theorem exists_affine_point_nonvanishing {A : ArithmeticCompatibleForms κ 2} {m : ℕ} (h : A.IsHomogeneous m) (h0 : A ≠ 0) : ∃ p : Fin (2 + 1) → κ, p 0 = 1 ∧ aeval p A ≠ 0 := by
  obtain ⟨p, hp⟩ := not_forall.1 fun e => mul_ne_zero (X_ne_zero 0) h0 (MvPolynomial.funext e)
  rw [map_zero, map_mul, eval_X, mul_eq_zero, not_or] at hp
  exact ⟨(p 0)⁻¹ • p, inv_mul_cancel₀ hp.1, by rw [aeval_smul_of_is_homogeneous h]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp.1)) hp.2⟩
theorem exists_specialization_transcendental {P Q : ArithmeticCompatibleForms κ 2} {m : ℕ} (hP : P.IsHomogeneous m) (hQ : Q.IsHomogeneous m) (hQNe6 : Q ≠ 0) (h : ∀ c, P ≠ C c * Q) :
    ∃ θ : ArithmeticCompatibleForms κ 2 →ₐ[κ] RatFunc κ, θ Q ≠ 0 ∧ Transcendental κ (θ P / θ Q) ∧
      ∀ A B, CoordDual A → CoordDual B → IsRelPrime A B → θ A ≠ 0 ∨ θ B ≠ 0 := by
  obtain ⟨p, p0, hp⟩ := exists_affine_point_nonvanishing hQ hQNe6
  obtain ⟨p', hpDeg, hp'⟩ := exists_affine_point_nonvanishing ((hP.sub (hQ.C_mul (aeval p P / aeval p Q))).mul ((isHomogeneous_X κ 1).sub
    ((isHomogeneous_X κ 0).C_mul (p 1)))) (mul_ne_zero (sub_ne_zero.2 (h _)) fun e => by
      simpa using congrArg (eval (Pi.single 1 1)) e)
  simp only [map_mul, map_sub, aeval_C, aeval_X, hpDeg, mul_one, Algebra.algebraMap_self, RingHom.id_apply, mul_ne_zero_iff] at hp'
  obtain ⟨y, hy⟩ : ∃ y, y = fun i => Polynomial.C (p' i - p i) * Polynomial.X + Polynomial.C (p i) := ⟨_, rfl⟩
  have e0 : ∀ A, Polynomial.aeval (0 : κ) (aeval y A) = aeval p A := fun A => by rw [comp_aeval_apply]; simp [hy]
  have e1 : ∀ A, Polynomial.aeval (1 : κ) (aeval y A) = aeval p' A := fun A => by rw [comp_aeval_apply]; simp [hy]
  let j := IsScalarTower.toAlgHom κ (Polynomial κ) (RatFunc κ)
  have inj : Function.Injective j := IsFractionRing.injective _ _
  have q0 : j (aeval y Q) ≠ 0 := (map_ne_zero_iff _ inj).2 fun e => hp (by rw [← e0, e, map_zero])
  refine ⟨j.comp (aeval y), q0, fun e => ?_, fun A B a b c => by_contra fun e => ?_⟩
  · obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_isAlgebraic e
    have : algebraMap κ _ c * aeval y Q = aeval y P := inj (by rw [map_mul, j.commutes]; exact (eq_div_iff q0).1 hc)
    have a0 := congrArg (Polynomial.aeval (0 : κ)) this
    have a1 := congrArg (Polynomial.aeval (1 : κ)) this
    rw [map_mul, AlgHom.commutes] at a0 a1
    rw [e0, e0] at a0
    rw [e1, e1] at a1
    exact hp'.1 (by rw [← a0, ← a1, mul_div_cancel_right₀ _ hp, sub_self])
  · obtain ⟨ρ, U, V, hRel, hρ⟩ := elim a b c 0 1 (by decide)
    have a' : aeval y A = 0 := (map_eq_zero_iff _ inj).1 (not_not.1 (not_or.1 e).1)
    have b' : aeval y B = 0 := (map_eq_zero_iff _ inj).1 (not_not.1 (not_or.1 e).2)
    have : Polynomial.aeval (y 1) ρ = aeval y U * aeval y A + aeval y V * aeval y B := hρ _ y (by simp [hy, p0, hpDeg])
    obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_isAlgebraic (κ := κ) (a := j (y 1)) ⟨ρ, hRel, by rw [Polynomial.aeval_algHom_apply, this, a', b']; simp⟩
    have := congrArg (·.coeff 1) (inj ((j.commutes c).trans hc))
    exact hp'.2 (by simpa [hy, Polynomial.coeff_C] using this.symm)
theorem exists_generator_of_algebraic_subfield (hx : AlgebraicIndependent κ x) {u : Ω} (hu : u ∈ adjoin κ (embed2 x)) (huTransc2 : Transcendental κ u)
    (L : IntermediateField κ Ω) (hL : ∀ a ∈ L, a ∈ adjoin κ (embed2 x) ∧ IsAlgebraic κ⟮u⟯ a) : ∃ w ∈ L, L ≤ κ⟮w⟯ := by
  obtain ⟨P, Q, m, hP, hQ, hQNe6, rfl⟩ := exists_homogeneous_quotient_repr hu
  obtain ⟨θ, t1, t2, hTheta⟩ := exists_specialization_transcendental hP hQ (fun e => hQNe6 (by simp [e])) fun c e => huTransc2 (by
    rw [e, map_mul, mul_div_cancel_right₀ _ hQNe6, aeval_C]; exact isAlgebraic_algebraMap c)
  have := RingHom.ker_isPrime θ
  have n0 : ∀ B : (RingHom.ker θ).primeCompl, aeval x B.1 ≠ 0 := fun B e => B.2 (((map_eq_zero_iff _ hx).1 e).symm ▸ zero_mem _)
  let j : Localization.AtPrime (RingHom.ker θ) →ₐ[κ] Ω :=
    IsLocalization.liftAlgHom (M := (RingHom.ker θ).primeCompl) (f := aeval x) fun B => (n0 B).isUnit
  let e : Localization.AtPrime (RingHom.ker θ) →ₐ[κ] RatFunc κ :=
    IsLocalization.liftAlgHom (M := (RingHom.ker θ).primeCompl) (f := θ) fun B => Ne.isUnit B.2
  have hj : ∀ A B, j (IsLocalization.mk' _ A B) = aeval x A / aeval x B.1 := fun A B =>
    (IsLocalization.lift_mk'_spec _ A _ B).2 (mul_div_cancel₀ _ (n0 B)).symm
  have he : ∀ A B, e (IsLocalization.mk' _ A B) = θ A / θ B.1 := fun A B =>
    (IsLocalization.lift_mk'_spec _ A _ B).2 (mul_div_cancel₀ _ B.2).symm
  have inj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun z hz => by
    obtain ⟨A, B, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker θ).primeCompl z
    rw [(map_eq_zero_iff _ hx).1 ((div_eq_zero_iff.1 ((hj A B).symm.trans hz)).resolve_right (n0 B)), IsLocalization.mk'_zero]
  have hInvMem : ∀ z, e z ≠ 0 → (j z)⁻¹ ∈ j.range := fun z hz => by
    obtain ⟨A, B, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker θ).primeCompl z
    exact ⟨IsLocalization.mk' _ B.1 ⟨A, (div_ne_zero_iff.1 (he A B ▸ hz)).1⟩, (hj _ _).trans (by rw [hj, inv_div])⟩
  let S : Subalgebra κ⟮aeval x P / aeval x Q⟯ Ω := ⟨j.range.toSubsemiring, fun a => by
    obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff κ _).1 a.2
    change a.1 ∈ j.range
    rw [h, ← hj P ⟨Q, t1⟩, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, div_eq_mul_inv]
    refine (eq_or_ne s 0).elim (fun e => by simp [e]) fun s0 => mul_mem ⟨_, rfl⟩ (hInvMem _ fun z => t2 ⟨s, s0, ?_⟩)
    rwa [← Polynomial.aeval_algHom_apply, he] at z⟩
  have le : L.toSubalgebra ≤ j.range := fun a ha => (eq_or_ne a 0).elim (fun e => e.symm ▸ zero_mem _) fun a0 => by
    obtain ⟨A, B, a1, a2, -, a3, -, hCoprime28⟩ := exists_coprime_homogeneous_quotient_repr (hL a ha).1 a0
    rcases hTheta A B a1 a2 a3 with h | h
    · exact inv_inv a ▸ S.inv_mem_of_algebraic (x := ⟨a⁻¹, _, (hj B ⟨A, h⟩).trans (by rw [hCoprime28, inv_div])⟩) (hL a ha).2.inv
    · exact ⟨_, (hj A ⟨B, h⟩).trans hCoprime28.symm⟩
  let g : L →ₐ[κ] RatFunc κ := (e.comp (AlgEquiv.ofInjective j inj).symm.toAlgHom).comp (Subalgebra.inclusion le)
  have hLuroth := RatFunc.Luroth.eq_adjoin_generator (E := g.fieldRange)
  obtain ⟨w, hw⟩ := hLuroth.ge (mem_adjoin_simple_self κ _)
  refine ⟨w, w.2, fun a ha => ?_⟩
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff κ _).1 (hLuroth.le ⟨⟨a, ha⟩, rfl⟩)
  change g w = _ at hw
  change g _ = _ at h
  rw [← hw, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, ← map_div₀] at h
  refine (mem_adjoin_simple_iff κ _).2 ⟨r, s, (congrArg L.val (g.injective h)).trans ?_⟩
  rw [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]; rfl
theorem linearIndependent_of_transcendental_quotient {A B : ArithmeticCompatibleForms κ 2} (h : Transcendental κ (aeval x A / aeval x B)) : LinearIndependent κ ![A, B] := by
  have hBNe8 : aeval x B ≠ 0 := fun e => h (by rw [e, div_zero]; exact isAlgebraic_zero)
  refine LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' fun e => hBNe8 (by simp [e])).2 fun c e => h ?_)
  rw [← e, map_smul, Algebra.smul_def, mul_div_cancel_right₀ _ hBNe8]
  exact isAlgebraic_algebraMap c

omit [IsAlgClosed κ] in
theorem homogenize_common_zero_eq_zero {r s : Polynomial κ} (hrNe5 : r ≠ 0) (s0 : s ≠ 0) (cp : IsRelPrime r s) {e : ℕ} (he : e = max r.natDegree s.natDegree)
    (y : Fin 2 → κ) (hy : ∀ i, eval y (![r.homogenize e, s.homogenize e] i) = 0) : y = 0 := by
  have h0 : eval y (r.homogenize e) = 0 := hy 0
  have h1 : eval y (s.homogenize e) = 0 := hy 1
  by_cases one_le_y : y 1 = 0
  · have k : ∀ p : Polynomial κ, eval y (p.homogenize e) = p.coeff e * y 0 ^ e := fun p => by
      rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (e, 0) (fun b hb ne => ?_) (by simp)]
      · simp [eval_monomial, Finsupp.prod_fintype]
      · have : b.2 ≠ 0 := fun z => ne (Prod.ext (by simpa [z] using hb) z)
        simp [eval_monomial, Finsupp.prod_fintype, one_le_y, this]
    rw [k] at h0 h1
    have : y 0 ^ e = 0 := (max_choice _ _).elim (fun q => (mul_eq_zero.1 h0).resolve_left ((he.trans q).symm ▸
      Polynomial.leadingCoeff_ne_zero.2 hrNe5)) fun q => (mul_eq_zero.1 h1).resolve_left
        ((he.trans q).symm ▸ Polynomial.leadingCoeff_ne_zero.2 s0)
    exact funext (Fin.forall_fin_two.2 ⟨eq_zero_of_pow_eq_zero this, one_le_y⟩)
  · rw [Polynomial.eval_homogenize (by omega) y one_le_y, mul_eq_zero, or_iff_left (pow_ne_zero _ one_le_y)] at h0 h1
    exact absurd (cp (Polynomial.dvd_iff_isRoot.2 h0) (Polynomial.dvd_iff_isRoot.2 h1)) (Polynomial.not_isUnit_X_sub_C _)
theorem invariantFibration_of_rational_relation {f : HomogeneousSelfMap κ 2} (d2 : 2 ≤ f.d) {l : ℕ} (hlPos10 : 0 < l) (hx : AlgebraicIndependent κ x) {A B : ArithmeticCompatibleForms κ 2} (a1 : CoordDual A)
    (a2 : CoordDual B) (a3 : A.totalDegree = B.totalDegree) (hCoprime28 : IsRelPrime A B) (c2 : IsRelPrime ((f.pow l).pull A) ((f.pow l).pull B))
    {w : Ω} (slotDegree : Transcendental κ w) (hwEq5 : w = aeval x A / aeval x B) {r s : Polynomial κ}
    (h : aeval x ((f.pow l).pull A) / aeval x ((f.pow l).pull B) = Polynomial.aeval w r / Polynomial.aeval w s) : HasInvariantPencil f := by
  have b2 : B.IsHomogeneous A.totalDegree := a3 ▸ a2.2
  have hBNe7 := (map_ne_zero_iff _ hx).2 a2.1
  have hA := (f.pow l).pull_form_and_total_degree a1
  have pb := (map_ne_zero_iff _ hx).2 ((f.pow l).pull_form_and_total_degree a2).1.1
  have n0 := div_ne_zero_iff.1 (h.symm.trans_ne (div_ne_zero ((map_ne_zero_iff _ hx).2 hA.1.1) pb))
  obtain ⟨r, s, c, cp, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors r (fun e => n0.1 (by simp [e])) s
  simp only [map_mul, mul_ne_zero_iff] at h n0
  rw [mul_div_mul_left _ _ n0.1.1] at h
  obtain ⟨e, he⟩ : ∃ e, e = max r.natDegree s.natDegree := ⟨_, rfl⟩
  have ev : ∀ p : Polynomial κ, p.natDegree ≤ e → aeval x (aeval ![A, B] (p.homogenize e)) = aeval x B ^ e * Polynomial.aeval w p :=
    fun p hp => by
      rw [comp_aeval_apply, ← show _ = Polynomial.aeval w p from Polynomial.aeval_homogenize_of_eq_one hp ![w, 1] rfl,
        ← aeval_smul_of_is_homogeneous (Polynomial.isHomogeneous_homogenize p)]
      exact congrArg (aeval · _) (funext fun i => by fin_cases i <;> simp [hwEq5, mul_div_cancel₀ _ hBNe7])
  have nz := homogenize_common_zero_eq_zero (fun z => n0.1.2 (by simp [z])) (fun z => n0.2.2 (by simp [z])) cp he
  have hh : ∀ i, (![r.homogenize e, s.homogenize e] i).IsHomogeneous e :=
    Fin.forall_fin_two.2 ⟨r.isHomogeneous_homogenize, s.isHomogeneous_homogenize⟩
  obtain ⟨M, q, -, hq⟩ := exists_homogeneous_power_identity _ e hh nz
  have c1 : IsRelPrime (aeval ![A, B] (r.homogenize e)) (aeval ![A, B] (s.homogenize e)) := fun d d1 d2 => by
    have k : ∀ i, d ∣ ![A, B] i ^ (M + e) := fun i => by
      have := congrArg (aeval ![A, B]) (hq i)
      rw [Fin.sum_univ_two, map_add, map_mul, map_mul, map_pow, aeval_X] at this
      exact this ▸ dvd_add (d1.mul_left _) (d2.mul_left _)
    exact hCoprime28.pow (k 0) (k 1)
  have id : (f.pow l).pull A * aeval ![A, B] (s.homogenize e) = aeval ![A, B] (r.homogenize e) * (f.pow l).pull B := hx (by
    rw [map_mul, map_mul, ev _ (by omega), ev _ (by omega)]
    linear_combination aeval x B ^ e * (div_eq_div_iff pb n0.2.2).1 h)
  obtain ⟨v, hv⟩ := associated_of_dvd_dvd (c1.dvd_of_dvd_mul_right (id ▸ dvd_mul_right _ _))
    (c2.dvd_of_dvd_mul_right (id ▸ dvd_mul_right _ _))
  obtain ⟨c, c0, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  rw [hc, mul_comm] at hv
  have hB : C c * aeval ![A, B] (s.homogenize e) = (f.pow l).pull B :=
    mul_left_cancel₀ (right_ne_zero_of_mul (hv ▸ hA.1.1)) (by rw [← id, ← hv]; ring)
  have hAB : ∀ i, (![A, B] i).IsHomogeneous A.totalDegree := Fin.forall_fin_two.2 ⟨a1.2, b2⟩
  have m0 : 0 < A.totalDegree := Nat.pos_of_ne_zero fun z => slotDegree (by
    rw [hwEq5, totalDegree_eq_zero_iff_eq_C.1 z, totalDegree_eq_zero_iff_eq_C.1 (a3.symm.trans z), aeval_C, aeval_C, ← map_div₀]
    exact isAlgebraic_algebraMap _)
  have hPowEq : f.d ^ l = e := Nat.eq_of_mul_eq_mul_left m0 (by
    rw [mul_comm, ← f.pow_degree, ← hA.2]; exact (hv ▸ ((hh 0).aeval _ hAB).C_mul c :).totalDegree hA.1.1)
  have e2 : 2 ≤ e := hPowEq ▸ d2.trans (Nat.le_self_pow hlPos10.ne' _)
  refine ⟨l, _, ![A, B], ⟨fun i => C c * ![r.homogenize e, s.homogenize e] i, e, by omega, fun i => (hh i).C_mul c,
    fun y hy => nz y fun i => (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (hy i))).resolve_left (by simpa using c0.ne_zero)⟩, hlPos10, e2, hAB,
    linearIndependent_of_transcendental_quotient (hwEq5 ▸ slotDegree), Fin.forall_fin_two.2 ⟨hv.symm.trans ?_, hB.symm.trans ?_⟩⟩ <;>
    exact ((map_mul (aeval ![A, B]) _ _).trans (congrArg (· * _) (aeval_C _ c))).symm

theorem exceptional_height_reduction_holds : PullbackFactsImplyPencil := fun hProp κ Ω _ _ _ _ _ _ f d2 l (x : Fin (2 + 1) → Ω) φ u hlPos10 st hu => by
  have hx : AlgebraicIndependent κ x := st.lift.ind
  have hφ : ∀ A, φ (aeval x A) = aeval x ((f.pow l).pull A) := fun A => by
    rw [comp_aeval_apply, HomogeneousSelfMap.aeval_pull]; exact congrArg (aeval · A) (funext st.lift.app)
  obtain ⟨w, ⟨hAlg, hMem⟩, hw⟩ := exists_generator_of_algebraic_subfield hx hu st.transcendental_ratio (adjoin κ (embed2 x) ⊓ (algebraicClosure κ⟮u⟯ Ω).restrictScalars κ)
    fun a h => ⟨h.1, mem_algebraicClosure_iff.1 h.2⟩
  have slotDegree : Transcendental κ w := fun h => st.transcendental_ratio (mem_algebraicClosure_iff.1 (adjoin_simple_le_iff.2
    (mem_algebraicClosure_iff.2 h) (hw ⟨hu, (algebraicClosure κ⟮u⟯ Ω).algebraMap_mem ⟨u, mem_adjoin_simple_self κ u⟩⟩)))
  have hwNe : w ≠ 0 := fun e => slotDegree (e ▸ isAlgebraic_zero)
  obtain ⟨A, B, a1, a2, a3, hCoprime28, hBNe7, hwEq5⟩ := exists_coprime_homogeneous_quotient_repr hAlg hwNe
  have b2 : B.IsHomogeneous A.totalDegree := a3 ▸ a2.2
  have e1 : φ w = aeval x ((f.pow l).pull A) / aeval x ((f.pow l).pull B) := by rw [hwEq5, map_div₀, hφ, hφ]
  have le : κ⟮u⟯ ≤ ((algebraicClosure κ⟮u⟯ Ω).restrictScalars κ).comap φ :=
    adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 st.keep)
  have m1 : φ w ∈ adjoin κ (embed2 x) := by
    rw [e1]; exact homogeneous_quotient_mem_adjoin ((f.pow l).pull_is_homogeneous a1.2) ((f.pow l).pull_is_homogeneous b2) (hx.ne_zero 0)
  let ρ : κ⟮u⟯ →+* algebraicClosure κ⟮u⟯ Ω := (φ.toRingHom.comp (algebraMap κ⟮u⟯ Ω)).codRestrict _ fun a => le a.2
  have hAlgW : IsAlgebraic (algebraicClosure κ⟮u⟯ Ω) (φ.toRingHom w) :=
    (mem_algebraicClosure_iff.1 hMem).ringHom_of_comp_eq ρ φ.toRingHom ρ.injective (RingHom.ext fun _ => rfl)
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff κ _).1 (hw ⟨m1, mem_algebraicClosure_iff.2 (hAlgW.restrictScalars κ⟮u⟯)⟩)
  exact invariantFibration_of_rational_relation d2 hlPos10 hx a1 a2 a3 hCoprime28 ((hProp.1 κ 2 (f.pow l)).2 A B hCoprime28) slotDegree hwEq5 (e1.symm.trans h)

end SupplementaryConditions.TraceForms
