/- Reading edition
Builds discrete valuation rings from Noetherian subrings with a uniformizer, expands
derivations of polynomial evaluations, and constructs valuations along hypersurfaces at
smooth points with derivations preserving integrality.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.FieldDescent
open MvPolynomial IntermediateField Set
variable {k K τ : Type} [Field k] [Field K] [Algebra k K]
theorem exists_dvr_of_uniformizer (R : Subring K) [IsNoetherianRing R] {π : K} (m : π ∈ R) (n : π⁻¹ ∉ R) (h : ∀ x ∈ R, x⁻¹ ∈ R ∨ x / π ∈ R) (fr : ∀ x, ∃ a ∈ R, ∃ b ∈ R, x = a / b) :
    ∃ O : ValuationSubring K, (∀ x, x ∈ O ↔ x ∈ R) ∧ IsDiscreteValuationRing O := by
  have hPiNe : π ≠ 0 := fun z => n (by rw [z, inv_zero]; exact zero_mem _)
  have nu : ¬ IsUnit (⟨π, m⟩ : R) := fun u => by
    obtain ⟨b, e⟩ := u.exists_right_inv
    exact n (by rw [inv_eq_of_mul_eq_one_right (congrArg Subtype.val e)]; exact b.2)
  have hFactor : ∀ a ∈ R, ∃ (l : ℕ) (u : K), u ∈ R ∧ u⁻¹ ∈ R ∧ a = π ^ l * u := fun a p => by
    by_cases z : a = 0
    · exact ⟨0, 0, zero_mem _, by rw [inv_zero]; exact zero_mem _, by rw [z, mul_zero]⟩
    obtain ⟨l, u, d, e⟩ := WfDvdMonoid.max_power_factor' (a₀ := (⟨a, p⟩ : R)) (fun q => z (congrArg Subtype.val q)) nu
    refine ⟨l, u, u.2, (h u u.2).resolve_right fun q => d ⟨⟨_, q⟩, Subtype.ext (mul_div_cancel₀ _ hPiNe).symm⟩, congrArg Subtype.val e⟩
  have key : ∀ (l l' : ℕ) (u u' : K), u ∈ R → u'⁻¹ ∈ R → l' ≤ l → π ^ l * u / (π ^ l' * u') ∈ R := fun l l' u u' p p' q => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le q
    rw [pow_add, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hPiNe), div_eq_mul_inv]
    exact mul_mem (mul_mem (pow_mem m c) p) p'
  let O : ValuationSubring K := ⟨R, fun x => by
    obtain ⟨a, p, b, q, rfl⟩ := fr x
    obtain ⟨l, u, p1, p2, rfl⟩ := hFactor a p
    obtain ⟨l', u', hPderivNeZero, hPderivRNeZero, rfl⟩ := hFactor b q
    rw [inv_div]
    exact (le_total l' l).imp (key _ _ _ _ p1 hPderivRNeZero) (key _ _ _ _ hPderivNeZero p2)⟩
  have : IsNoetherianRing O := ‹IsNoetherianRing R›
  have hNotField : ¬ IsField O := fun f => by
    obtain ⟨b, e⟩ := f.mul_inv_cancel (a := ⟨π, m⟩) fun q => hPiNe (congrArg Subtype.val q)
    exact n (by rw [inv_eq_of_mul_eq_one_right (congrArg Subtype.val e)]; exact b.2)
  exact ⟨O, fun _ => Iff.rfl, ((IsDiscreteValuationRing.TFAE O hNotField).out 1 2).2 (inferInstance : ValuationRing O)⟩
theorem derivation_aeval_eq_sum_pderiv3 [Fintype τ] (δ : Derivation k K K) (η : τ → K) (P : MvPolynomial τ k) : δ (aeval η P) = ∑ o, aeval η (pderiv o P) * δ (η o) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q a b => simp only [map_add, a, b, add_mul, Finset.sum_add_distrib]
  | mul_X p i a =>
    simp only [map_mul, aeval_X, Derivation.leibniz, a, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, pderiv_X, Pi.single_apply]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ p => by simp [p.symm]) (by simp)]
    simp
theorem exists_prime_factor_vanishing_at (q : τ → k) (a : MvPolynomial τ k) : a ≠ 0 → eval q a = 0 → ∃ φ ψ, Prime φ ∧ eval q φ = 0 ∧ a = φ * ψ := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => (h rfl).elim
  | h₂ a u => exact fun _ z => ((u.map (eval q)).ne_zero z).elim
  | h₃ a p a0 hp ih =>
    intro _ z
    rw [map_mul, mul_eq_zero] at z
    rcases z with z | z
    · exact ⟨p, a, hp, z, rfl⟩
    · obtain ⟨φ, ψ, h1, h2, rfl⟩ := ih a0 z
      exact ⟨φ, p * ψ, h1, h2, mul_left_comm _ _ _⟩
theorem exists_prime_locally_generated_by_pair {q : τ → k} {χ : MvPolynomial τ k} {o i : τ} (hONeI : o ≠ i) (q0 : eval q χ = 0) (hPderivNeZero : eval q (pderiv o χ) ≠ 0) (hQiZero : q i = 0) :
    ∃ P : Ideal (MvPolynomial τ k), P.IsPrime ∧ χ ∈ P ∧ X i ∈ P ∧ (∀ a ∈ P, eval q a = 0) ∧ ∃ ψ ∉ P, ∀ a ∈ P, ∃ c c', ψ * a = χ * c + X i * c' := by
  classical
  obtain ⟨r, hrX, hr⟩ : ∃ r : MvPolynomial τ k →ₐ[k] MvPolynomial τ k, r (X i) = 0 ∧ ∀ a, ∃ c, a = r a + X i * c := by
    refine ⟨aeval (Function.update X i 0), by simp, fun a => ?_⟩
    have e : (Ideal.Quotient.mkₐ k (Ideal.span {(X i : MvPolynomial τ k)})).comp (aeval (Function.update X i 0)) = Ideal.Quotient.mkₐ k _ := MvPolynomial.algHom_ext fun j => by
      by_cases p : j = i
      · rw [p, AlgHom.comp_apply, aeval_X, Function.update_self, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)).symm
      · rw [AlgHom.comp_apply, aeval_X, Function.update_of_ne p]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (AlgHom.congr_fun e a).symm)
    exact ⟨c, by rw [← hc]; exact (add_sub_cancel _ _).symm⟩
  have ev : ∀ a, eval q (r a) = eval q a := fun a => by
    obtain ⟨c, e⟩ := hr a
    conv_rhs => rw [e, map_add, map_mul, eval_X, hQiZero, zero_mul, add_zero]
  obtain ⟨ρ, hRhoSpec⟩ := hr χ
  have hPderivRNeZero : eval q (pderiv o (r χ)) ≠ 0 := by
    rw [hRhoSpec, map_add, Derivation.leibniz, pderiv_X_of_ne hONeI.symm, smul_zero, add_zero, smul_eq_mul, map_add, map_mul, eval_X, hQiZero, zero_mul, add_zero] at hPderivNeZero
    exact hPderivNeZero
  obtain ⟨φ, ψ, hPsiSpec, realCast_intMatrix, e⟩ := exists_prime_factor_vanishing_at q (r χ) (fun z => hPderivRNeZero (by rw [z, map_zero, map_zero])) ((ev χ).trans q0)
  have := (Ideal.span_singleton_prime hPsiSpec.ne_zero).2 hPsiSpec
  have hEvalZero66 : ∀ a ∈ (Ideal.span {φ}).comap r, eval q a = 0 := fun a m => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 m
    rw [← ev, show r a = φ * c from hc, map_mul, realCast_intMatrix, zero_mul]
  refine ⟨(Ideal.span {φ}).comap r, Ideal.IsPrime.comap r, Ideal.mem_span_singleton.2 ⟨ψ, e⟩, ?_, hEvalZero66, ψ, fun m => hPderivRNeZero ?_, fun a m => ?_⟩
  · rw [Ideal.mem_comap, hrX]
    exact zero_mem _
  · rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, realCast_intMatrix, hEvalZero66 ψ m, zero_mul, zero_mul, add_zero]
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 m
    obtain ⟨c', e'⟩ := hr a
    refine ⟨c, ψ * c' - ρ * c, ?_⟩
    rw [show r a = φ * c from hc] at e'
    rw [e] at hRhoSpec
    rw [e', hRhoSpec]
    ring
theorem exists_derivation_stable_valuation_subring [Fintype τ] {η : τ → K} (top : adjoin k (range η) = ⊤) {q : τ → k} {χ : MvPolynomial τ k} {o i : τ} (hONeI : o ≠ i) (hEtaNe : η i ≠ 0) (z : aeval η χ = 0)
    (ker : ∀ a, aeval η a = 0 → χ ∣ a) (q0 : eval q χ = 0) (hPderivNeZero : eval q (pderiv o χ) ≠ 0) (hQiZero : q i = 0) :
    ∃ O : ValuationSubring K, IsDiscreteValuationRing O ∧ (∀ a : MvPolynomial τ k, aeval η a ∈ O) ∧ (η i)⁻¹ ∉ O ∧
      (∀ a : MvPolynomial τ k, eval q a ≠ 0 → aeval η a ≠ 0 ∧ (aeval η a)⁻¹ ∈ O) ∧ ∀ δ : Derivation k K K, (∀ j ≠ o, δ (η j) ∈ O) → ∀ x ∈ O, δ x ∈ O := by
  classical
  obtain ⟨P, hP, hPSpec, m768693, hEvalZero66, ψ, hPsiAux, hψ⟩ := exists_prime_locally_generated_by_pair hONeI q0 hPderivNeZero hQiZero
  have ne : ∀ b ∉ P, aeval η b ≠ 0 := fun b n z => n (P.mem_of_dvd (ker b z) hPSpec)
  obtain ⟨R, hNoeth, hR⟩ : ∃ R : Subring K, IsNoetherianRing R ∧ ∀ x, x ∈ R ↔ ∃ a, ∃ b ∉ P, x = aeval η a / aeval η b := by
    have u : ∀ b : P.primeCompl, IsUnit ((aeval η : MvPolynomial τ k →ₐ[k] K).toRingHom b) := fun b => (ne b b.2).isUnit
    have e : ∀ a (b : P.primeCompl), IsLocalization.lift (S := Localization.AtPrime P) u (IsLocalization.mk' _ a b) = aeval η a / aeval η b.1 := fun a b =>
      (IsLocalization.lift_mk'_spec u a _ b).2 (mul_div_cancel₀ _ (ne b b.2)).symm
    refine ⟨(IsLocalization.lift (S := Localization.AtPrime P) u).range, inferInstance, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
      exact ⟨a, b, b.2, e a b⟩
    · rintro ⟨a, b, n, rfl⟩
      exact ⟨_, e a ⟨b, n⟩⟩
  have n1 : (1 : MvPolynomial τ k) ∉ P := (Ideal.ne_top_iff_one P).1 hP.ne_top
  have m1 : ∀ a : MvPolynomial τ k, aeval η a ∈ R := fun a => (hR _).2 ⟨a, 1, n1, by rw [map_one, div_one]⟩
  have hInvMem : ∀ b ∉ P, (aeval η b)⁻¹ ∈ R := fun b n => (hR _).2 ⟨1, b, n, by rw [map_one, one_div]⟩
  have hEtaInvNot : (η i)⁻¹ ∉ R := fun m => by
    obtain ⟨a, b, n, e⟩ := (hR _).1 m
    refine n ((P.sub_mem_iff_left (P.mul_mem_right a m768693)).1 (by_contra fun p => ne _ p ?_))
    rw [eq_div_iff (ne b n)] at e
    rw [map_sub, map_mul, aeval_X, ← e, mul_inv_cancel_left₀ hEtaNe, sub_self]
  obtain ⟨O, hO, hOSpec⟩ := exists_dvr_of_uniformizer R (π := η i) (by simpa using m1 (X i)) hEtaInvNot (fun x m => by
      obtain ⟨a, b, n, rfl⟩ := (hR _).1 m
      by_cases p : a ∈ P
      · obtain ⟨c, c', e⟩ := hψ a p
        have e' := congrArg (aeval η) e
        rw [map_add, map_mul, map_mul, map_mul, z, zero_mul, zero_add, aeval_X] at e'
        refine .inr ((hR _).2 ⟨c', ψ * b, fun t => (hP.mem_or_mem t).elim hPsiAux n, ?_⟩)
        rw [map_mul, div_div, div_eq_div_iff (mul_ne_zero (ne b n) hEtaNe) (mul_ne_zero (ne ψ hPsiAux) (ne b n))]
        linear_combination aeval η b * e'
      · exact .inl ((hR _).2 ⟨b, a, p, inv_div _ _⟩)) fun x => by
    obtain ⟨a, b, e⟩ := (mem_adjoin_range_iff k η x).1 (top ▸ mem_top)
    exact ⟨_, m1 a, _, m1 b, e⟩
  simp only [← hO] at m1 hInvMem hEtaInvNot hR
  refine ⟨O, hOSpec, m1, hEtaInvNot, fun a p => ⟨ne a fun m => p (hEvalZero66 a m), hInvMem a fun m => p (hEvalZero66 a m)⟩, fun δ h x m => ?_⟩
  have hDerivNotMem : pderiv o χ ∉ P := fun m => hPderivNeZero (hEvalZero66 _ m)
  have h1 : ∀ j, δ (η j) ∈ O := fun j => by
    by_cases p : j = o
    · have e := derivation_aeval_eq_sum_pderiv3 δ η χ
      rw [z, map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ o), eq_comm, add_eq_zero_iff_eq_neg, ← eq_inv_mul_iff_mul_eq₀ (ne _ hDerivNotMem)] at e
      rw [p, e]
      exact mul_mem (hInvMem _ hDerivNotMem) (neg_mem (sum_mem fun j t => mul_mem (m1 _) (h j (Finset.ne_of_mem_erase t))))
    · exact h j p
  have h2 : ∀ a : MvPolynomial τ k, δ (aeval η a) ∈ O := fun a => by
    rw [derivation_aeval_eq_sum_pderiv3]
    exact sum_mem fun j _ => mul_mem (m1 _) (h1 j)
  obtain ⟨a, b, n, rfl⟩ := (hR _).1 m
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact mul_mem (pow_mem (hInvMem b n) 2) (sub_mem (mul_mem (m1 _) (h2 _)) (mul_mem (m1 _) (h2 _)))
end UniformPoints2.FieldDescent
