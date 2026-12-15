/- Reading edition
Studies additive derivations, showing they vanish on algebraic elements, extend
coefficientwise to polynomial rings preserving homogeneity, and satisfy chain rules under
evaluation.
-/

import P.AdditionalResults.H.HomogeneousLiftsAndDescentDefinitions
import P.AdditionalResults.R.ResidueCongruenceAndIntegrality
import P.AdditionalResults.G.GaloisFixedAlgebraicElements
import P.AdditionalResults.H.HomogeneousMapsAndJacobianIteration
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 16

namespace SupplementaryConditions.ThetaHeights
open MvPolynomial IntermediateField Matrix BoundContext
noncomputable section

abbrev RelativeDerivation (A : Type) [CommRing A] := Derivation ℤ A A
variable {k ι τ Ω A : Type} [Field k] [Field Ω] [CommRing A]

theorem exists_graded_extension_with_bounds [CharZero Ω] (ρ : A →+* Ω) (δ : A →+ Ω) (hδ : ∀ a b, δ (a * b) = ρ a * δ b + ρ b * δ a)
    (h : ∀ a, ρ a = 0 → δ a = 0) : ∃ E : RelativeDerivation Ω, ∀ a, E (ρ a) = δ a := by
  obtain ⟨E, hE⟩ := C.exists_derivation_extension_of_injective (RingHom.kerLift ρ) (RingHom.kerLift_injective ρ)
    (QuotientAddGroup.lift (RingHom.ker ρ).toAddSubgroup δ h) (by rintro ⟨a⟩ ⟨b⟩; exact hδ a b)
  exact ⟨.mk' E.f.toIntLinearMap E.mul, fun a => hE (Ideal.Quotient.mk _ a)⟩
theorem derivation_zero_of_algebraic [CharZero Ω] {F : Type} [Field F] [Algebra F Ω] (E : RelativeDerivation Ω) (h : ∀ c, E (algebraMap F Ω c) = 0) {a : Ω}
    (ha : IsAlgebraic F a) : E a = 0 := by
  haveI := RingHom.charZero (algebraMap F Ω)
  let E' : Derivation F Ω Ω := .mk' ⟨⟨E, map_add E⟩, fun c x => by simp [Algebra.smul_def, h]⟩ E.leibniz
  have := E'.map_aeval (minpoly F a) a
  rw [minpoly.aeval, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left
    ((minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F a))
theorem derivation_eq_zero_of_isAlgebraic10 [CharZero Ω] [Algebra k Ω] (E : RelativeDerivation Ω) (h : ∀ c, E (algebraMap k Ω c) = 0) {s : Set Ω} (hs : ∀ a ∈ s, E a = 0)
    {a : Ω} (ha : IsAlgebraic (adjoin k s) a) : E a = 0 := derivation_zero_of_algebraic E (fun ⟨c, hc⟩ => by
  show E c = 0
  induction hc using adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap x => exact h x
  | add x y _ _ a b => simp [a, b]
  | inv x _ a => simp [Derivation.leibniz_inv, a]
  | mul x y _ _ a b => simp [a, b]) ha
def Corresponds (k₀ : Subfield k) (D : RelativeDerivation k) : Prop := ∀ c ∈ k₀, D c = 0
theorem IsRelAlgClosed2.mem_hom_iff_intertwines [CharZero k] {k₀ : Subfield k} (h : IsRelAlgClosed2 k₀) {c : k} (hc : ∀ D, Corresponds k₀ D → D c = 0) : c ∈ k₀ :=
  h c (by_contra fun n => by
    obtain ⟨D, hD⟩ := exists_graded_extension_with_bounds (Polynomial.aeval (R := k₀) c).toRingHom ((Polynomial.aeval c).toLinearMap.comp
      Polynomial.derivative).toAddMonoidHom (fun a b => by simp; ring) fun a e => by simp [transcendental_iff.1 n a e]
    have := hD Polynomial.X
    simp [hc D fun a ha => show D (algebraMap k₀ k ⟨a, ha⟩) = 0 by simpa using hD (Polynomial.C ⟨a, ha⟩)] at this)
theorem exists_coeffwise_derivation (D : RelativeDerivation k) (τ : Type) : ∃ E : RelativeDerivation (MvPolynomial τ k), ∀ P α, (E P).coeff α = D (P.coeff α) := by
  classical
  have c : ∀ (P : MvPolynomial τ k) α, (∑ β ∈ P.support, monomial β (D (P.coeff β))).coeff α = D (P.coeff α) := fun P α => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  let f : MvPolynomial τ k →+ MvPolynomial τ k := AddMonoidHom.mk' (fun P => ∑ β ∈ P.support, monomial β (D (P.coeff β)))
    fun a b => MvPolynomial.ext _ _ fun α => by rw [c, MvPolynomial.coeff_add, MvPolynomial.coeff_add, c, c, map_add]
  have c' : ∀ P α, (f P).coeff α = D (P.coeff α) := c
  refine ⟨.mk' f.toIntLinearMap fun a b => MvPolynomial.ext _ _ fun α => ?_, c⟩
  show (f (a * b)).coeff α = (a * f b + b * f a).coeff α
  simp only [mul_comm b, MvPolynomial.coeff_add, coeff_mul, c', map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib,
    mul_comm (D _)]
def lexKey (D : RelativeDerivation k) : RelativeDerivation (MvPolynomial τ k) := (exists_coeffwise_derivation D τ).choose
variable (D : RelativeDerivation k)
theorem coeff_coeffDerivation (P : MvPolynomial τ k) (α) : (lexKey D P).coeff α = D (P.coeff α) := (exists_coeffwise_derivation D τ).choose_spec P α
theorem coeffDerivation_C (c : k) : lexKey D (C c : MvPolynomial τ k) = C (D c) := by
  classical
  ext α; simp only [coeff_coeffDerivation, coeff_C]; split_ifs <;> simp
theorem coeffDerivation_X (i : τ) : lexKey D (X i : MvPolynomial τ k) = 0 := by
  classical
  ext α; simp only [coeff_coeffDerivation, coeff_X]; split_ifs <;> simp
theorem support_coeffDerivation_subset (P : MvPolynomial τ k) : (lexKey D P).support ⊆ P.support := fun α h =>
  mem_support_iff.2 fun e => mem_support_iff.1 h (by rw [coeff_coeffDerivation, e, map_zero])
theorem coeffDerivation_isHomogeneous {P : MvPolynomial τ k} {n : ℕ} (h : P.IsHomogeneous n) : (lexKey D P).IsHomogeneous n := fun _ e =>
  h (mem_support_iff.1 (support_coeffDerivation_subset D P (mem_support_iff.2 e)))
variable {D} [Algebra k A] {E : RelativeDerivation A}
theorem derivation_aeval_of_vanishing (h : ∀ c, E (algebraMap k A c) = algebraMap k A (D c)) {y : τ → A} (hy : ∀ i, E (y i) = 0)
    (P : MvPolynomial τ k) : E (aeval y P) = aeval y (lexKey D P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [coeffDerivation_C, h]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, hy, coeffDerivation_X]
theorem chain_of_normal [Fintype ι] (h : ∀ c, E (algebraMap k A c) = algebraMap k A (D c)) (y : ι → A) (P : MvPolynomial ι k) :
    E (aeval y P) = aeval y (lexKey D P) + ∑ l, aeval y (pderiv l P) * E (y l) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [coeffDerivation_C, h]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, coeffDerivation_X, smul_eq_mul, map_add, pderiv_X, Pi.single_apply, add_mul,
      Finset.sum_add_distrib, mul_ite, apply_ite (aeval y), ite_mul, mul_zero, map_zero, zero_mul, mul_one, map_one,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum]
    ring
theorem SpecializationProperty.ext [CharZero Ω] [Algebra k Ω] {k₀ : Subfield k} {w : τ → Ω} (h : SpecializationProperty k₀ w) (hD : Corresponds k₀ D) :
    ∃ E : RelativeDerivation Ω, (∀ c, E (algebraMap k Ω c) = algebraMap k Ω (D c)) ∧ ∀ i, E (w i) = 0 := by
  obtain ⟨E, hE⟩ := exists_graded_extension_with_bounds (aeval (R := k) w).toRingHom ((aeval (R := k) w).toRingHom.toAddMonoidHom.comp
    (lexKey D).toLinearMap.toAddMonoidHom) (fun a b => by simp) fun P e => by_contra fun n => by
      obtain ⟨a, a1, a2, a3⟩ := h P _ e n
      exact a3 ((derivation_aeval_of_vanishing (E := D) (fun _ => rfl) (fun i => hD _ (a1 i)) P).symm.trans ((congrArg D a2).trans (map_zero D)))
  exact ⟨E, fun c => by simpa [coeffDerivation_C] using hE (C c), fun i => by simpa [coeffDerivation_X] using hE (X i)⟩
omit [Algebra k A] in
theorem map_derivation_eq_zero_of_pow_mul {I : Set A} (hI : ∀ a ∈ I, E a ∈ I) (π : A →+* Ω) [CharZero Ω] (h0 : ∀ a ∈ I, π a = 0) {l : A} (hl : π l = 0)
    (m : ℕ) : ∀ s, l ^ m * s ∈ I → π s ≠ 0 → π (E l) = 0 := by
  induction m with
  | zero => exact fun s h n => (n (h0 s (by simpa using h))).elim
  | succ m ih =>
    refine fun s h n => by_contra fun n' => n' (ih ((m + 1 : ℕ) * E l * s + l * E s) ?_ ?_)
    · convert hI _ h using 1
      simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]; ring
    · simp only [map_add, map_mul, hl, zero_mul, add_zero, map_natCast]
      exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 m.succ_ne_zero) n') n

end
end SupplementaryConditions.ThetaHeights
