/- Reading edition
Shows roots of bounded monic relations have bounded algebraic size, bounds Sylvester
entries and the discriminant resultant, and derives size bounds for the primitive element,
its powers and the original generators.
-/

module
public import P.Arithmetic.D.DiscriminantOfPrimitiveElementModel
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta

namespace ModelDiscriminant

section Bounded
variable {σ : Type}

theorem bounded_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem bounded_zero (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ g g 0 0).2.1

theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

theorem bounded_const4 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 m hm

theorem bounded_mul46 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) := (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem bounded_det {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem bounded_of_univariate_coeff_bound3 {g : ℕ} (R : MvPolynomial (Option σ) ℤ)
    (h : UnivariateCoefficientBound g (optionEquivLeft ℤ σ R)) : Bounded2 (2 * g + 1) R :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R h

theorem aeval_option_elim_eq_eval_two2 {K : Type} [CommRing K] (y : σ → K) (x : K) (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x y) R = (optionEquivLeft ℤ σ R).eval₂ (aeval (R := ℤ) y).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem alg_of_size_of_monic_root {K : Type} [CommRing K] {g : ℕ} (y : σ → K)
    (q : Polynomial (MvPolynomial σ ℤ)) (hq : q.Monic) (hb : UnivariateCoefficientBound g q) {x : K}
    (hx : q.eval₂ (aeval (R := ℤ) y).toRingHom x = 0) : AlgOfSize2 (2 * g + 1) y x :=
  ⟨(optionEquivLeft ℤ σ).symm q, by simpa using hq.ne_zero,
    bounded_of_univariate_coeff_bound3 _ (by simpa using hb), by rw [aeval_option_elim_eq_eval_two2, AlgEquiv.apply_symm_apply]; exact hx⟩

theorem alg_of_size_mono {K : Type} [CommRing K] {y : σ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : AlgOfSize2 a y x) : AlgOfSize2 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono h hb, he⟩

end Bounded

theorem sylvester_entry_cases {R : Type} [Semiring R] (f h : Polynomial R) (m n : ℕ) (i j : Fin (m + n)) :
    Polynomial.sylvester f h m n i j = 0 ∨ (∃ k, Polynomial.sylvester f h m n i j = f.coeff k) ∨
      ∃ k, Polynomial.sylvester f h m n i j = h.coeff k := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl

end ModelDiscriminant

open ModelDiscriminant

variable {E : IndependentParameterField} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ImportedModel
variable (M : ImportedModel g w)

theorem bounded_discriminant : Bounded2 (8 * g ^ 2) M.minimalResultant := by
  classical
  have hn : M.minimal.natDegree ≤ g := M.size.2.2.2.2.2.1.1
  have hc : ∀ k, Bounded2 g (M.minimal.coeff k) := M.size.2.2.2.2.2.1.2
  have hentry : ∀ i j, Bounded2 (2 * g) (Polynomial.sylvester M.minimal (Polynomial.derivative M.minimal)
      M.minimal.natDegree (M.minimal.natDegree - 1) i j) := by
    intro i j
    rcases sylvester_entry_cases M.minimal (Polynomial.derivative M.minimal) _ _ i j with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
    · exact bounded_zero _
    · exact bounded_mono (by omega) (hc k)
    · rw [Polynomial.coeff_derivative]
      by_cases hk : k + 1 ≤ M.minimal.natDegree
      · have hcast : ((k : MvPolynomial (Fin M.dim) ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by
          rw [map_natCast, Nat.cast_succ]
        rw [hcast, two_mul]
        refine bounded_mul46 (hc _) (bounded_const4 _ ?_)
        rw [Int.natAbs_natCast]
        exact (hk.trans hn).trans Nat.lt_two_pow_self.le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        exact bounded_zero _
  have hCard := bounded_det _ hentry
  rw [Fintype.card_fin] at hCard
  refine bounded_mono ?_ hCard
  calc (M.minimal.natDegree + (M.minimal.natDegree - 1)) * (2 * g + (M.minimal.natDegree + (M.minimal.natDegree - 1)))
      ≤ (2 * g) * (2 * g + 2 * g) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * g ^ 2 := by ring

theorem alg_of_size_prim : AlgOfSize2 (2 * g + 1) M.baseValues2 M.primValue :=
  alg_of_size_of_monic_root _ M.minimal M.minimal_monic M.size.2.2.2.2.2.1
    ((M.eval_mem_ker_iff M.minimal M.prim).mp ((M.minimal_dvd _).mpr dvd_rfl))

theorem alg_of_size_lead_mul (l : ι) : AlgOfSize2 (2 * g + 1) M.baseValues2 ((M.lead : E.K) * w l) := by
  refine alg_of_size_of_monic_root _ (M.eqn l) (M.monic2 l) (M.size.2.2.2.2.1 l).1 ?_
  have := (M.eval_mem_ker_iff (M.eqn l) _).mp (M.eqnEval l)
  simpa [nsmul_eq_mul] using this

variable (G : ℕ → ℕ)

theorem alg_of_size_prim_pow (hR : Size2.QuotientClosure G) {i : ℕ} (hi : i ≤ 2 * g + 1) :
    AlgOfSize2 (G (2 * g + 1)) M.baseValues2 (M.primValue ^ i) := by
  have hq : QuotOfSize2 (2 * g + 1) (fun _ : Unit => M.primValue) (M.primValue ^ i) := by
    refine ⟨X () ^ i, 1, bounded_mono (by simpa using hi) (bounded_pow (bounded_X ()) i), ?_, by simp,
      by simp only [map_one, one_mul, map_pow, aeval_X]⟩
    rw [← C_1]
    exact bounded_const4 1 Nat.one_le_two_pow
  exact (hR M.baseParameterField (2 * g + 1) Unit).1 (fun _ => M.primValue) _ (fun _ => M.alg_of_size_prim) hq

theorem alg_of_size_generator_over_base (hA : Size2.ArithmeticSizeBounds G) (hG : Good G) (l : ι) :
    AlgOfSize2 (G (G (G (2 * g + 1)))) M.baseValues2 (w l) := by
  have h1 := M.alg_of_size_lead_mul l
  have hlead : AlgOfSize2 (G (2 * g + 1)) M.baseValues2 ((M.lead : ℤ) : E.K) :=
    (hA M.baseParameterField (2 * g + 1) _ _ h1 h1).2.2.2.2.2 M.lead (by
      rw [Int.natAbs_natCast]; exact (M.size.2.1.trans (by omega)).trans Nat.lt_two_pow_self.le)
  have hinv := (hA M.baseParameterField (G (2 * g + 1)) _ _ hlead hlead).2.2.2.1
  have hLe := alg_of_size_mono ((hG.lowerTail _).le.trans (hG.lowerTail _).le) h1
  have hInvSpec := (hA M.baseParameterField (G (G (2 * g + 1))) _ _ hinv hLe).2.1
  have hLeadNe : ((M.lead : ℤ) : E.K) ≠ 0 := by exact_mod_cast M.lead_pos.ne'
  have heq : ((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l) = w l := by
    rw [Int.cast_natCast] at hLeadNe ⊢; rw [← mul_assoc, inv_mul_cancel₀ hLeadNe, one_mul]
  have h2 : AlgOfSize2 (G (G (G (2 * g + 1)))) M.baseValues2 (((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l)) :=
    hInvSpec
  rwa [heq] at h2

end ImportedModel
end ArithmeticCore.Specialization12
