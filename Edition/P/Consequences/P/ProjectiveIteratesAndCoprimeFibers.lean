/- Reading edition
Shows that projective iterates preserve nonzero vectors and scale homogeneously, then
proves coprimality of dehomogenized preimage forms and iterated denominators.
-/

module
public import P.Consequences.P.ProjectiveDynamicsAndPrimitiveDivisors

@[expose] public section

noncomputable section

namespace ArithmeticResults

open MvPolynomial ProjectiveDynamics

def squarePlusOneDynamics : ProjectiveDynamics ℚ 2 where
  form := ![X 0 ^ 2 + X 1 ^ 2, X 1 ^ 2]
  homogeneous := by
    intro e
    fin_cases e
    · exact (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)
    · exact isHomogeneous_X_pow 1 2
  onlyTrivialZero := by
    intro x h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    funext e
    fin_cases e
    · simpa [h1] using h0
    · simpa using h1

variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveDynamics F d)

theorem aeval_iterate_forms (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    (fun e => aeval x (f.iterateForms i e)) = f.applyOverClosure^[i] x := by
  induction i with
  | zero => funext e; simp [iterateForms]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext e
    simp only [iterateForms, applyOverClosure, aeval_bind₁]

theorem iterate_apply_over_closure_ne_zero (i : ℕ) {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    f.applyOverClosure^[i] x ≠ 0 := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact fun h => ih (f.onlyTrivialZero _ fun e => congrFun h e)

theorem iterate_forms_isHomogeneous (i : ℕ) (e : Fin 2) : (f.iterateForms i e).IsHomogeneous (d ^ i) := by
  induction i generalizing e with
  | zero => simpa [iterateForms] using isHomogeneous_X F e
  | succ i ih =>
    have := (f.homogeneous e).aeval (f.iterateForms i) ih
    simpa [iterateForms, pow_succ, aeval_eq_bind₁] using this

theorem aeval_dehomogenize_one2 {A : Type*} [CommRing A] [Algebra F A] (G : MvPolynomial (Fin 2) F) (a : A) :
    Polynomial.aeval a (dehomogenize4 G) = aeval ![a, 1] G := by
  have h : (fun e => Polynomial.aeval a ((![Polynomial.X, 1] : Fin 2 → Polynomial F) e)) =
      ![a, 1] := by
    ext e; fin_cases e <;> simp
  rw [dehomogenize4, ← AlgHom.comp_apply, comp_aeval, h]

theorem eval_dehomogenize_one (G : MvPolynomial (Fin 2) F) (a : F) : (dehomogenize4 G).eval a = eval ![a, 1] G := by
  rw [← Polynomial.coe_aeval_eq_eval, aeval_dehomogenize_one2]
  rfl

theorem eval_smul_of_is_homogeneous5 {K : Type*} [CommRing K] {G : MvPolynomial (Fin 2) K} {m : ℕ}
    (hG : G.IsHomogeneous m) (c : K) (x : Fin 2 → K) : eval (c • x) G = c ^ m * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s 0 + s 1 = m := by
    have := hG (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, ← hs', pow_add]
  ring

namespace ProjectiveDynamics

theorem apply_ne_zero {x : Fin 2 → F} (hx : x ≠ 0) : f.apply x ≠ 0 := by
  intro h
  have h0 := f.onlyTrivialZero (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [MvPolynomial.aeval_algebraMap_apply]
    simpa [apply] using congrArg (algebraMap F (AlgebraicClosure F)) (congrFun h e)
  exact hx (funext fun e => (algebraMap F (AlgebraicClosure F)).injective (by
    simpa using congrFun h0 e))

theorem iterate_apply_ne_zero {x : Fin 2 → F} (hx : x ≠ 0) (k : ℕ) : f.apply^[k] x ≠ 0 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact f.apply_ne_zero ih

theorem iterate_apply_smul (c : F) (x : Fin 2 → F) (k : ℕ) :
    f.apply^[k] (c • x) = c ^ d ^ k • f.apply^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext e
    simp only [apply, Pi.smul_apply, smul_eq_mul, eval_smul_of_is_homogeneous5 (f.homogeneous e),
      pow_succ, pow_mul]

end ProjectiveDynamics

theorem isCoprime_preimage_denominator (β : F) (i : ℕ) :
    IsCoprime (dehomogenize4 (f.preimageForm β i)) (dehomogenize4 (f.iterateForms i 1)) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
    (K := AlgebraicClosure F) _ _ _).2 ?_
  intro a
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  rw [aeval_dehomogenize_one2] at h0 h1
  have hNonzero : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  apply iterate_apply_over_closure_ne_zero f i hNonzero
  rw [← aeval_iterate_forms]
  funext e
  fin_cases e
  · simpa [preimageForm, h1] using h0
  · simpa using h1

end ArithmeticResults
