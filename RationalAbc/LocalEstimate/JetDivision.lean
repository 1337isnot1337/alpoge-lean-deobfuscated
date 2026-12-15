import RationalAbc.LocalEstimate.JetSaturation

/-!
# Dividing the monomial shifts by a query parameter

This is an alternative argument for the affine case of P.M49581
lines 154–171. Each shift Xⁱ gives scalar remainder sⁱ modulo X − s.
The sum of these scalars times the original generators is a short
vector polynomial. The quotients use shifts shorter by one.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial TensorProduct RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

open JetSteps
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {N : Finset (OnePoint K)} {z : OnePoint K → LatticeFiltration (M.Sub Unit)}
  {R e f : ℕ}

/-- View a coefficient space inside the rational function tensor product. -/
def polynomials {e : ℕ} (A : M.Sub (Fin e)) : Submodule K (RatFunc K ⊗[K] M.W) :=
  A.1.map (vectorPolynomial K e)

theorem mem_polynomials {A : M.Sub (Fin e)} {x : Fin e → M.W} :
    vectorPolynomial K e x ∈ polynomials A ↔ x ∈ A.1 := by
  refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, h⟩
  rwa [← vectorPolynomial_injective K _ h]

theorem polynomial_multiply {A : M.Sub (Fin e)} {B : M.Sub (Fin f)}
    {q : K[X]} (bound : e + q.natDegree ≤ f) (closed : A.map (multiply q e f) ≤ B)
    {w} (h : w ∈ polynomials A) : embedPolynomial q • w ∈ polynomials B := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨_, closed ⟨x, hx, rfl⟩, vectorPolynomial_multiply bound x⟩

theorem span_induction (le : e ≤ f) (T : Submodule K (RatFunc K ⊗[K] M.W))
    (step : ∀ (i : ℕ), e + i ≤ f → ∀ w,
      w ∈ polynomials (constraints N id R ⊥ (fun a => (z a).step) e) →
        embedPolynomial (X ^ i : K[X]) • w ∈ T) :
    polynomials (JetSteps.span N id R ⊥ (fun a => (z a).step) e f) ≤ T := by
  rw [polynomials, Submodule.map_le_iff_le_comap, JetSteps.span, Sub.pow_bot, sup_bot_eq,
    ← Finset.sup_univ_eq_iSup, Sub.val_finset_sup]
  refine Finset.sup_le fun i _ => ?_
  rintro _ ⟨x, hx, rfl⟩
  have hi : e + (i : ℕ) ≤ f := by have := i.2; omega
  rw [Submodule.mem_comap, vectorPolynomial_multiply (by rwa [natDegree_X_pow])]
  exact step i hi _ (mem_polynomials.2 hx)

/-- Division of a shifted vector polynomial with a remainder in the
original short space. The remainder may itself be nonconstant. -/
theorem divide_shifts (s : K) (le : e ≤ f) {w}
    (h : w ∈ polynomials (JetSteps.span N id R ⊥ (fun a => (z a).step) e (f + 1))) :
    ∃ u ∈ polynomials (constraints N id R ⊥ (fun a => (z a).step) e),
      ∃ v ∈ polynomials (JetSteps.span N id R ⊥ (fun a => (z a).step) e f),
        w = u + parameter s • v := by
  let A := polynomials (constraints N id R ⊥ (fun a => (z a).step) e)
  let B := polynomials (JetSteps.span N id R ⊥ (fun a => (z a).step) e f)
  let L : (RatFunc K ⊗[K] M.W) →ₗ[K] (RatFunc K ⊗[K] M.W) := parameter s • LinearMap.id
  have incl : polynomials (JetSteps.span N id R ⊥ (fun a => (z a).step) e (f + 1)) ≤
      A ⊔ B.map L := by
    refine span_induction (le.trans f.le_succ) _ ?_
    intro i bound v hv
    obtain ⟨q, eq⟩ := X_sub_C_dvd_sub_C_eval (a := s) (p := X ^ i)
    have deg : e + q.natDegree ≤ f := by
      by_cases hq : q = 0
      · simpa [hq] using le
      have hdeg := natDegree_sub_le (X ^ i : K[X]) (C ((X ^ i : K[X]).eval s))
      rw [eq, natDegree_mul (X_sub_C_ne_zero _) hq, natDegree_X_sub_C, natDegree_C, natDegree_X_pow] at hdeg
      omega
    refine Submodule.mem_sup.2 ⟨_, A.smul_mem ((X ^ i : K[X]).eval s) hv, _,
      ⟨_, polynomial_multiply deg (polynomial_of_monomials shift_mem deg) hv, rfl⟩, ?_⟩
    change _ + parameter s • (embedPolynomial q • v) = _
    have diff := congrArg (embedPolynomial (K := K)) eq
    rw [map_sub, map_mul, embed_parameter, RatFunc.algebraMap_C] at diff
    rw [smul_smul, ← diff, sub_smul]
    have sc (a : K) : RatFunc.C a • v = a • v := algebraMap_smul (RatFunc K) a v
    rw [sc, add_comm, sub_add_cancel]
  obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, eq⟩ := Submodule.mem_sup.1 (incl h)
  exact ⟨u, hu, v, hv, eq.symm⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
