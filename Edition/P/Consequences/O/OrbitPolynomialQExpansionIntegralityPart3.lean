/- Reading edition
Deduces integrality of the orbit polynomial's q-expansion coefficients from a membership
hypothesis using the q-expansion subring closure properties.
-/

module
public import P.Consequences.Q.QExpansionsWithSubringCoefficientsPart2
public import P.Consequences.M.ModularPermutationProductInvariancePart3
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups
theorem orbit_polynomial_integral (h : QExpansionPolynomialInJ) : orbitPolynomialIntegral := by
  intro A ι _ _ n N f hn hExp hinv
  classical
  let S := qExpansionSubring A hn
  have hMapLe2 : ∀ a, f a ∈ S := fun a => by
    obtain ⟨β, hβ, he⟩ := hExp a
    exact hasSubringQExpansion_of_expansion hβ he
  let E := Finset.univ.filter fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a
  let Q : MvPolynomial (Option ι) S := ∏ e ∈ E, (MvPolynomial.X none -
    ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (⟨f (e a), hMapLe2 (e a)⟩ : S))
  let ev : ℍ → (S →+* ℂ) := fun τ => (Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp S.subtype
  have hQ : ∀ τ, MvPolynomial.map (ev τ) Q = ∏ e ∈ E, (MvPolynomial.X none -
      ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) := by
    intro τ
    simp only [Q, map_prod, map_sub, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    rfl
  have hcoeff : ∀ m τ, ((Q.coeff m : S) : ℍ → ℂ) τ = (MvPolynomial.map (ev τ) Q).coeff m := by
    intro m τ
    rw [MvPolynomial.coeff_map]
    rfl
  have hInvCont : ∀ m (g : SL(2, ℤ)) τ, ((Q.coeff m : S) : ℍ → ℂ) (g • τ) =
      ((Q.coeff m : S) : ℍ → ℂ) τ := by
    intro m g τ
    rw [hcoeff, hcoeff, hQ, hQ]
    exact congrArg (fun R => R.coeff m) (modular_permutation_product_invariant f hinv g τ)
  have hP : ∀ m, ∃ P : Polynomial A, ∀ τ,
      ((Q.coeff m : S) : ℍ → ℂ) τ = Polynomial.eval₂ A.subtype (modularJ τ) P := by
    intro m
    obtain ⟨K, β, hβ, hs⟩ := (Q.coeff m).2
    obtain ⟨P, -, -, hPWeight⟩ := h A ⊤ n K (fun k => ⟨β k, hβ k⟩) _ hn (hInvCont m)
      (fun _ => Submodule.mem_top) hs
    exact ⟨P, fun τ => (hPWeight τ).trans (Polynomial.aeval_def _ _)⟩
  choose P hP using hP
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m (P m), fun τ => ?_⟩
  rw [← hQ τ]
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hm
  · exact hP m τ
  · rw [not_not] at hm
    rw [hm, map_zero, map_zero]

end ArithmeticResults
