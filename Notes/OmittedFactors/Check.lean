import Notes.OmittedFactors.Proof
import P.Arithmetic.H.HomogeneousOmittedFactorDecomposition
import Mathlib.Tactic.ComputeDegree
import Lean

open Finset Polynomial ArithmeticCore.Gadget

namespace OmittedFactors

-- Project 01 · P.M10406 · lines 19–90 · adapted
theorem source : type_of% @exists_omitted_factor_decomposition := by
  intro K _ q e N θ v₀ hθ hN p hp
  exact decompose e N θ v₀ hθ (Nat.le_succ_of_le hN) p hp

/-- One degree below the source threshold, every admissible polynomial has exactly
one decomposition satisfying the coefficient bounds. -/
theorem boundary {K : Type} [Field K] {q : ℕ} (e N : ℕ) (θ : Fin q → K)
    (v₀ : Fin q) (hθ : Function.Injective θ) (hN : q * e = N + 1)
    (p : K[X]) (hp : p.natDegree ≤ N) :
    ∃! r : Fin q → K[X], (∀ v, (r v).natDegree ≤ N - (q - 1) * e) ∧
      p = ∑ v, r v * ∏ w ∈ univ.erase v, (X - C (θ w)) ^ e := by
  obtain ⟨r, hr, eq⟩ := decompose e N θ v₀ hθ hN.le p hp
  refine ⟨r, ⟨hr, eq⟩, ?_⟩
  rintro s ⟨hs, eq'⟩
  exact unique e N θ hθ hN s r hs hr (eq'.symm.trans eq)

/-- The two coefficients for nodes 0 and 1 and exponent 2 are both linear. -/
theorem cubic :
    (1 + X ^ 3 : ℚ[X]) = (2 * X + 1) * (X - 1) ^ 2 + (3 - X) * X ^ 2 ∧
    (2 * X + 1 : ℚ[X]).natDegree = 1 ∧ (3 - X : ℚ[X]).natDegree = 1 := by
  refine ⟨by ring, ?_, ?_⟩ <;> compute_degree!

/-- At N = 2 the coefficient bound forces constants, which cannot even give 1. -/
theorem tooSmall (a b : ℚ) :
    (1 : ℚ[X]) ≠ C a * (X - 1) ^ 2 + C b * X ^ 2 := by
  intro eq
  have h₀ := congrArg (eval (0 : ℚ)) eq
  have h₁ := congrArg (eval (1 : ℚ)) eq
  have h₂ := congrArg (eval (2 : ℚ)) eq
  norm_num at h₀ h₁ h₂
  linarith

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``exists_omitted_factor_decomposition, ``decompose, ``unique, ``source, ``boundary,
      ``cubic, ``tooSmall] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [(``source, [``decompose]), (``boundary, [``decompose, ``unique])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing {step} in {name}"
    if deps.contains ``exists_omitted_factor_decomposition then
      throwError "{name} uses the source proof"

end OmittedFactors
