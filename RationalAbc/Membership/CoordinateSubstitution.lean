import Mathlib.Algebra.MvPolynomial.CommRing
import RationalAbc.Membership.Evaluation

/-!
# Coordinate substitution lifting the three-variable Witt parameterization

Fix a factor e of the v-th term. Use that factor as the middle coordinate
and put the other factors into the last coordinate. Multiplying the middle
coordinate to the power e + 1 by the last recovers the whole product.
The map induced on Witt polynomials must also respect the degree bound
and recover both base variables after adding the relation.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.Membership

-- Project 11 · P.M77618 · lines 13–90
-- The first coordinate is base variable 0 for v = 1 and base variable 1 otherwise.
-- The middle coordinate is the base of the chosen power. The last multiplies
-- the remainder by the other powered factors.
private def substPoly (r : ℕ) (v : Fin 3) (e : Fin r) : Fin 3 → MvPolynomial (VariableIndex r) ℤ :=
  ![X (.inl (if v = 1 then 0 else 1)), X (.inr (.inr (v, e))),
    X (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)]

-- Bound the total degree of each substitution polynomial by r^2 + 1 by summing the
-- exponents of the remaining power factors.
private theorem totalDegree_substPoly_le (r : ℕ) (v : Fin 3) (e : Fin r) (l : Fin 3) :
    (substPoly r v e l).totalDegree ≤ r ^ 2 + 1 := by
  have hX : ∀ x : VariableIndex r, (X x : MvPolynomial (VariableIndex r) ℤ).totalDegree ≤ r ^ 2 + 1
      := fun x => by
    rw [totalDegree_X]; omega
  have h2 : ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ r ^ 2 := by
    calc ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ ∑ idx : Fin r, r := Finset.sum_le_sum fun e' _ => e'.2
      _ = r ^ 2 := by simp [sq]
  fin_cases l
  · exact hX _
  · exact hX _
  · show (X _ * ∏ e' ∈ Finset.univ.erase e, _).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h1 : (∏ e' ∈ Finset.univ.erase e,
        (X (.inr (.inr (v, e'))) : MvPolynomial (VariableIndex r) ℤ) ^ ((e' : ℕ) + 1)).totalDegree ≤
          ∑ e' : Fin r, ((e' : ℕ) + 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => (totalDegree_X_pow _ _).le).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega

-- Construct the coordinate-substitution homomorphism by evaluating the three-
-- variable Witt-coordinate ring at the Witt vectors obtained from the substitution
-- polynomials.
theorem coordinate_substitution : FactorSubstitution := by
  intro p _ K _ r m v e
  set U := wittVariables p (fun _ : VariableIndex r => m + 1) K
  set z : WittFamily p (Fin 3) (WittCoordinatePolynomial K fun _ : VariableIndex r => m + 1) := fun l => aeval U
      (substPoly r v e l) with hz
  refine ⟨evalWitt K _ z, ?_, ?_, ?_⟩
  -- Verify that the homomorphism maps the zeroth Witt coordinate of the middle
  -- variable directly to the base of the chosen power.
  · rw [evalWitt_X]
    simp [hz, substPoly, U, wittVariables, vanishingCoord]
  -- Transfer the polynomial degree bound through the Witt-degree filtration to show
  -- that the homomorphism scales total degrees by at most r^2 + 1.
  · intro γ Q _ hQ
    have hzI : ∀ l, DegreeBound (digitFiltration p (fun _ : VariableIndex r => m + 1) K (m + 1) Finset.univ)
        ((r ^ 2 + 1 : ℕ) : ℤ) m (z l) := by
      intro l
      have hu : ∀ i, DegreeBound (digitFiltration p (fun _ : VariableIndex r => m + 1) K
          (m + 1) Finset.univ) 1 m (U i) :=
        -- At constant depth the generic vector has weight one.
        fun i => (variableWeight Finset.univ i m).congr (by simp)
      have h := weight_of_totalDegree filtration_mono zero_le_one hu
          (totalDegree_substPoly_le r v e l)
      simpa using h
    have := weight_of_substitution (fun _ => le_rfl) hzI hQ
    push_cast at this
    exact this
  -- Reduce the compatibility identity on the two-variable subring to matching
  -- truncations of the target Witt vectors at depth m + 1.
  · intro P
    refine DFunLike.congr_fun (evalWitt_congr fun i => ?_) P
    have hMapTrunc : ∀ l : Fin 3, WittVector.truncate (m + 1)
        (WittVector.map (evalWitt K (constantDepth 3 (m + 1)) z : WittCoordinatePolynomial K (constantDepth 3 (m + 1)) →+* _)
            (wittVariables p (constantDepth 3 (m + 1)) K l)) =
          WittVector.truncate (m + 1) (z l) := fun l => truncate_eval_variables (K := K)
              (dep := constantDepth 3 (m + 1)) z l
    -- Reassemble the erased factor into the full product to express the factorization
    -- relation in terms of the substituted Witt vectors z_1 and z_2.
    have hR : aeval U ((X (.inr (.inl v)) : MvPolynomial (VariableIndex r) ℤ) *
        ∏ e' : Fin r, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) =
        z 1 ^ ((e : ℕ) + 1) * z 2 := by
      rw [show z 1 = aeval U (X (.inr (.inr (v, e)))) from rfl,
        show z 2 = aeval U ((X (.inr (.inl v)) : MvPolynomial (VariableIndex r) ℤ) *
          ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) from rfl,
        ← map_pow, ← map_mul, ← Finset.mul_prod_erase Finset.univ
          (fun e' : Fin r => (X (.inr (.inr (v, e'))) : MvPolynomial (VariableIndex r) ℤ) ^
              ((e' : ℕ) + 1))
          (Finset.mem_univ e)]
      congr 1
      ring
    have hrel : WittVector.truncate (m + 1) (wittRelations p K r m v) =
        WittVector.truncate (m + 1) (aeval U (tripleForm r v)) -
          WittVector.truncate (m + 1) (z 1) ^ ((e : ℕ) + 1) * WittVector.truncate
              (m + 1) (z 2) := by
      rw [← map_pow, ← map_mul, ← map_sub, ← hR, ← map_sub]
      rfl
    have h0 : z 0 = U (.inl (if v = 1 then 0 else 1)) := by
      simp [hz, substPoly]
    show WittVector.truncate (m + 1) (U (.inl i)) = WittVector.truncate (m + 1) _
    -- Check all cases of the linear form index v and base variable index i to confirm
    -- that adding the factorization relation recovers both base Witt vectors.
    simp only [Pi.add_apply, mapFamily, vanishingPoint]
    fin_cases v <;> fin_cases i <;> simp [substitutionTuple] <;> simp only
        [hMapTrunc, h0] <;> simp_all [tripleForm]

end RationalAbcReading.Membership
