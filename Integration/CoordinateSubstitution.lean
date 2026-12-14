import P.M46214
import P.M81211
import P.M04901
import P.M44118

/-!
# Coordinate substitution lifting the three-variable Witt parameterization

Fix a factor e of the v-th term. Use that factor as the middle coordinate
and put the other factors into the last coordinate. Multiplying the middle
coordinate to the power e + 1 by the last recovers the whole product.
The map induced on Witt polynomials must also respect the degree bound
and recover both base variables after adding the relation.
-/

open MvPolynomial
open w357961.w560388.w846893
noncomputable section
open w439130

namespace RationalAbcReading.Original

open w439130.w564828 renaming
  w937576 → FactorVar,
  w596553 → CoordinateSubstitutionSpec,
  w601466 → relationWittTuple,
  v489398 → abcLinearForm
open w357961.w560388.w846893 renaming
  w317477 → genericWitt,
  w300491 → WittTuple,
  v129527 → WittPoly,
  w695311 → ev_X,
  v514491 → parameterCoord,
  w100584 → wittDegreeFiltration,
  w278581 → genericWitt_degreeBound,
  w480998 → ev_eq_of_truncate_eq,
  w158898 → constDepth,
  w920867 → truncate_map_ev_genericWitt,
  w296434 → localJetTuple
open w548559 renaming
  w265716 → HasWittDegreeBound
open w357961.w560388.w846893.w600693 renaming
  w724631 → hasWittDegreeBound_aeval
open w357961.w560388.w846893.w270500 renaming
  w435199 → ev_mem_degreeSubmodule,
  w994173 → wittFiltration_mono
open w357961.w560388.w846893.w300491 renaming
  map → mapWittTuple
open w357961.w560388 renaming
  sig → localParametrization

-- Project 11 · P.M77618 · lines 13–90
-- Define the three substitution polynomials sending the local coordinates to the
-- complementary base variable, the chosen power factor, and the product of the
-- remaining factors.
private def substPoly (r : ℕ) (v : Fin 3) (e : Fin r) : Fin 3 → MvPolynomial (FactorVar r) ℤ :=
  ![X (.inl (if v = 1 then 0 else 1)), X (.inr (.inr (v, e))),
    X (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)]

-- Bound the total degree of each substitution polynomial by r^2 + 1 by summing the
-- exponents of the remaining power factors.
private theorem totalDegree_substPoly_le (r : ℕ) (v : Fin 3) (e : Fin r) (l : Fin 3) :
    (substPoly r v e l).totalDegree ≤ r ^ 2 + 1 := by
  have hX : ∀ x : FactorVar r, (X x : MvPolynomial (FactorVar r) ℤ).totalDegree ≤ r ^ 2 + 1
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
        (X (.inr (.inr (v, e'))) : MvPolynomial (FactorVar r) ℤ) ^ ((e' : ℕ) + 1)).totalDegree ≤
          ∑ e' : Fin r, ((e' : ℕ) + 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => (totalDegree_X_pow _ _).le).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega

-- Construct the coordinate-substitution homomorphism by evaluating the three-
-- variable Witt-coordinate ring at the Witt vectors obtained from the substitution
-- polynomials.
theorem coordinate_substitution : CoordinateSubstitutionSpec := by
  intro p _ K _ r m v e
  set U := genericWitt p (fun _ : FactorVar r => m + 1) K
  set z : WittTuple p (Fin 3) (WittPoly K fun _ : FactorVar r => m + 1) := fun l => aeval U
      (substPoly r v e l) with hz
  refine ⟨ev K _ z, ?_, ?_, ?_⟩
  -- Verify that the homomorphism maps the zeroth Witt coordinate of the middle
  -- variable directly to the chosen power-factor coordinate.
  · rw [ev_X]
    simp [hz, substPoly, U, genericWitt, parameterCoord]
  -- Transfer the polynomial degree bound through the Witt-degree filtration to show
  -- that the homomorphism scales total degrees by at most r^2 + 1.
  · intro γ Q _ hQ
    have hzI : ∀ l, HasWittDegreeBound (wittDegreeFiltration p (fun _ : FactorVar r => m + 1) K (m + 1) Finset.univ)
        ((r ^ 2 + 1 : ℕ) : ℤ) m (z l) := by
      intro l
      have hu : ∀ i, HasWittDegreeBound (wittDegreeFiltration p (fun _ : FactorVar r => m + 1) K
          (m + 1) Finset.univ) 1 m (U i) :=
        -- The upstream method v712382 rewrites the filtration index along an equality.
        fun i => (genericWitt_degreeBound Finset.univ i m).v712382 (by simp)
      have h := hasWittDegreeBound_aeval wittFiltration_mono zero_le_one hu
          (totalDegree_substPoly_le r v e l)
      simpa using h
    have := ev_mem_degreeSubmodule (fun _ => le_rfl) hzI hQ
    push_cast at this
    exact this
  -- Reduce the compatibility identity on the two-variable subring to matching
  -- truncations of the target Witt vectors at depth m + 1.
  · intro P
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) P
    have hMapTrunc : ∀ l : Fin 3, WittVector.truncate (m + 1)
        (WittVector.map (ev K (constDepth 3 (m + 1)) z : WittPoly K (constDepth 3 (m + 1)) →+* _)
            (genericWitt p (constDepth 3 (m + 1)) K l)) =
          WittVector.truncate (m + 1) (z l) := fun l => truncate_map_ev_genericWitt (K := K)
              (dep := constDepth 3 (m + 1)) z l
    -- Reassemble the erased factor into the full product to express the factorization
    -- relation in terms of the substituted Witt vectors z_1 and z_2.
    have hR : aeval U ((X (.inr (.inl v)) : MvPolynomial (FactorVar r) ℤ) *
        ∏ e' : Fin r, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) =
        z 1 ^ ((e : ℕ) + 1) * z 2 := by
      rw [show z 1 = aeval U (X (.inr (.inr (v, e)))) from rfl,
        show z 2 = aeval U ((X (.inr (.inl v)) : MvPolynomial (FactorVar r) ℤ) *
          ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) from rfl,
        ← map_pow, ← map_mul, ← Finset.mul_prod_erase Finset.univ
          (fun e' : Fin r => (X (.inr (.inr (v, e'))) : MvPolynomial (FactorVar r) ℤ) ^
              ((e' : ℕ) + 1))
          (Finset.mem_univ e)]
      congr 1
      ring
    have hrel : WittVector.truncate (m + 1) (relationWittTuple p K r m v) =
        WittVector.truncate (m + 1) (aeval U (abcLinearForm r v)) -
          WittVector.truncate (m + 1) (z 1) ^ ((e : ℕ) + 1) * WittVector.truncate
              (m + 1) (z 2) := by
      rw [← map_pow, ← map_mul, ← map_sub, ← hR, ← map_sub]
      rfl
    have h0 : z 0 = U (.inl (if v = 1 then 0 else 1)) := by
      simp [hz, substPoly]
    show WittVector.truncate (m + 1) (U (.inl i)) = WittVector.truncate (m + 1) _
    -- Check all cases of the linear form index v and base variable index i to confirm
    -- that adding the factorization relation recovers both base Witt vectors.
    simp only [Pi.add_apply, mapWittTuple, localJetTuple]
    fin_cases v <;> fin_cases i <;> simp [localParametrization] <;> simp only
        [hMapTrunc, h0] <;> simp_all [abcLinearForm]

end RationalAbcReading.Original

end
