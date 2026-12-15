/- Reading edition
Uses linear independence of powers of a transcendental element and the pole divisor
formula to bound dimensions of Riemann–Roch spaces attached to multiples of pole divisors.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem poleDivisor_apply_of_ne_zero (hDataZ : orderFiniteSupport) {y : F} (hy : y ≠ 0) (P : Place5 k F) :
    poleDivisor2 k y P = max 0 (-(P.order3 y)) := by
  unfold poleDivisor2
  refine Divisor2.assemble_apply _ ((hDataZ k F y hy).subset fun Q hQ => ?_) P
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hQ ⊢
  intro h
  apply hQ
  rw [h]
  simp

omit [IsCurveFunctionField k F] in
private theorem linear_independent_powers_of_transcendental {x : F} (hx : Transcendental k x) :
    LinearIndependent k fun j : ℕ => x ^ j := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  simpa [Polynomial.coe_basisMonomials, Function.comp_def] using h

theorem pole_space_dimension_bound : PolePowerSectionsStep := by
  intro hN hI hF hS hM _ _ _ hDataZ _ k F _ _ _ _ x hx
  obtain ⟨hNBound, hfin⟩ := hN k F x hx
  have := hfin
  have hx0 : x ≠ 0 := by simpa using hx 0
  let u := Module.finBasis (IntermediateField.adjoin k {x}) F
  have hu0 : ∀ i, (u i : F) ≠ 0 := fun i => u.ne_zero i
  let C : Divisor2 k F := ∑ i, poleDivisor2 k (u i : F)
  have hCoeff : ∀ (P : Place5 k F) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      max 0 (-(P.order3 (u i))) ≤ C P := by
    intro P i
    rw [← poleDivisor_apply_of_ne_zero hDataZ (hu0 i) P]
    simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.single_le_sum (f := fun i => poleDivisor2 k (u i : F) P) (fun i' _ => ?_)
      (Finset.mem_univ i)
    rw [poleDivisor_apply_of_ne_zero hDataZ (hu0 i') P]
    exact le_max_left _ _
  have hCNonneg : 0 ≤ C := by
    intro P
    by_cases hn : Module.finrank (IntermediateField.adjoin k {x}) F = 0
    · simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply]
      exact Finset.sum_nonneg fun i _ => by
        rw [poleDivisor_apply_of_ne_zero hDataZ (hu0 i) P]
        exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (hCoeff P ⟨0, Nat.pos_of_ne_zero hn⟩)
  refine ⟨C.indexWeight, fun r => ?_⟩
  set A := (r : ℤ) • poleDivisor2 k x with hA
  have hmem : ∀ (j : Fin (r + 1)) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      x ^ (j : ℕ) * u i ∈ riemannRochSpace2 k (A + C) := by
    intro j i
    rw [hI k F]
    intro P
    right
    have hj : (j : ℤ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (hu0 i), P.order_pow18 hM hx0]
    simp only [hA, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [poleDivisor_apply_of_ne_zero hDataZ hx0 P]
    have hc := hCoeff P i
    have hui := le_max_right 0 (-(P.order3 (u i)))
    rcases le_total 0 (P.order3 x) with h | h
    · rw [max_eq_left (by omega)]
      nlinarith
    · rw [max_eq_right (by omega)]
      nlinarith
  let V := riemannRochSpace2 k (A + C)
  let v : Fin (r + 1) × Fin (Module.finrank (IntermediateField.adjoin k {x}) F) → V :=
    fun p => ⟨x ^ (p.1 : ℕ) * u p.2, hmem p.1 p.2⟩
  have hPowIndep : LinearIndependent k fun j : Fin (r + 1) =>
      (IntermediateField.AdjoinSimple.gen k x) ^ (j : ℕ) := by
    refine LinearIndependent.of_comp (IsScalarTower.toAlgHom k (IntermediateField.adjoin k {x}) F).toLinearMap ?_
    have h := (linear_independent_powers_of_transcendental hNBound).comp (fun j : Fin (r + 1) => (j : ℕ))
      Fin.val_injective
    convert h using 1
    funext j
    simp
  have hSmulIndep := linearIndependent_smul hPowIndep u.linearIndependent
  have hvIndep : LinearIndependent k v := by
    refine LinearIndependent.of_comp V.subtype ?_
    convert hSmulIndep using 1
    funext p
    simp [v, Algebra.smul_def]
  have : FiniteDimensional k V := hF k F _
  have hcard := hvIndep.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hSBound := hS k F A (A + C) (le_add_of_nonneg_right hCNonneg)
  rw [add_sub_cancel_left] at hSBound
  have hRankBound : ((r + 1 : ℕ) : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F ≤
      Module.finrank k V := by exact_mod_cast hcard
  push_cast at hRankBound
  have hn : (0 : ℤ) ≤ Module.finrank (IntermediateField.adjoin k {x}) F := by positivity
  linarith

end ArithmeticCore.ValuedFunctionFields
