/- Reading edition
Shows that away from j equal to 0 or 1728, Fricke values determine nonzero torsion vectors
up to sign and invertible matrices up to a common sign for p ≥ 7.
-/

module
public import P.Consequences.A.AutomorphyFactorQuotient
public import P.Consequences.W.WpDifferenceUnitsFromOrbitProducts
public import P.Consequences.O.OrbitPolynomialQExpansionIntegrality
public import P.Consequences.S.SmallFamilyMatrixAgreementRigidity
public import P.Consequences.L.LatticeAndModularJEquality
public import P.Consequences.M.ModularJSurjectivityAndOrbits
public import P.Consequences.M.ModularInvariantPolynomialWrappers

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime] {τ : ℍ}

omit [Fact p.Prime] in
private lemma torsion_wp_eq_of_fricke_eq (hj : modularJ τ ≠ 0) (hj' : modularJ τ ≠ 1728)
    {u v : Fin 2 → ZMod p} (h : frickeFunction 0 p u τ = frickeFunction 0 p v τ) :
    torsionWeierstrassP p u τ = torsionWeierstrassP p v τ := by
  have hL := lattice_j_eq_modular_j τ
  have hD0 : latticeDiscriminant τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, latticeJ, h0, div_zero]
  have hC4NeZero : latticeC4 τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, latticeJ, h0]
    simp
  have hC6NeZero : latticeC6 τ ≠ 0 := by
    intro h0
    apply hj'
    have e : latticeDiscriminant τ = latticeC4 τ ^ 3 / 1728 := by
      rw [latticeDiscriminant, h0]
      ring
    rw [← hL, latticeJ, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 hC4NeZero)]
  simp only [frickeFunction] at h
  have hc : latticeC4 τ * latticeC6 τ / latticeDiscriminant τ ≠ 0 :=
    div_ne_zero (mul_ne_zero hC4NeZero hC6NeZero) hD0
  refine mul_left_cancel₀ hc ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact h

theorem eq_or_neg_of_fricke_eq (hj : modularJ τ ≠ 0) (hj' : modularJ τ ≠ 1728) {u v : Fin 2 → ZMod p}
    (hu : u ≠ 0) (hWitness : v ≠ 0) (h : frickeFunction 0 p u τ = frickeFunction 0 p v τ) : u = v ∨ u = -v := by
  have hX := torsion_wp_eq_of_fricke_eq hj hj' h
  by_contra hNonzero
  rw [not_or] at hNonzero
  exact ((wp_difference_units_of_orbits (orbit_polynomial_integral exists_polynomial_in_j)
    j_surjective_and_orbits) p u v hu hWitness hNonzero.1 hNonzero.2).1 τ hX

theorem matrix_eq_up_to_sign_of_fricke_eq (hp : 7 ≤ p) (hj : modularJ τ ≠ 0) (hj' : modularJ τ ≠ 1728)
    {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (h : ∀ v, v ≠ 0 → frickeFunction 0 p (M *ᵥ v) τ = frickeFunction 0 p (M' *ᵥ v) τ) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ M = ε • M' := by
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have hExistsSign : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      M *ᵥ a = U *ᵥ (M' *ᵥ a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    have hMulVecNeZero : M *ᵥ a ≠ 0 := fun h0 => hM (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    have hMPrimeMulNeZero : M' *ᵥ a ≠ 0 := fun h0 => hM' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    rcases eq_or_neg_of_fricke_eq hj hj' hMulVecNeZero hMPrimeMulNeZero (h a ha) with e | e
    · exact ⟨1, by simp, by rw [e, one_mulVec]⟩
    · exact ⟨-1, by simp, by rw [e, neg_mulVec, one_mulVec]⟩
  obtain ⟨U, hU, hMU⟩ := matrix_agreement_rigidity p _ M M' hp hcard hExistsSign
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [hMU, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton] at hU
    subst hU
    exact ⟨-1, Or.inr rfl, by rw [hMU, neg_one_mul, neg_one_smul]⟩

end ArithmeticResults.DegreeTheory
