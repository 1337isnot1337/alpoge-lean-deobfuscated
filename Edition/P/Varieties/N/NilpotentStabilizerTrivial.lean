/- Reading edition
Proves that a nilpotent matrix annihilating a stable homogeneous form over an
algebraically closed field must vanish, provided an explicit factorial integer depending
on s, N, d is nonzero.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.P.PolynomialValuationAndUnipotentLift

noncomputable section

open MvPolynomial IsLocalRing SmoothHypersurfaces2

namespace ProjectiveVarieties2

theorem nilpotent_stabilizer_trivial : ActionLaws → NilpotentStabilizerTrivial := by
  intro dim s N d
  refine ⟨(N + N * ((s + 1) * d)).factorial, Nat.factorial_pos _, ?_⟩
  intro k _ _ F Y hq hF hT hY hact
  have hm : ∀ m : ℕ, m < N + N * ((s + 1) * d) → (m : k) + 1 ≠ 0 := by
    intro m h h0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.succ_pos m) (Nat.succ_le_of_lt h)
    apply hq
    rw [hc, Nat.cast_mul, Nat.cast_succ, h0, zero_mul]
  obtain ⟨K, _, _, O, u, _, hO, hu⟩ := ExpPoly2.exists_valuationSubring_perfect_not_mem k
  obtain ⟨g, hgSpec, h0, hD, h1⟩ := ExpPoly2.exists_polynomial_solution_of_nilpotent Y hY fun m h => hm m (by omega)
  let c : k →+* Polynomial k := Polynomial.C
  let φ : Polynomial k →+* K := (Polynomial.aeval u : Polynomial k →ₐ[k] K).toRingHom
  let D : Derivation k (Polynomial k) (Polynomial k) := Polynomial.derivative'
  have hφ : map φ (map c F) = map (algebraMap k K) F := by
    rw [map_map]
    congr 2
    ext a
    simp [φ, c]
  obtain ⟨hMinWeight, -, -, -, -, hMinAux, -⟩ := dim s N k F
  obtain ⟨-, -, -, -, -, a2, -, a3, -, hMapMin⟩ := dim s N (Polynomial k) (map c F)
  obtain ⟨-, -, -, e1, -, -, -, -, e2, -⟩ := dim s N K (map (algebraMap k K) F)
  have hz : ∀ h : Matrix (Fin N) (Fin N) (Polynomial k), linearSubst4 h (0 : MultiForm s N (Polynomial k)) = 0 := fun h => map_zero _
  have hDMapZero : derivCoeffs2 D (map c F) = 0 := by
    ext1 α
    rw [(hMapMin k D).1, coeff_map]
    exact Polynomial.derivative_C
  have hd : derivCoeffs2 D (linearSubst4 g.val (map c F)) = 0 := by
    rw [(hMapMin k D).2.2.2 g, hDMapZero, hz, zero_add, a3, hD, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv,
      mul_one, ← (hMinAux _ c).2.1, hact, map_zero, hz]
  have hB : ∀ α, ((linearSubst4 g.val (map c F)).coeff α).natDegree ≤ N * ((s + 1) * d) := by
    intro α
    rw [← ExpPoly2.inv_pow_mul_aeval_mem_iff O hO hu]
    have h2 := e2 O.toSubring (u⁻¹ ^ N • g.val.map φ) (fun β => by
      rw [coeff_map]
      exact hO _) (fun i j => (ExpPoly2.inv_pow_mul_aeval_mem_iff O hO hu _ _).2 (hgSpec i j)) α
    rw [(e1 d ((hMinAux K (algebraMap k K)).2.2.2.2 d hF)).2.1, coeff_C_mul, ← pow_mul, ← hφ, ← (a2 K φ).1, coeff_map] at h2
    exact h2
  have hP : linearSubst4 g.val (map c F) = map c F := by
    have h3 : map (Polynomial.constantCoeff : Polynomial k →+* k) (map c F) = F := by
      ext α
      simp [coeff_map, c]
    have h2 := (a2 k Polynomial.constantCoeff).1 g.val
    rw [h0, h3, hMinWeight] at h2
    ext1 α
    have h4 : Polynomial.derivative ((linearSubst4 g.val (map c F)).coeff α) = 0 := by
      have h5 := ((dim s N (Polynomial k) (linearSubst4 g.val (map c F))).2.2.2.2.2.2.2.2.2 k D).1 α
      rw [hd] at h5
      exact h5.symm
    have hCoeffEq : ((linearSubst4 g.val (map c F)).coeff α).coeff 0 = F.coeff α := by
      rw [← Polynomial.constantCoeff_apply, ← coeff_map, h2]
    rw [ExpPoly2.const (fun m h => hm m (by omega)) (hB α) h4, hCoeffEq, coeff_map]
  have hg := hT K O (Units.map (φ.mapMatrix : Matrix (Fin N) (Fin N) (Polynomial k) →+* _).toMonoidHom g) hO (by
    have h2 := (a2 K φ).1 g.val
    rw [hP, hφ] at h2
    exact h2.symm)
  ext i j
  have h2 : (g.val i j).natDegree ≤ 0 := by
    rw [← ExpPoly2.inv_pow_mul_aeval_mem_iff O hO hu, pow_zero, one_mul]
    exact hg i j
  rw [← h1]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end ProjectiveVarieties2
