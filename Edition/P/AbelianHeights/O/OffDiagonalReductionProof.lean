/- Reading edition
Proves the off-diagonal reduction statement by contradiction, deriving a nonvanishing base
coordinate from a nonvanishing weighted homogeneous form evaluated on Witt vector points
of the cone.
-/

module
public import P.AbelianHeights.C.ConeFormStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem off_diagonal_reduction_holds : offDiagonalReduction := by
  intro hKey 𝒞 p _ k _ x g w P hI hP hg hPowNe hw
  by_contra! hZeroTerm
  have hpos : ∀ y, 0 < 𝒞.wt y → (x (.inr y)).coeff 0 = 0 :=
    hKey 𝒞 k (fun l => (x l).coeff 0) (fun G hG => aeval_coeff_zero_eq_zero (hI G hG)) hZeroTerm
  rw [P.as_sum, map_sum] at hPowNe
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hPowNe
  rw [ev, aeval_monomial] at hsne
  have hCoeffNe : ∀ v ∈ s.support, (x v.1.1).coeff v.1.2 ≠ 0 := fun v hWitness h0 => hsne <| by
    rw [Finsupp.prod, Finset.prod_eq_zero hWitness (by rw [h0, zero_pow (Finsupp.mem_support_iff.mp hWitness)]),
      mul_zero]
  have hSupportEq : ∀ v ∈ s.support, 𝒞.lossWeight v.1.1 * p ^ v.1.2 = p * v.1.2 := by
    intro v hWitness
    rcases depthIndex_cases v with ⟨m | y, rfl⟩ | ⟨m, rfl⟩
    · exact absurd (hZeroTerm m) (hCoeffNe _ hWitness)
    · have hy : 𝒞.wt y = 0 := by
        by_contra h
        exact hCoeffNe _ hWitness (hpos y (Nat.pos_of_ne_zero h))
      simp [zeroCoord3, Cone.lossWeight, hy]
    · simp [thetaFirstCoord, Cone.lossWeight]
  have hw' : w = p * Finsupp.weight (fun v : CoordIndex 𝒞.depth => v.1.2) s := by
    rw [← hP (mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
      Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hWitness => ?_
    rw [smul_eq_mul, smul_eq_mul, hSupportEq v hWitness, mul_left_comm]
  have hle := (le_weightedTotalDegree _ hs).trans hg
  rcases hw with hdvd | hlt
  · exact hdvd ⟨_, hw'⟩
  · rw [hw'] at hlt
    exact absurd hlt (not_lt.mpr (Nat.mul_le_mul_left p hle))

end ArithmeticCore.AbelianHeights2.WittVectors2
