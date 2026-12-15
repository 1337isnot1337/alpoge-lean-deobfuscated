/- Reading edition
Builds a section pair with prescribed local orders by forming a generic linear combination
via multivariate polynomials and using Wronskian order control and avoidance of finitely
many zeros.
-/

import P.SurfaceInequalities.P.PaddedRefinementLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open scoped Matrix

theorem exists_section_pair2 : AvoidHyperplanesStep := by
  intro L ι _ _ _ Z hZ
  classical
  let p : (ι → L) → MvPolynomial ι L := fun z => ∑ i, MvPolynomial.C (z i) * MvPolynomial.X i
  have hp : ∀ z l, MvPolynomial.eval l (p z) = l ⬝ᵥ z := by
    intro z l
    simp only [p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hp0 : ∀ z ∈ Z, p z ≠ 0 := by
    intro z hz h0
    apply hZ
    have hzZero : z = 0 := by
      funext i
      have h1 := hp z (Pi.single i 1)
      simp only [h0, map_zero] at h1
      simpa using h1.symm
    rwa [hzZero] at hz
  by_contra hno
  have hProdZero : ∏ z ∈ Z, p z = 0 := by
    apply MvPolynomial.funext
    intro l
    obtain ⟨z, hz, e⟩ : ∃ z ∈ Z, l ⬝ᵥ z = 0 := by
      by_contra hc
      exact hno ⟨l, fun z hz e => hc ⟨z, hz, e⟩⟩
    rw [map_prod, map_zero]
    exact Finset.prod_eq_zero hz (by rw [hp]; exact e)
  obtain ⟨z, hz, e⟩ := Finset.prod_eq_zero_iff.1 hProdZero
  exact hp0 z hz e

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
