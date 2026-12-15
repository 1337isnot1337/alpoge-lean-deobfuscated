/- Reading edition
Shows that a weight-zero variable satisfies the constant-coefficient specialisation of its
integral relation at any point annihilating the cone ideal.
-/

module
public import P.AbelianHeights.C.ConeFormStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open ArithmeticCore.AbelianHeights2 MvPolynomial

private theorem weight_eq_zero_iff {σ : Type*} (w : σ → ℕ) (s : σ →₀ ℕ) :
    Finsupp.weight w s = 0 ↔ ∀ v ∈ s.support, w v = 0 := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_eq_zero_iff,
    mul_eq_zero, Finsupp.mem_support_iff]
  exact forall_congr' fun v => ⟨fun h hWitness => (h hWitness).resolve_left hWitness, fun h hWitness => .inr (h hWitness)⟩

private theorem weighted_component_zero_eq_aeval {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (φ : MvPolynomial σ R) :
    weightedHomogeneousComponent w 0 φ = aeval (fun v => if w v = 0 then X v else 0) φ := by
  classical
  induction φ using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w s a rfl),
      aeval_monomial, algebraMap_eq]
    by_cases hs : Finsupp.weight w s = 0
    · simp only [hs, ↓reduceIte, monomial_eq]
      congr 1
      refine Finsupp.prod_congr fun v hWitness => ?_
      simp only [(weight_eq_zero_iff w s).mp hs v hWitness, ↓reduceIte]
    · simp only [Ne.symm hs, ↓reduceIte]
      obtain ⟨v, hWitness, hwv⟩ := not_forall₂.mp (mt (weight_eq_zero_iff w s).mpr hs)
      rw [Finsupp.prod, Finset.prod_eq_zero hWitness (by
        simp only [hwv, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp hWitness)]), mul_zero]
  | add p q hp hq => simp [hp, hq]

private theorem constantCoeff_relation_mem_ideal (𝒞 : Cone) {y : 𝒞.η}
    {q : Polynomial (MvPolynomial 𝒞.θ ℤ)} (hy : 𝒞.wt y = 0)
    (hq : q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) :
    (q.map constantCoeff).eval₂ C (X (.inr y)) ∈ 𝒞.I := by
  have h := 𝒞.blockOfSubmodules _ hq 0
  rw [weighted_component_zero_eq_aeval, ← AlgHom.coe_toRingHom,
    Polynomial.hom_eval₂] at h
  convert h using 1
  rw [Polynomial.eval₂_map]
  congr 1
  · ext t <;> simp
  · simp [hy]

theorem weight_zero_root_holds : weightZeroRootStatement := by
  intro 𝒞 y q hy hq A _ z hz
  have h := hz _ (constantCoeff_relation_mem_ideal 𝒞 hy hq)
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
  rw [Polynomial.aeval_def, ← h]
  congr 1
  · exact RingHom.ext_int _ _
  · simp

end ArithmeticCore.AbelianHeights2.WittVectors2
