/- Reading edition
Proves that points of the cone ideal vanishing on first variables also vanish on
positive-weight variables, using a polynomial weight-scaling curve.
-/

module
public import P.AbelianHeights.C.ConeFormStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open ArithmeticCore.AbelianHeights2 MvPolynomial

private theorem aeval_weight_scaled_monomial {σ k : Type*} [CommRing k] (w : σ → ℕ) (z : σ → k)
    (d : σ →₀ ℕ) (a : ℤ) :
    aeval (fun l => Polynomial.C (z l) * Polynomial.X ^ w l) (monomial d a) =
      Polynomial.C (aeval z (monomial d a)) * Polynomial.X ^ Finsupp.weight w d := by
  simp only [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, mul_pow,
    Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, map_prod, map_pow, smul_eq_mul,
    Polynomial.algebraMap_apply, map_mul, mul_comm (w _)]
  ring

private theorem coeff_aeval_eq_aeval_weighted_component {σ k : Type*} [CommRing k] (w : σ → ℕ) (z : σ → k)
    (G : MvPolynomial σ ℤ) (m : ℕ) :
    (aeval (fun l => Polynomial.C (z l) * Polynomial.X ^ w l) G).coeff m =
      aeval z (weightedHomogeneousComponent w m G) := by
  classical
  conv_lhs => rw [G.as_sum]
  rw [weightedHomogeneousComponent_apply, map_sum, map_sum, Polynomial.finsetSum_coeff,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [aeval_weight_scaled_monomial, Polynomial.coeff_C_mul_X_pow]
  rcases eq_or_ne m (Finsupp.weight w d) with rfl | h
  · simp
  · simp [h, h.symm]

theorem positive_weight_vanishing_holds : positiveWeightVanishingStatement := by
  intro 𝒞 k _ z hI h0 y hy
  by_contra hzy
  let φ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →ₐ[ℤ] Polynomial k :=
    aeval fun l => Polynomial.C (z l) * Polynomial.X ^ Sum.elim (fun _ => 1) 𝒞.wt l
  have hφ : ∀ G ∈ 𝒞.I, φ G = 0 := fun G hG => Polynomial.ext fun m => by
    rw [coeff_aeval_eq_aeval_weighted_component, Polynomial.coeff_zero]
    exact hI _ (𝒞.blockOfSubmodules G hG m)
  have hθ : (φ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* Polynomial k).comp (rename Sum.inl).toRingHom =
      (Polynomial.C.comp (Int.castRingHom k)).comp constantCoeff := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [φ, h0]
  obtain ⟨q, hq, hIntegral⟩ := 𝒞.integral y
  set u : Polynomial k := Polynomial.C (z (.inr y)) * Polynomial.X ^ 𝒞.wt y
  have hcomp : (q.map ((Int.castRingHom k).comp constantCoeff)).comp u = 0 := by
    have hu : φ (X (.inr y)) = u := by simp [φ, u]
    have h := hφ _ hIntegral
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, hθ, AlgHom.coe_toRingHom, hu,
      RingHom.comp_assoc] at h
    rwa [Polynomial.comp, Polynomial.eval₂_map]
  have hmonic : (q.map ((Int.castRingHom k).comp constantCoeff)).Monic := hq.map _
  rcases Polynomial.comp_eq_zero_iff.mp hcomp with h | ⟨-, hu⟩
  · exact hmonic.ne_zero h
  · have := congrArg Polynomial.natDegree hu
    rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X_pow _ _ hzy] at this
    omega

end ArithmeticCore.AbelianHeights2.WittVectors2
