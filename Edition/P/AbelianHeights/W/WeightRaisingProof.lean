/- Reading edition
Proves the weight-raising statement by multiplying forms with a weight-one linear form in
the first variables that is nonzero at every given point.
-/

module

public import P.AbelianHeights.C.ConeFormStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {𝒞 : Cone} {k : Type} [CommRing k]

private def thetaLinearForm (c : 𝒞.θ → k) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  ∑ a, C (c a) * X (.inl a)

private theorem linearFormPolynomial_isWeightedHomogeneous (c : 𝒞.θ → k) :
    (thetaLinearForm c).IsWeightedHomogeneous 𝒞.lossWeight 1 :=
  IsWeightedHomogeneous.sum _ _ _ fun a _ => by
    have h := (isWeightedHomogeneous_C 𝒞.lossWeight (c a)).mul
      (isWeightedHomogeneous_X k 𝒞.lossWeight (.inl a))
    rw [zero_add] at h
    exact h

private theorem aeval_theta_linear_form {A : Type} [CommRing A] [Algebra k A] (c : 𝒞.θ → k)
    (z : 𝒞.θ ⊕ 𝒞.η → A) : aeval z (thetaLinearForm c) = ∑ a, c a • z (.inl a) := by
  simp [thetaLinearForm, Algebra.smul_def]

theorem weight_raise_holds : weightRaiseReduction := by
  intro hExistsBound 𝒞 p _ k D _ _ _ x g w m P hx hP
  obtain ⟨c, hc⟩ := hExistsBound k 𝒞.θ D (fun _ => k) (fun j a => (x j (.inl a)).coeff 0)
    fun j h => (hx j).elim fun a ha => ha (congrFun h a)
  set L := rename (zeroCoord3 𝒞) (thetaLinearForm c)
  have hL {S : Type} [CommRing S] [Algebra k S] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S) :
      ev k 𝒞.depth y L = ∑ a, c a • (y (.inl a)).coeff 0 := by
    rw [ev_rename_liftToZero, aeval_theta_linear_form]
  refine ⟨fun f => L ^ m * P f, ⟨fun f => ?_, fun f => ?_, fun j => ?_, ?_, ?_⟩⟩
  · rw [add_comm]
    simpa using ((rename_liftToZero_isWeightedHomogeneous p
      (linearFormPolynomial_isWeightedHomogeneous c)).pow m).mul (hP.homogeneous f)
  · exact (weightedTotalDegree_mul_weightZero_le
      (by simpa using (rename_liftToZero_depthWeight_zero _).pow m) _).trans
      (hP.weightedDeg_le f)
  · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
    exact ⟨f, by rw [map_mul, map_pow, hL]; exact mul_ne_zero (pow_ne_zero _ (hc j)) hf⟩
  · intro S _ _ y hy f f'
    simp only [map_mul, map_pow]
    rw [mul_left_comm, hP.cross S y hy f f', mul_left_comm]
  · intro S _ _ y hy f t ht
    simp only [map_mul, map_pow, hL, coeff_zero_pow_mul_of_coeff_zero_eq_one ht, hP.scale S y hy f t ht]

end ArithmeticCore.AbelianHeights2.WittVectors2
