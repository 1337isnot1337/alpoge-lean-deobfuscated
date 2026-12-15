/- Reading edition
Expands evaluation at scaled theta vectors into bidegree parts, and shows that a
polynomial vanishes on theta values exactly when each bihomogeneous component does.
-/

module
public import P.AbelianHeights.T.ThetaPolynomialExponentialExpansion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private lemma eval_scaled_monomial (a b : ThetaCharacteristic g M → ℂ) (s r : ℂ)
    (m : (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) →₀ ℕ) (c : ℂ) :
    eval (Sum.elim (s • a) (r • b)) (monomial m c) =
      s ^ constantDegree m * r ^ functionDegree2 m * eval (Sum.elim a b) (monomial m c) := by
  simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, constantDegree, functionDegree2]
  ring

private lemma eval_scaled_eq_sum_parts (P : MvPolynomial (ThetaCharacteristic g M ⊕ ThetaCharacteristic g M) ℂ)
    (T : Finset (ℕ × ℕ)) (hT : ∀ m ∈ P.support, (constantDegree m, functionDegree2 m) ∈ T)
    (a b : ThetaCharacteristic g M → ℂ) (s r : ℂ) :
    eval (Sum.elim (s • a) (r • b)) P =
      ∑ de ∈ T, s ^ de.1 * r ^ de.2 * eval (Sum.elim a b) (bihomogeneousPart de.1 de.2 P) := by
  conv_lhs => rw [P.as_sum, map_sum]
  simp_rw [eval_scaled_monomial]
  rw [← Finset.sum_fiberwise_of_maps_to hT]
  refine Finset.sum_congr rfl fun de _ => ?_
  rw [bihomogeneousPart, map_sum, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun m hm => ?_
  · ext m
    simp [Prod.ext_iff]
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hm
    rw [h1, h2]

private lemma sum_elim_theta_eq (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Sum.elim (thetaConstantVector M τ) (fun c => thetaSeries M τ z c) = thetaEvalVector M τ z :=
  rfl

theorem vanishing_ideal_bihomogeneous (g M : ℕ) : ideal_mem_iff_parts_vanish g M := by
  intro P
  rw [thetaImageVanishingIdeal, mem_vanishingIdeal_iff]
  constructor
  · intro hP d e τ z hτ
    let T : Finset (ℕ × ℕ) :=
      insert (d, e) (P.support.image fun m => (constantDegree m, functionDegree2 m))
    have hT : ∀ m ∈ P.support, (constantDegree m, functionDegree2 m) ∈ T := fun m hm =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm)
    let w : ℕ × ℕ → ℂ := fun de =>
      eval (thetaEvalVector M τ z) (bihomogeneousPart de.1 de.2 P)
    let F : MvPolynomial (Fin 2) ℂ :=
      ∑ de ∈ T, monomial (Finsupp.single 0 de.1 + Finsupp.single 1 de.2) (w de)
    have hF : F = 0 := by
      refine MvPolynomial.funext fun x => ?_
      have hx := hP _ ⟨τ, hτ, z, x 0, x 1, rfl⟩
      rw [aeval_eq_eval, eval_scaled_eq_sum_parts P T hT, sum_elim_theta_eq] at hx
      rw [map_zero, ← hx]
      simp only [F, map_sum, eval_monomial, Finsupp.prod_add_index', pow_zero, pow_add,
        Finsupp.prod_single_index, implies_true]
      refine Finset.sum_congr rfl fun de _ => ?_
      ring
    have hc : F.coeff (Finsupp.single 0 d + Finsupp.single 1 e) = 0 := by
      rw [hF]
      rfl
    simp only [F, coeff_sum, coeff_monomial] at hc
    rw [Finset.sum_eq_single (d, e)] at hc
    · simpa using hc
    · intro de _ hde
      rw [ite_eq_right_iff]
      intro h
      refine absurd ?_ hde
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1
      norm_num at h0 h1
      exact Prod.ext h0 h1
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  · intro h x hx
    obtain ⟨τ, hτ, z, s, r, rfl⟩ := hx
    rw [aeval_eq_eval, eval_scaled_eq_sum_parts P _ fun m hm => Finset.mem_image_of_mem _ hm,
      sum_elim_theta_eq]
    exact Finset.sum_eq_zero fun de _ => by rw [h de.1 de.2 τ z hτ, mul_zero]

end ArithmeticCore.AbelianHeights2
