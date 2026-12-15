/- Reading edition
Constructs algebraically independent rational linear combinations of theta generators
satisfying homogeneous integrality relations under the stated level hypotheses.
-/

module
public import P.AbelianHeights.R.RationalThetaJacobianTranscendenceBound
public import P.Arithmetic.H.HomogeneousRationalNoetherNormalization
public import P.Arithmetic.J.JacobianCriterionForHolomorphicFunctions
public import P.AbelianHeights.T.ThetaLowerBoundOnSiegelDomain
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

def thetaGeneratorAlgebra (g M : ℕ) : Subalgebra ℂ (SiegelChartAlgebra g) := Algebra.adjoin ℂ (thetaJacobianAlgebra g M : Set (SiegelChartAlgebra g))

structure ThetaNormalization (g M : ℕ) where
  coeff : ExtendedSymmetricIndex g → ThetaCharacteristic g M → ℚ
  algIndep : AlgebraicIndependent ℂ fun i => ∑ a, (coeff i a : ℂ) • thetaGenerator (g := g) M a
  integral : ∀ a, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (ExtendedSymmetricIndex g) ℂ), 0 < m ∧ (∀ i, (Q i).IsHomogeneous i) ∧
    thetaGenerator M a ^ m + ∑ i ∈ Finset.range m,
      MvPolynomial.aeval (fun i => ∑ b, (coeff i b : ℂ) • thetaGenerator (g := g) M b) (Q (m - i)) * thetaGenerator M a ^ i = 0

def ThetaNormalization.normalizedGenerator {M : ℕ} (N : ThetaNormalization g M) (i : ExtendedSymmetricIndex g) : SiegelChartAlgebra g :=
  ∑ a, (N.coeff i a : ℂ) • thetaGenerator M a

private theorem homogeneous_aeval_of_degree_one {σ : Type*} (y : σ → SiegelChartAlgebra g) (hy : ∀ i, isHomogeneousInScale 1 (y i))
    {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) : isHomogeneousInScale k (MvPolynomial.aeval y P) := by
  classical
  have hPowerProperty : ∀ i (e : ℕ), isHomogeneousInScale e (y i ^ e) := by
    intro i e
    induction e with
    | zero => simpa using is_homogeneous_in_scale_const (g := g) 1
    | succ e ih => rw [pow_succ]; exact ih.mul (hy i)
  have hMonomialProperty : ∀ (m : σ →₀ ℕ) (s : Finset σ), isHomogeneousInScale (∑ i ∈ s, m i) (∏ i ∈ s, y i ^ m i) := by
    intro m s
    induction s using Finset.induction_on with
    | empty => simpa using is_homogeneous_in_scale_const (g := g) 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (hPowerProperty a (m a)).mul ih
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (isHomogeneousInScale k) (fun _ _ ha hb => ha.add hb) (is_homogeneous_in_scale_zero k) ?_
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have h := (is_homogeneous_in_scale_const (g := g) (P.coeff m)).mul (hMonomialProperty m m.support)
  rwa [zero_add, ← hP.degree_eq_sum_deg_support hm] at h

private theorem homogeneous_component_aeval_eq_zero (M : ℕ) (P : MvPolynomial (ThetaCharacteristic g M) ℂ)
    (hP : MvPolynomial.aeval (thetaGenerator (g := g) M) P = 0) (k : ℕ) :
    MvPolynomial.aeval (thetaGenerator (g := g) M) (MvPolynomial.homogeneousComponent k P) = 0 := by
  have hG : ∀ d, isHomogeneousInScale d (MvPolynomial.aeval (thetaGenerator (g := g) M)
      (MvPolynomial.homogeneousComponent d P)) := fun d =>
    homogeneous_aeval_of_degree_one _ (scaled_theta_constant_homogeneous M) (MvPolynomial.homogeneousComponent_isHomogeneous d P)
  have hs : ∑ d ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval (thetaGenerator (g := g) M) (MvPolynomial.homogeneousComponent d P) = 0 := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  rcases lt_or_ge k (P.totalDegree + 1) with hk | hk
  · exact homogeneous_terms_zero_of_sum_zero hG hs k hk
  · rw [MvPolynomial.homogeneousComponent_eq_zero k P (by omega), map_zero]

private theorem independent_card_le_generator_count {A J ι : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Fintype ι]
    (y : J → A) {r : ℕ} (w : Fin r → A) (hw : ∀ i, w i ∈ Algebra.adjoin ℂ (Set.range y))
    (hint : ∀ j, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Fin r) ℂ),
      y j ^ m + ∑ i ∈ Finset.range m, MvPolynomial.aeval w (Q (m - i)) * y j ^ i = 0)
    (f : ι → J) (hf : AlgebraicIndependent ℂ fun s => y (f s)) : Fintype.card ι ≤ r := by
  classical
  set T := Algebra.adjoin ℂ (Set.range y)
  let y' : J → T := fun j => ⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let w' : Fin r → T := fun i => ⟨w i, hw i⟩
  let R := Algebra.adjoin ℂ (Set.range w')
  have hCoeAeval : ∀ P, ((MvPolynomial.aeval w' P : T) : A) = MvPolynomial.aeval w P := fun P =>
    MvPolynomial.comp_aeval_apply (f := w') T.val P
  have hmem : ∀ P : MvPolynomial (Fin r) ℂ, MvPolynomial.aeval w' P ∈ R := fun P => by
    show _ ∈ Algebra.adjoin ℂ (Set.range w')
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have hYIntegral : ∀ j, IsIntegral R (y' j) := by
    intro j
    obtain ⟨m, Q, hQ⟩ := hint j
    refine ⟨Polynomial.X ^ m + ∑ i : Fin m,
      Polynomial.C (⟨MvPolynomial.aeval w' (Q (m - i)), hmem _⟩ : R) * Polynomial.X ^ (i : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    apply Subtype.val_injective
    rw [show ((0 : T) : A) = 0 from rfl, ← hQ, ← Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.aeval w (Q (m - i)) * y j ^ i)]
    simp [Polynomial.eval₂_finsetSum, y', hCoeAeval]
  have hTIntegral : Algebra.IsIntegral R T := by
    constructor
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hYIntegral j
    | algebraMap c =>
      show IsIntegral R (algebraMap ℂ T c)
      rw [IsScalarTower.algebraMap_apply ℂ R T]
      exact isIntegral_algebraMap
    | add x z hx hz ihx ihz => exact ihx.add ihz
    | mul x z hx hz ihx ihz => exact ihx.mul ihz
  have : Algebra.IsAlgebraic R T := Algebra.IsIntegral.isAlgebraic
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range w')
  have h2 : Cardinal.mk (Set.range w') ≤ Cardinal.mk (Fin r) := Cardinal.mk_range_le
  have h3 := (AlgebraicIndependent.of_comp T.val (x := fun s => y' (f s)) hf).cardinalMk_le_trdeg
  have h4 := h3.trans (h1.trans h2)
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h4
  exact_mod_cast h4

private theorem exists_independent_theta_frame {M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    ∃ f : Frame g M, AlgebraicIndependent ℂ fun s => thetaGenerator (g := g) M (f s) := by
  obtain ⟨K, -, hExistsC⟩ := theta_lower_bound_exp g hL.pos3
  obtain ⟨C, hC, hCProperty⟩ := hExistsC M hL.scaled_adjoint_product_nonneg hL.theta_estimates
  obtain ⟨t, ht⟩ := siegel_coords_nonempty (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.reduction_of_genus_le le_rfl _ ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (hCProperty _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, thetaFrameDeterminant M (Γ.act (symmetricMatrixOfCoords t)) f ≠ 0 := by
    by_contra! H
    have h0 : thetaFrameDeterminant M (Γ.act (symmetricMatrixOfCoords t)) = 0 := funext H
    rw [h0, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := exists_siegelChart_point hΓ.1 1
  have hEvalNeZero : frameJacobianForm M f ≠ 0 := by
    intro h0
    have h := frameJacobianForm_apply M f x
    rw [h0, hx, hx1, one_pow, one_mul] at h
    exact hf (h.symm.trans rfl)
  have hCompositeNeZero : holomorphicAlgebra.jacobianDet6 (fun s => thetaGenerator (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hEvalNeZero
    rw [frameJacobianForm, normalizedJacobian, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (siegelChartOpen g : Set (ExtendedSymmetricIndex g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convex_siegel_coords hx hy ha hb hab
  exact ⟨f, holomorphicAlgebra.algebraic_independent_of_jacobian_ne hconv.isPreconnected hCompositeNeZero⟩

theorem nonempty_theta_normalization {M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    Nonempty (ThetaNormalization g M) := by
  classical
  have hLevelConsequence := theta_jacobian_trdeg_le_of_admissible hL
  obtain ⟨f, hf⟩ := exists_independent_theta_frame hL
  obtain ⟨r, l, hind, hint⟩ :=
    homogeneous_rational_normalization (thetaGenerator (g := g) M) (homogeneous_component_aeval_eq_zero M)
  have hle : r ≤ Fintype.card (ExtendedSymmetricIndex g) := by
    have hmem : ∀ i, ∑ a, (l i a : ℂ) • thetaGenerator (g := g) M a ∈ thetaJacobianAlgebra g M := fun i =>
      Subalgebra.sum_mem _ fun a _ => by
        rw [Rat.cast_smul_eq_qsmul ℂ]
        exact Subalgebra.smul_mem _ (theta_constant_mem_jacobian_algebra M a) _
    let v : Fin r → thetaJacobianAlgebra g M := fun i => ⟨_, hmem i⟩
    have hq : AlgebraicIndependent ℚ v :=
      AlgebraicIndependent.of_comp (thetaJacobianAlgebra g M).val
        (hind.restrictScalars (K := ℂ) (algebraMap ℚ ℂ).injective)
    have h1 := hq.cardinalMk_le_trdeg.trans hLevelConsequence
    rw [Cardinal.mk_fintype, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hCardLeR : Fintype.card (ExtendedSymmetricIndex g) ≤ r := by
    refine independent_card_le_generator_count (thetaGenerator (g := g) M) (fun i => ∑ j, (l i j : ℂ) • thetaGenerator (g := g) M j)
      (fun i => ?_) (fun j => ?_) f hf
    · exact Subalgebra.sum_mem _ fun a _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self a)) _
    · obtain ⟨m, Q, -, -, hQ⟩ := hint j
      exact ⟨m, Q, hQ⟩
  have hr : Fintype.card (ExtendedSymmetricIndex g) = Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    omega
  let e : ExtendedSymmetricIndex g ≃ Fin r := Fintype.equivOfCardEq hr
  refine ⟨⟨fun i a => l (e i) a, hind.comp e e.injective, fun a => ?_⟩⟩
  obtain ⟨m, Q, hm, hQ, hQe⟩ := hint a
  refine ⟨m, fun i => MvPolynomial.rename e.symm (Q i), hm, fun i => (hQ i).rename_isHomogeneous, ?_⟩
  rw [← hQe]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_rename, Function.comp_def, Equiv.apply_symm_apply]

theorem eventually_nonempty_normalization (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Nonempty (ThetaNormalization g M) := by
  obtain ⟨c, M₀, hLargeMProperty⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hM hMBound h4 => nonempty_theta_normalization (hLargeMProperty M hM hMBound h4)⟩

end ArithmeticCore.AbelianHeights2
