/- Reading edition
Defines fiber value sets and their elementary symmetric functions for theta
normalizations, proves nonvanishing Jacobian loci via separable annihilators, and
establishes holomorphicity and polynomial growth of fiber symmetric functions away from a
hypersurface.
-/

module
public import P.AbelianHeights.T.ThetaNormalizationSubsequenceCompactness
public import P.Arithmetic.L.LocalInverseFromNonzeroJacobian
public import P.Arithmetic.H.HypersurfaceComplementIsConnected
public import P.AbelianHeights.S.SymmetricFunctionsOfRootBranches
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

def ThetaNormalization.fiberValues {M : ℕ} (N : ThetaNormalization g M) (y : SiegelChartAlgebra g) (w₀ : ExtendedSymmetricIndex g → ℂ) :
    Set ℂ :=
  {v | ∃ x : siegelChartOpen g, (∀ i, (N.normalizedGenerator i).1 x = w₀ i) ∧ y.1 x = v}

open Classical in
def ThetaNormalization.fiberEsymm {M : ℕ} (N : ThetaNormalization g M) (y : SiegelChartAlgebra g) (j : ℕ)
    (w₀ : ExtendedSymmetricIndex g → ℂ) : ℂ :=
  if hf : (N.fiberValues y w₀).Finite then hf.toFinset.val.esymm j else 0

private theorem normCoord_mem_thetaGeneratorAlgebra {M : ℕ} (N : ThetaNormalization g M) (i : ExtendedSymmetricIndex g) :
    N.normalizedGenerator i ∈ thetaGeneratorAlgebra g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (theta_constant_mem_jacobian_algebra M a)) _

private theorem aeval_normCoord_mem {M : ℕ} (N : ThetaNormalization g M) (p : MvPolynomial (ExtendedSymmetricIndex g) ℂ) :
    MvPolynomial.aeval N.normalizedGenerator p ∈ thetaGeneratorAlgebra g M :=
  Algebra.adjoin_le (Set.range_subset_iff.2 (normCoord_mem_thetaGeneratorAlgebra N))
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)

private theorem eval₂_mem {M : ℕ} (N : ThetaNormalization g M) (P : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ))
    {F : SiegelChartAlgebra g} (hF : F ∈ thetaGeneratorAlgebra g M) :
    P.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom F ∈ thetaGeneratorAlgebra g M := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (aeval_normCoord_mem N _) (Subalgebra.pow_mem _ hF n)

private theorem aeval_normCoord_apply {M : ℕ} (N : ThetaNormalization g M) (p : MvPolynomial (ExtendedSymmetricIndex g) ℂ)
    (x : siegelChartOpen g) : (MvPolynomial.aeval N.normalizedGenerator p).1 x = MvPolynomial.eval (fun i => (N.normalizedGenerator i).1 x) p := by
  change holomorphicAlgebra.value2 x (MvPolynomial.aeval N.normalizedGenerator p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem eval2_aeval_normCoord_apply {M : ℕ} (N : ThetaNormalization g M) (P : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ))
    (F : SiegelChartAlgebra g) (x : siegelChartOpen g) :
    (P.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom F).1 x =
      (P.map (MvPolynomial.eval fun i => (N.normalizedGenerator i).1 x)).eval (F.1 x) := by
  have h : (holomorphicAlgebra.value2 x).toRingHom.comp (MvPolynomial.aeval N.normalizedGenerator).toRingHom =
      MvPolynomial.eval fun i => (N.normalizedGenerator i).1 x := RingHom.ext fun p => aeval_normCoord_apply N p x
  change (holomorphicAlgebra.value2 x).toRingHom _ = _
  rw [Polynomial.hom_eval₂, h, Polynomial.eval_map]
  rfl

private theorem exists_eval₂_eq_zero {M : ℕ} (N : ThetaNormalization g M) {F : SiegelChartAlgebra g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.normalizedGenerator)) F) :
    ∃ P : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom F = 0 := by
  obtain ⟨p, hp, hPolynomialRelation⟩ := hF
  have hind : AlgebraicIndependent ℂ N.normalizedGenerator := N.algIndep
  let e := hind.aevalEquiv
  refine ⟨p.map e.symm.toAlgHom.toRingHom, fun h => hp (Polynomial.map_injective _ e.symm.injective
    (h.trans (Polynomial.map_zero _).symm)), ?_⟩
  have he : (MvPolynomial.aeval N.normalizedGenerator).toRingHom.comp e.symm.toAlgHom.toRingHom =
      algebraMap (Algebra.adjoin ℂ (Set.range N.normalizedGenerator)) (SiegelChartAlgebra g) := by
    refine RingHom.ext fun a => ?_
    have := hind.algebraMap_aevalEquiv (e.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  rw [Polynomial.eval₂_map, he, ← Polynomial.aeval_def, hPolynomialRelation]

private theorem exists_poly_ne_zero_imp_ne_zero {M : ℕ} (N : ThetaNormalization g M) {F : SiegelChartAlgebra g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.normalizedGenerator)) F) (hF0 : F ≠ 0) :
    ∃ q : MvPolynomial (ExtendedSymmetricIndex g) ℂ, q ≠ 0 ∧
      ∀ x : siegelChartOpen g, MvPolynomial.eval (fun i => (N.normalizedGenerator i).1 x) q ≠ 0 → F.1 x ≠ 0 := by
  obtain ⟨P, hP, hEval28⟩ := exists_eval₂_eq_zero N hF
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  rw [map_zero, sub_zero] at hPQ hQ
  have hQF : Q.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom F = 0 := by
    rw [hPQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hEval28
    exact (mul_eq_zero.1 hEval28).resolve_left (pow_ne_zero _ hF0)
  refine ⟨Q.coeff 0, fun h => hQ (Polynomial.X_dvd_iff.2 h), fun x hx hEvalZero => hx ?_⟩
  have h := eval2_aeval_normCoord_apply N Q F x
  rw [hQF, hEvalZero, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h.symm

private theorem exists_separable_annihilator {M : ℕ} (N : ThetaNormalization g M) {F : SiegelChartAlgebra g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.normalizedGenerator)) F) :
    ∃ P : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom F = 0 ∧
      P.derivative.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom F ≠ 0 := by
  classical
  have hex : ∃ n, ∃ P : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom F = 0 ∧ P.natDegree = n := by
    obtain ⟨P, hP, hEval28⟩ := exists_eval₂_eq_zero N hF
    exact ⟨_, P, hP, hEval28, rfl⟩
  obtain ⟨P, hP, hEval28, hDegreeSpec⟩ := Nat.find_spec hex
  refine ⟨P, hP, hEval28, fun hD => ?_⟩
  by_cases hd : P.natDegree = 0
  · have hinj : Function.Injective (MvPolynomial.aeval N.normalizedGenerator) := N.algIndep
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at hEval28
    have h0 : P.coeff 0 = 0 := hinj (hEval28.trans (map_zero _).symm)
    exact hP (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero])
  · have h1 := Nat.find_min' hex ⟨P.derivative, Polynomial.derivative_ne_zero.2 hd, hD, rfl⟩
    have h2 := Polynomial.natDegree_derivative_lt hd
    omega

private theorem derivation_aeval_eq_sum_pderiv25 (D : Derivation ℂ (SiegelChartAlgebra g) (SiegelChartAlgebra g)) (f : ExtendedSymmetricIndex g → SiegelChartAlgebra g)
    (P : MvPolynomial (ExtendedSymmetricIndex g) ℂ) :
    D (MvPolynomial.aeval f P) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s P) * D (f s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : ∑ s, MvPolynomial.aeval f (p * MvPolynomial.pderiv s (MvPolynomial.X i)) * D (f s) =
        MvPolynomial.aeval f p * D (f i) := by
      rw [Finset.sum_eq_single i (fun s _ hs => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]; simp)
        (by simp)]
      simp
    simp only [MvPolynomial.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    simp only [map_mul, MvPolynomial.aeval_X]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem deriv_eval2_aeval_normCoord {M : ℕ} (N : ThetaNormalization g M) (D : Derivation ℂ (SiegelChartAlgebra g) (SiegelChartAlgebra g))
    (P : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ)) (z : SiegelChartAlgebra g) :
    D (P.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom z) =
      P.derivative.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom z * D z +
        ∑ i, (P.sum fun n a => z ^ n * MvPolynomial.aeval N.normalizedGenerator (MvPolynomial.pderiv i a)) * D (N.normalizedGenerator i) := by
  have hDerivativeEvalEq : P.derivative.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom z =
      P.sum fun n a => MvPolynomial.aeval N.normalizedGenerator a * n * z ^ (n - 1) := by
    rw [Polynomial.derivative_apply, Polynomial.eval₂_sum]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  rw [hDerivativeEvalEq, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.leibniz,
    Derivation.leibniz_pow, derivation_aeval_eq_sum_pderiv25, smul_eq_mul, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem exists_poly_nonvanishing_jacobian {M : ℕ} (N : ThetaNormalization g M)
    (halg : ∀ F ∈ thetaGeneratorAlgebra g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.normalizedGenerator)) F) (f : Frame g M)
    (hf : frameJacobianForm M f ≠ 0) : ∃ q : MvPolynomial (ExtendedSymmetricIndex g) ℂ, q ≠ 0 ∧
      ∀ x : siegelChartOpen g, MvPolynomial.eval (fun i => (N.normalizedGenerator i).1 x) q ≠ 0 → (holomorphicAlgebra.jacobianDet6 N.normalizedGenerator).1 x ≠ 0 := by
  have hθ : ∀ s, thetaGenerator M (f s) ∈ thetaGeneratorAlgebra g M := fun s => Algebra.subset_adjoin (theta_constant_mem_jacobian_algebra M _)
  choose P _ hPz hNonzero31 using fun s => exists_separable_annihilator N (halg _ (hθ s))
  choose q hqNe5 hq using fun s => exists_poly_ne_zero_imp_ne_zero N (halg _ (eval₂_mem N (P s).derivative (hθ s))) (hNonzero31 s)
  obtain ⟨q₀, hQZeroNeZero, hq₀⟩ := exists_poly_ne_zero_imp_ne_zero N (halg _ (Algebra.subset_adjoin (frame_jacobian_form_mem_algebra M f))) hf
  refine ⟨q₀ * ∏ s, q s, mul_ne_zero hQZeroNeZero (Finset.prod_ne_zero_iff.2 fun s _ => hqNe5 s), fun x hx hProductEvalNeZero => ?_⟩
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  let e : ExtendedSymmetricIndex g → SiegelChartAlgebra g := fun s => (P s).derivative.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom (thetaGenerator M (f s))
  let c : Matrix (ExtendedSymmetricIndex g) (ExtendedSymmetricIndex g) (SiegelChartAlgebra g) := Matrix.of fun s i =>
    -((P s).sum fun n a => thetaGenerator M (f s) ^ n * MvPolynomial.aeval N.normalizedGenerator (MvPolynomial.pderiv i a))
  have hDiagonalMulEq : Matrix.diagonal e * Matrix.of (fun s t => holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (thetaGenerator M (f s))) =
      c * Matrix.of (fun i t => holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1) (N.normalizedGenerator i)) := by
    refine Matrix.ext fun s t => ?_
    have h := deriv_eval2_aeval_normCoord N (holomorphicAlgebra.directionalDerivation3 (siegelChartOpen g) (Pi.single t 1)) (P s) (thetaGenerator M (f s))
    rw [hPz s, map_zero] at h
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.of_apply, c, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h.symm
  have hWitness := congrArg (holomorphicAlgebra.value2 x) (congrArg Matrix.det hDiagonalMulEq)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul, map_prod] at hWitness
  change _ * (holomorphicAlgebra.jacobianDet6 fun s => thetaGenerator M (f s)).1 x = _ * (holomorphicAlgebra.jacobianDet6 N.normalizedGenerator).1 x at hWitness
  rw [hProductEvalNeZero, mul_zero, mul_eq_zero, Finset.prod_eq_zero_iff] at hWitness
  rcases hWitness with ⟨s, -, hs⟩ | hEvalZero24
  · exact hq s x (hx.2 s (Finset.mem_univ s)) hs
  · apply hq₀ x hx.1
    change holomorphicAlgebra.value2 x (normalizedJacobian fun s => thetaGenerator M (f s)) = 0
    rw [normalizedJacobian, map_smul, map_mul]
    change _ • (_ * (holomorphicAlgebra.jacobianDet6 fun s => thetaGenerator M (f s)).1 x) = 0
    rw [hEvalZero24, mul_zero, smul_zero]

private theorem exists_frame_jacobian_ne_zero {M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    ∃ f : Frame g M, frameJacobianForm M f ≠ 0 := by
  obtain ⟨K, -, hK⟩ := theta_lower_bound_exp g hL.pos3
  obtain ⟨C, hC, hCBound⟩ := hK M hL.scaled_adjoint_product_nonneg hL.theta_estimates
  obtain ⟨t, ht⟩ := siegel_coords_nonempty (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.reduction_of_genus_le le_rfl (symmetricMatrixOfCoords t) ht
  have hpos := lt_of_lt_of_le (mul_pos hC (Real.exp_pos _)) (hCBound _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, thetaFrameDeterminant M (Γ.act (symmetricMatrixOfCoords t)) f ≠ 0 := by
    by_contra! H
    rw [show thetaFrameDeterminant M (Γ.act (symmetricMatrixOfCoords t)) = 0 from funext H, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hκ⟩ := exists_siegelChart_point hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h1 := frameJacobianForm_apply M f x
  rw [h0, hκ, hx, one_pow, one_mul] at h1
  exact h1.symm

private theorem exists_frame_jacobian_ne_zero_large (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∃ f : Frame g M, frameJacobianForm M f ≠ 0 := by
  obtain ⟨c, M₀, hL⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hM hMPos10 h4 => exists_frame_jacobian_ne_zero (hL M hM hMPos10 h4)⟩

theorem ThetaNormalization.fiberEsymm_holomorphic_poly_growth {M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    ∀ (N : ThetaNormalization g M) (y : SiegelChartAlgebra g), y ∈ thetaGeneratorAlgebra g M →
      ∃ (δ : MvPolynomial (ExtendedSymmetricIndex g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.fiberValues y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.fiberEsymm y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.fiberEsymm y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  intro N y hy
  have halg : ∀ F ∈ thetaGeneratorAlgebra g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.normalizedGenerator)) F :=
    fun F hF => ThetaNormalization.isAlgebraic_of_admissible_level hL N F hF
  obtain ⟨δ₀, hδ₀, hDeltaBound⟩ := ThetaNormalization.exists_convergent_subseq_of_level hL N
  obtain ⟨C, D, hCD⟩ := ThetaNormalization.polynomial_growth_of_mem_theta_algebra hL N y hy
  obtain ⟨f, hf⟩ := exists_frame_jacobian_ne_zero hL
  obtain ⟨coordPolynomial, hQSpec16, hCoordPolynomialSpec⟩ := exists_poly_nonvanishing_jacobian N halg f hf
  obtain ⟨P, hP0, hPEvalZero, hNonzero31⟩ := exists_separable_annihilator N (halg y hy)
  obtain ⟨derivativePolynomial, hqd0, hDerivativePolynomialSpec⟩ := exists_poly_ne_zero_imp_ne_zero N (halg _ (eval₂_mem N P.derivative hy)) hNonzero31
  have hδ : δ₀ * P.leadingCoeff * derivativePolynomial * coordPolynomial ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hδ₀ (Polynomial.leadingCoeff_ne_zero.2 hP0)) hqd0) hQSpec16
  have hUf : ∀ w₀ : ExtendedSymmetricIndex g → ℂ, MvPolynomial.eval w₀ (δ₀ * P.leadingCoeff * derivativePolynomial * coordPolynomial) ≠ 0 →
      MvPolynomial.eval w₀ δ₀ ≠ 0 ∧ MvPolynomial.eval w₀ P.leadingCoeff ≠ 0 ∧
        MvPolynomial.eval w₀ derivativePolynomial ≠ 0 ∧ MvPolynomial.eval w₀ coordPolynomial ≠ 0 := by
    intro w₀ hw₀
    simp only [map_mul, mul_ne_zero_iff] at hw₀
    exact ⟨hw₀.1.1.1, hw₀.1.1.2, hw₀.1.2, hw₀.2⟩
  have hEvalAtWEq : ∀ w₀, N.fiberValues y w₀ = fiberValues2 (fun x i => (N.normalizedGenerator i).1 x) y.1 w₀ := fun w₀ =>
    Set.ext fun v => by simp only [ThetaNormalization.fiberValues, fiberValues2, Set.mem_ofPred_eq, funext_iff]
  have hU := is_connected_set_of_eval_ne_zero hδ
  obtain ⟨K, hK, hdiff⟩ := differentiableOn_esymm_fiberValues (fun x i => (N.normalizedGenerator i).1 x) y.1
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) hU.isPreconnected hU.nonempty P
    (fun x => by rw [← eval2_aeval_normCoord_apply N P y x, hPEvalZero]; rfl)
    (fun w₀ hw₀ h0 => (hUf w₀ hw₀).2.1 (by simpa [Polynomial.coeff_map] using congrArg (·.coeff P.natDegree) h0))
    (fun x hx => by rw [Polynomial.derivative_map, ← eval2_aeval_normCoord_apply N P.derivative y x]; exact hDerivativePolynomialSpec x (hUf _ hx).2.2.1)
    (fun x hx => by
      obtain ⟨r, ψ, hr, hPsiDomain, hPsiProperty, hψ⟩ := holomorphicAlgebra.exists_local_inverse_of_jacobian_ne_zero N.normalizedGenerator x (hCoordPolynomialSpec x (hUf _ hx).2.2.2)
      refine ⟨r, hr, fun v => holomorphicAlgebra.extend2 y (ψ v), fun v hWitness =>
        (holomorphicAlgebra.differentiable_at_extend y (hψ v hWitness).1).comp_differentiableWithinAt v (hPsiDomain v hWitness), ?_, ?_⟩
      · change holomorphicAlgebra.extend2 y (ψ fun i => (N.normalizedGenerator i).1 x) = y.1 x
        rw [hPsiProperty]
        exact holomorphicAlgebra.extend_apply2 y x
      · intro u hu
        obtain ⟨hu', hCoordEq⟩ := hψ u hu
        exact ⟨⟨ψ u, hu'⟩, funext hCoordEq, (holomorphicAlgebra.extend_apply2 y ⟨ψ u, hu'⟩).symm⟩)
    (fun w₀ hw₀ s hs => by
      obtain ⟨x₀, φ, hφ, hF⟩ := hDeltaBound w₀ (hUf w₀ hw₀).1 s hs
      exact ⟨x₀, funext fun i => tendsto_nhds_unique (hF _ (normCoord_mem_thetaGeneratorAlgebra N i))
        ((tendsto_pi_nhds.1 hs i).comp hφ.tendsto_atTop), φ, hφ, hF y hy⟩)
  have hfin : ∀ w₀, (fiberValues2 (fun x i => (N.normalizedGenerator i).1 x) y.1 w₀).Finite → (N.fiberValues y w₀).Finite :=
    fun w₀ hf => by rw [hEvalAtWEq]; exact hf
  have htf : ∀ w₀ (h1 : (N.fiberValues y w₀).Finite) (hf : (fiberValues2 (fun x i => (N.normalizedGenerator i).1 x) y.1 w₀).Finite),
      h1.toFinset = hf.toFinset := fun w₀ h1 hf => Finset.ext fun v => by
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, hEvalAtWEq]
  refine ⟨_, K, hδ, fun w₀ hw₀ => ?_, fun j => hdiff j _ fun w₁ _ hf => ?_, fun j => ?_⟩
  · obtain ⟨hf, hc⟩ := hK w₀ hw₀
    exact ⟨hfin w₀ hf, by rw [htf _ _ hf, hc]⟩
  · rw [ThetaNormalization.fiberEsymm, dite_eq_left (hfin w₁ hf), htf _ _ hf]
  · refine ⟨K.choose j * max C 0 ^ j, D * j, fun w₀ hw₀ => ?_⟩
    obtain ⟨hf, hc⟩ := hK w₀ hw₀
    rw [ThetaNormalization.fiberEsymm, dite_eq_left (hfin w₀ hf), htf _ _ hf]
    have hb : ∀ v ∈ hf.toFinset, ‖v‖ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
      intro v hWitness
      rw [Set.Finite.mem_toFinset] at hWitness
      obtain ⟨x, hx, rfl⟩ := hWitness
      calc ‖y.1 x‖ ≤ C * (1 + ‖fun i => (N.normalizedGenerator i).1 x‖) ^ D := hCD x
        _ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
          rw [show (fun i => (N.normalizedGenerator i).1 x) = w₀ from hx]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc _ ≤ (hf.toFinset.card.choose j : ℝ) * (max C 0 * (1 + ‖w₀‖) ^ D) ^ j := norm_esymm_le _ j hb
      _ = _ := by rw [hc, mul_pow, ← pow_mul, mul_assoc]

theorem ThetaNormalization.fiberEsymm_poly_growth_eventually (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : ThetaNormalization g M) (y : SiegelChartAlgebra g), y ∈ thetaGeneratorAlgebra g M →
      ∃ (δ : MvPolynomial (ExtendedSymmetricIndex g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.fiberValues y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.fiberEsymm y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.fiberEsymm y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  obtain ⟨c, M₀, hL⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hM hMPos10 h4 => ThetaNormalization.fiberEsymm_holomorphic_poly_growth (hL M hM hMPos10 h4)⟩

end ArithmeticCore.AbelianHeights2
