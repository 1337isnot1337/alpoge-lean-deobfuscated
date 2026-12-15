/- Reading edition
Proves reduction constants, a projective generation threshold, homogeneous algebraic
relations, pole approximation and torsion coordinate bounds for theta function maps on the
Siegel upper half space.
-/

import P.Siegel.S.SiegelReducedCoordinateBounds
import P.Siegel.T.ThetaTorsionDensityAndFiberRelation
import P.AbelianHeights.Q.QuasiPeriodicPullbackLevelBoundPart2
import P.AbelianHeights.E.ExplicitThetaProductSpanningThresholdPart2
import P.AbelianHeights.T.ThetaTailDominanceEstimatePart2
import P.AbelianHeights.T.TorsionVanishingOfThetaRelations

set_option autoImplicit false

noncomputable section
namespace Siegel2.N
open Siegel2.Relations2 ArithmeticCore.AbelianHeights2 Matrix Complex MvPolynomial

theorem siegel_reduction_constant_holds : FaltingsHeightBounds.SiegelReductionConstant fun g => 1 / (reduce2 g : ℝ) := fun g =>
  ⟨by have := siegelConstant_pos g; positivity, fun τ hτ => by
    obtain ⟨γ, h⟩ := exists_reduced_translate τ hτ
    obtain ⟨hs, r1, r2, hRBound, hRSpec⟩ := reduced_coordinate_bound h
    exact ⟨γ.1, γ.2, r1, fun i j => le_min (r2 i j) (by have := r2 j i; rwa [hs.1.apply i j] at this), hRBound, hRSpec⟩⟩

theorem thetaGenerationLevel_pos (g : ℕ) : 0 < thetaGenerationLevel g := Nat.succ_pos _

theorem theta_generation_threshold_holds : FaltingsHeightBounds.UniformProductSpanLevel thetaGenerationLevel := by
  have h := level_bound_assembly _ _ symplectic_action_well_defined siegel_reduction_constant_holds
    (explicit_theta_product_span_threshold _ theta_characteristic_analytic_laws theta_functions_spanned_by_basis theta_product_addition_formula2 theta_tail_bound)
    theta_level_transformation3
  intro g a b ha hb
  have hr : (reduce2 g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (siegelConstant_pos g).ne'
  have hle : max (⌈2 * (((g : ℝ) + 3 * ((g : ℝ) + 1)) / (1 / (reduce2 g : ℝ)) ^ 2)⌉₊ + 1) 1 ≤ thetaGenerationLevel g :=
    max_le (Nat.succ_le_succ (Nat.ceil_le.2 (le_of_eq (by push_cast; field_simp; ring)))) (thetaGenerationLevel_pos g)
  exact h g a b (hle.trans ha) (hle.trans hb)

theorem theta_functions_generate_level (g n : ℕ) (hn : n = thetaGenerationLevel g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ k : ℕ,
    ∀ F, isThetaFunctionOfLevel ((k + 1) * (2 * n) ^ 2) τ F → DegreeCompatible (2 * n) (k + 1) τ F := by
  have h := theta_generation_threshold_holds g
  rw [← hn] at h
  obtain ⟨N₀, rfl⟩ : ∃ N₀, n = N₀ + 1 := ⟨_, hn⟩
  intro τ hτ
  have hle : N₀ + 1 ≤ (2 * (N₀ + 1)) ^ 2 := by nlinarith
  have h1 : ∀ F, isThetaFunctionOfLevel ((2 * (N₀ + 1)) ^ 2) τ F → DegreeCompatible (2 * (N₀ + 1)) 1 τ F := fun F hF =>
    degree_compatible_of_mem_span (by rintro _ ⟨u, rfl⟩; exact theta_char_degree_compatible_one (by omega) hτ u)
      (theta_functions_spanned_by_basis g _ τ (by positivity) hτ F hF)
  intro k
  induction k with
  | zero => intro F hF; rw [zero_add, one_mul] at hF; exact h1 F hF
  | succ k ih =>
    intro F hF
    rw [add_mul (k + 1), one_mul] at hF
    refine degree_compatible_of_mem_span ?_ (h _ _ (hle.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))) hle τ hτ F hF)
    rintro _ ⟨f, f', hf, hf', rfl⟩
    obtain ⟨P, hP, e⟩ := ih f hf
    obtain ⟨Q, hQ, e'⟩ := h1 f' hf'
    exact ⟨P * Q, hP.mul hQ, fun w => by simp [e, e']⟩

theorem theta_map_pole_approximation (g n : ℕ) (en : n = thetaGenerationLevel g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ConeMap.StructuralData (thetaVector (2 * n) τ) := by
  have h := theta_functions_generate_level g n en
  have hn : 0 < n := en ▸ thetaGenerationLevel_pos g
  intro τ hτ
  have hN : 0 < 2 * n := by omega
  have hN' : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hd := fun c => theta_series_differentiable g (2 * n) τ c hτ
  refine ⟨?_, fun z s v hWitness => ?_, fun w a b => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := thetaSeries_contDiff_joint g (2 * n) τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : SymmetricIndex g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, perturbedPeriod, thetaVector] using this
  · have hl := Fintype.linearIndependent_iff.1 (ArithmeticCore.AbelianHeights2.ThetaNonvanishing3.theta_derivatives_linearIndependent g (2 * n) τ z hN ⟨n, rfl⟩ hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← hWitness]
        congr 1
        ext c
        have e1 : fderiv ℂ (thetaVector (2 * n) τ) z v c =
            fderiv ℂ (fun w => thetaSeries (2 * n) τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => thetaSeries (2 * n) τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] ThetaCharacteristic g (2 * n) → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩
  · obtain ⟨P, hP, e⟩ := h τ hτ 7
      (fun x => thetaSeries (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x - w) a *
        thetaSeries (2 * n) τ ((2 * (2 * n : ℕ) : ℂ) • x + w) b)
      ⟨((hd a).comp (by fun_prop)).mul ((hd b).comp (by fun_prop)), fun m x => ⟨by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, thetaSeries_periodic_lattice hN hτ.1], by
        simp only [smul_add, add_sub_right_comm, add_right_comm _ _ w, thetaSeries_quasiperiodic_tau hN hτ.1]
        rw [mul_mul_mul_comm, ← exp_add]
        congr 2
        simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        push_cast; ring⟩⟩
    refine ⟨fun x => eval x P, ⟨P, hP, fun _ => rfl⟩, fun z => ?_⟩
    have := e (((2 * n : ℕ) : ℂ)⁻¹ • z)
    simp only [smul_smul, mul_assoc, mul_inv_cancel₀ hN', mul_one, one_smul] at this
    exact this

theorem exists_homogeneous_theta_relation2 (g N n : ℕ) (hN : 0 < N) (hn : n = ((g + 1) * N ^ 2) ^ g) : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
    ∀ W : (ThetaCharacteristic g N → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ,
      ∃ F : MvPolynomial (Option (Option (Fin g))) ℂ, F ≠ 0 ∧ F.IsHomogeneous ((g + 1) * n) ∧
        ∀ z, eval (W (thetaVector N τ z)) F = 0 := by
  classical
  have hNPos : 0 < n := by rw [hn]; positivity
  intro τ hτ W
  let d : (Option (Fin g) → Fin (n + 1)) → Option (Option (Fin g)) →₀ ℕ := fun e =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim ((g + 1) * n - ∑ j, (e j : ℕ)) fun j => e j
  have hdi : Function.Injective d := fun e e' h => funext fun j => Fin.ext (by
    simpa [d] using DFunLike.congr_fun h (some j))
  have hMonomialHomogeneous : ∀ e, (monomial (d e) (1 : ℂ)).IsHomogeneous ((g + 1) * n) := by
    intro e
    refine isHomogeneous_monomial _ ?_
    have hle : ∑ j, (e j : ℕ) ≤ (g + 1) * n := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j => (e j : ℕ)) n fun j _ => Nat.lt_succ_iff.1 (e j).2
      simpa using this
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    exact Nat.sub_add_cancel hle
  have hb := theta_polynomial_finrank_bound g N ((g + 1) * n) τ hN (by positivity) hτ
  generalize thetaVector N τ = φ at hb ⊢
  clear_value d
  set V := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ | ∃ G : MvPolynomial (ThetaCharacteristic g N) ℂ,
    G.IsHomogeneous ((g + 1) * n) ∧ f = fun z => eval (φ z) G} with hV
  let Λ : MvPolynomial (ThetaCharacteristic g N) ℂ →ₗ[ℂ] (Fin g → ℂ) → ℂ :=
    { toFun := fun G z => eval (φ z) G
      map_add' := fun G H => funext fun z => by simp
      map_smul' := fun c G => funext fun z => by simp [smul_eval] }
  have hfin : FiniteDimensional ℂ V := by
    refine Submodule.finiteDimensional_of_le
      (S₂ := (restrictTotalDegree (ThetaCharacteristic g N) ℂ ((g + 1) * n)).map Λ) (Submodule.span_le.2 ?_)
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, (mem_restrictTotalDegree _ _ _).2 hG.totalDegree_le, rfl⟩
  have hmem : ∀ e, (fun z => eval (W (φ z)) (monomial (d e) (1 : ℂ))) ∈ V := by
    intro e
    obtain ⟨P, hP, hPEq⟩ := ConeMap.isForm_comp_linear (hMonomialHomogeneous e) W
    refine Submodule.subset_span ⟨P, hP, ?_⟩
    funext z
    exact hPEq (φ z)
  obtain ⟨f, hf⟩ : ∃ f : (Option (Fin g) → Fin (n + 1)) → V,
      ∀ e z, (f e).1 z = eval (W (φ z)) (monomial (d e) (1 : ℂ)) := ⟨fun e => ⟨_, hmem e⟩, fun _ _ => rfl⟩
  have hnl : ¬ LinearIndependent ℂ f := by
    intro hl
    have h1 := hl.fintype_card_le_finrank.trans hb
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option] at h1
    have h2 : ((g + 1) * n * N ^ 2) ^ g = n ^ (g + 1) := by
      rw [mul_right_comm, mul_pow, ← hn, pow_succ']
    rw [h2] at h1
    exact absurd h1 (not_le.2 (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (Nat.succ_ne_zero g)))
  obtain ⟨c, hc, e₀, he₀⟩ := Fintype.not_linearIndependent_iff.1 hnl
  refine ⟨∑ e, C (c e) * monomial (d e) 1, fun h0 => he₀ ?_,
    IsHomogeneous.sum _ _ _ fun e _ => (hMonomialHomogeneous e).C_mul _, fun z => ?_⟩
  · have := congrArg (fun P : MvPolynomial (Option (Option (Fin g))) ℂ => P.coeff (d e₀)) h0
    simpa [coeff_sum, coeff_monomial, hdi.eq_iff] using this
  · have := congrFun (congrArg Subtype.val hc) z
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hf,
      Submodule.coe_zero, Pi.zero_apply] at this
    simp only [map_sum, map_mul, eval_C]
    exact this

theorem theta_map_torsion_coordinates (g N K : ℕ) (hN : 0 < N) (h2 : 2 ∣ N) : ∀ M : ℕ, 0 < M → N * K.factorial ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ConeMap.HasDenseRange (thetaVector N τ) (activeTorusProduct τ M) K := by
  let m : ℕ → ℕ := fun k => N * (k + 1).factorial
  have hm : ∀ k, 0 < m k := fun k => Nat.mul_pos hN (Nat.factorial_pos _)
  have h := fun k => ThetaNonvanishing3.homogeneous_vanishing_on_torsion_extends g N (k + 1) hN h2
  intro M hM hd τ hτ k hk G hG hWitness z
  cases k with
  | zero =>
    have h1 := hG.smul_eq_pow_mul 0 (thetaVector N τ z)
    have h2 := hG.smul_eq_pow_mul 0 (thetaVector N τ (activeTorusProduct τ M 0))
    rw [zero_smul, pow_zero, one_mul] at h1 h2
    rw [← h1, h2, hWitness]
  | succ k =>
    obtain ⟨P, hP, e⟩ := hG
    obtain ⟨l, hl⟩ : m k ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial hk)).trans hd
    rw [e]
    refine h k τ P hτ hP (fun p q => ?_) z
    have hCastLNeZero : (l : ℂ) ≠ 0 := by
      rintro h0
      rw [Nat.cast_eq_zero.1 h0] at hl
      omega
    have hm0 : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hm k).ne'
    have : activeTorusProduct τ M (l • (p, q)) = scaledPeriodVector τ (m k) p q := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
      show (l : ℂ) • (M : ℂ)⁻¹ • periodVector2 τ p q = (m k : ℂ)⁻¹ • periodVector2 τ p q
      rw [smul_smul, hl]
      congr 1
      push_cast; field_simp
    show eval (thetaVector N τ (scaledPeriodVector τ (m k) p q)) P = 0
    rw [← this, ← e]
    exact hWitness _

theorem exists_congruence_symplectic_of_level (g M : ℕ) (hM : 0 < M) (hDivMod2 : levelConstant2 g ∣ M) (τ τ' : CoordinateFamily g) (hτ : sourceSiegel τ) (hτ' : sourceSiegel τ')
    (hAllZ : ProjectivelyEqualThetaConstants M τ τ') :
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsCongruentToIdentity (M * 2) γ ∧ τ' = siegelAction γ τ := by
  obtain ⟨n, en⟩ : ∃ n, n = thetaGenerationLevel g := ⟨_, rfl⟩
  have hn : 0 < n := en ▸ thetaGenerationLevel_pos g
  have hEnSpec := theta_map_pole_approximation g n en
  have hN : 0 < 2 * n := by omega
  have hrel := exists_homogeneous_theta_relation2 g (2 * n) _ hN rfl
  have hden := theta_map_torsion_coordinates g (2 * n) (generatedScoreLowerBound g) hN ⟨n, rfl⟩
  have hmM : 2 * n * (generatedScoreLowerBound g).factorial ∣ M := by rw [en]; exact hDivMod2
  have hNM : 2 * n ∣ M := (dvd_mul_right _ _).trans hmM
  have h2 : 2 ∣ M := (dvd_mul_right _ _).trans hNM
  have eK : generatedScoreLowerBound g = Fintype.card (ThetaCharacteristic g (2 * n)) * ((g + 1) * ((g + 1) * (2 * n) ^ 2) ^ g) +
      (g + 1) * ((g + 1) * (2 * n) ^ 2) ^ g + 16 := by
    rw [generatedScoreLowerBound, ← en, add_mul, one_mul, two_mul g, pow_add]
    simp
  obtain ⟨R, b, hR⟩ := ConeMap.exists_affine_projective_equivalence (κ := Option (Fin g)) (hEnSpec τ hτ) (hEnSpec τ' hτ') (activeTorusProduct τ M) (activeTorusProduct τ' M)
    (by simp [add_comm]) (hrel τ hτ) (by omega) (by omega) (by omega) (hden M hM hmM τ hτ) (hden M hM hmM τ' hτ')
    fun a => by
      obtain ⟨s, hs, e⟩ := theta_torsion_projective_invariance g (2 * n) M τ τ' a.1 a.2 hM hNM hτ.1 hτ'.1 hAllZ
      refine ⟨s⁻¹, inv_ne_zero hs, ?_⟩
      show thetaVector (2 * n) τ (scaledPeriodVector τ M a.1 a.2) =
        s⁻¹ • thetaVector (2 * n) τ' (scaledPeriodVector τ' M a.1 a.2)
      rw [e, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hF : ∀ z, ProjectivelyEqualThetaVectors 2 τ τ' z
      (LinearMap.toMatrix' (R : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ) *ᵥ z + b) := by
    intro z
    obtain ⟨s, hs, e⟩ := hR z
    refine ⟨s, hs, funext fun c => ?_⟩
    obtain ⟨c', hc'⟩ := nonempty_lift_int hn c
    have := congrFun e c'
    simp only [thetaVector, Pi.smul_apply, hc'] at this
    rw [LinearMap.toMatrix'_mulVec]
    exact this
  refine torsion_preserving_map_symplectic theta_translation_formula ThetaNonvanishing3.theta_values_not_all_zero
    (level_two_affine_theta_periods theta_series_differentiable ThetaNonvanishing3.theta_values_not_all_zero
      ThetaNonvanishing3.theta_level_two_equiv_translate_proof theta_translation_formula nonvanishing_quasiperiodic_exp_quadratic)
    g M τ τ' _ b hM h2 hτ hτ' hF fun p q => ?_
  obtain ⟨κ₁, hκ₁, e₁⟩ := hF (scaledPeriodVector τ M p q)
  obtain ⟨κ₂, hκ₂, e₂⟩ := theta_torsion_projective_invariance g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 hAllZ
  rw [Nat.cast_ofNat]
  refine ThetaNonvanishing3.theta_level_two_equiv_translate_proof g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
  rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]

end Siegel2.N
