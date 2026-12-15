/- Reading edition
Computes the derivative at zero of the exponential of a scaled nilpotent direction, and
bounds the norm of a cube-nilpotent direction by C over t when its orbit ball stays in the
domain.
-/

import P.PureShimura.A.ArithmeticAutomorphismsOfDomain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Lattice5
open Matrix Complex Filter Topology Metric PureShimura2.L
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)
open PureShimura2.EntrywiseAnalyticAt.Y PureShimura2.N.ComplexStructureProjections
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain)
variable {D : Datum2}

theorem hasDerivAt_quadratic_zero (a b c : ℂ) : HasDerivAt (fun ζ : ℂ => a + ζ * b + ζ * ζ * c) b 0 :=
  ((((hasDerivAt_id' (0 : ℂ)).mul_const b).const_add a).add
    (((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' (0 : ℂ))).mul_const c)).congr_deriv (by simp)
theorem hasDerivAt_exp_smul_zero (Z : Vec2 D.n ℂ) : HasDerivAt (fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j) (fun i j => ad D.L ℂ Z i j) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    have : (fun ζ : ℂ => D.e2 (ζ • Z) i j) =
        fun ζ => (1 : SquareMatrix D.n ℂ) i j + ζ * ad D.L ℂ Z i j + ζ * ζ * (2⁻¹ * (ad D.L ℂ Z ^ 2) i j) := funext fun ζ => by
      rw [Datum2.e2, L.ad_smul, smul_pow]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    show HasDerivAt (fun ζ : ℂ => D.e2 (ζ • Z) i j) (ad D.L ℂ Z i j) 0
    rw [this]
    exact hasDerivAt_quadratic_zero _ _ _
theorem norm_le_div_of_exists_on_ball {C t : ℝ} (finalCost : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C) {Z : Vec2 D.n ℂ} (h3 : ad D.L ℂ Z ^ 3 = 0) (t0 : 0 < t)
    (h : ∀ ζ ∈ ball (0 : ℂ) t, ∃ p, movesTo D (D.e2 (ζ • Z)) D.y₀ p) : ‖D.pm D.y₀ *ᵥ Z‖ ≤ C / t := by
  have hE2Criterion := domain_automorphism_properties3
  have ga : ∀ ζ : ℂ, isAutomorphismMatrix D (D.e2 (ζ • Z)) := fun ζ => (hE2Criterion D).1 _ (by rw [L.ad_smul, smul_pow, h3, smul_zero])
  have hE2Analytic : ∀ p : ℂ, BoundedEntries (analyticAtSubalgebra p) fun ζ : ℂ => D.e2 (ζ • Z) := fun p => HasPolynomialCoordinates.e2 (vector_mem_analyticAt_iff.2 (analyticAt_id.smul analyticAt_const))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → Vec2 D.n ℂ, φ = fun ζ => D.co D.y₀ (chosenPoint D.y₀ (D.e2 (ζ • Z))) := ⟨_, rfl⟩
  have d : DifferentiableOn ℂ φ (ball 0 t) := fun ζ hζ => by
    rw [hφ]; exact (sigma_equivariant hE2Criterion hbMem base_point_mem_domain (hE2Analytic ζ) ga (movesTo_movedPoint (h ζ hζ))).2.2.differentiableAt.differentiableWithinAt
  have hE2ZeroSmul : D.e2 ((0 : ℂ) • Z) = 1 := by rw [zero_smul, e2_zero3]
  have hPhiZero : φ 0 = 0 := by rw [congrFun hφ 0, hE2ZeroSmul, chosenPoint_eq hE2Criterion base_point_mem_domain one_mem8 (movesTo_one_self base_point_mem_domain), coeff_monomial_sum_of_not_mem]
  have b := norm_deriv_le_div_of_mapsTo_ball d (R₂ := C) (fun ζ hζ => by
    rw [hPhiZero, mem_closedBall_zero_iff, congrFun hφ ζ]; exact finalCost _ (movesTo_movedPoint (h ζ hζ)).1) t0
  obtain ⟨Φ, hPhiCond, hPhiAux, k⟩ := hbMem D _ base_point_mem_domain _ base_point_mem_domain
  have hE2ZeroMatrix : (fun i j => D.e2 ((0 : ℂ) • Z) i j) = (1 : SquareMatrix D.n ℂ) := hE2ZeroSmul
  have hTendsto := (hasDerivAt_exp_smul_zero Z).continuousAt.tendsto
  rw [hE2ZeroMatrix] at hTendsto
  have ev : φ =ᶠ[𝓝 0] Φ ∘ fun (ζ : ℂ) i j => D.e2 (ζ • Z) i j := (hTendsto.eventually (k _ univ_mem)).mono fun ζ hζ => by
    obtain ⟨y, -, hYRel, hYAux⟩ := hζ (ga ζ)
    rw [congrFun hφ ζ, chosenPoint_eq hE2Criterion base_point_mem_domain (ga ζ) hYRel]
    exact hYAux
  rw [ev.deriv_eq, (hPhiCond.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ (hasDerivAt_exp_smul_zero Z) hE2ZeroMatrix.symm).deriv] at b
  exact (congrArg norm (hPhiAux Z rfl)).symm.trans_le b

end PureShimura2.Z.Lattice5
