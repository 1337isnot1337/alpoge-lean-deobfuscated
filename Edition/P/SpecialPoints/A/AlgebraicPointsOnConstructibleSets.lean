/- Reading edition
Shows finiteness of bounded polynomials, algebraicity of bounded height numbers, and local
structure of constructible sets, deriving the curve statement and vanishing on algebraic
points.
-/

import P.SpecialPoints.N.NonconstantRatioCurveStatement
import P.SpecialPoints.P.PolynomialFiberCountabilityLemmas
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.A.AlgebraicLocalUniformization
import P.PureShimura.C.ChartActionsAndCutoffSums

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.Closure3.ThetaConstants
open MvPolynomial Filter Topology Metric K PureShimura2.Z
open Siegel2.F (AlgNumbers)
variable {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {b : σ → ℂ}

theorem finite_set_of_bounded_polynomials2 (R : ℕ) : {P : MvPolynomial σ ℂ | productCoeff R P}.Finite := by
  classical
  exact ((Set.Finite.pi' fun _ : polynomialGrowthLiftSubring σ R => CongruenceOrbitProjectors.finite_bounded_algebraic R).image normalize_permutation_endpoints).subset fun P h => ⟨fun m => P.coeff (normExponent m), fun m => h.2 _, polynomial_of_coeffs_eq_self2 h.1⟩
theorem hDegBound7 {z : ℂ} (h : flagWeightsSatisfy R z) : z ∈ AlgNumbers := let ⟨P, a, _, _, e⟩ := h
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, a, e⟩)
omit [Fintype σ] in
theorem conicParam (b : σ → ℂ) : b ∈ combinedVector b := (zeroLocus_span _).ge fun _ p => p.2
theorem eventually_mem_combinedVector_imp (h : coeffBound2 R S) (s : S b) : ∀ᶠ y in 𝓝 b, y ∈ combinedVector b → S y := by
  obtain ⟨f, e⟩ : ∃ f : FiniteCoords.ι ℂ (σ → ℂ) → σ, ∀ y : σ → ℂ, FiniteCoords.e (K := ℂ) y = y ∘ f := ⟨Prod.fst, fun _ => funext fun _ => rfl⟩
  replace e : ∀ (y : σ → ℂ) P, ev (K := ℂ) y P = eval y (rename f P) := fun y P => by rw [ev, e, eval_rename]
  have : ∀ᶠ y in 𝓝 b, ∀ P ∈ {P | productCoeff R P}, ∀ Q ∈ {P | productCoeff R P},
      eval b (rename f P) ≠ eval b (rename f Q) → eval y (rename f P) ≠ eval y (rename f Q) :=
    (eventually_all_finite (finite_set_of_bounded_polynomials2 R)).2 fun P _ => (eventually_all_finite (finite_set_of_bounded_polynomials2 R)).2 fun Q _ => eventually_imp_distrib_left.2
      fun n => (isOpen_ne_fun (MvPolynomial.continuous_eval _) (MvPolynomial.continuous_eval _)).mem_nhds n
  filter_upwards [this] with y k m
  refine h () b () y (fun P Q p q => ?_) s
  change ev b P = ev b Q ↔ ev y P = ev y Q
  rw [e, e, e, e]
  refine ⟨fun u => sub_eq_zero.1 ((map_sub _ _ _).symm.trans (m _ (Ideal.subset_span ⟨fun i => ?_, (map_sub _ _ _).trans (sub_eq_zero.2 u)⟩))),
    fun u => by_contra fun n => k P p Q q n u⟩
  rw [coeff_sub]
  exact sub_mem (coeff_rename_mem_subfield _ (fun j => hDegBound7 (p.2 j)) i) (coeff_rename_mem_subfield _ (fun j => hDegBound7 (q.2 j)) i)

theorem polynomial_fiber_bounds : nonconstantRatioHasCurve := fun σ _ R S P Q _ h n => by_contra fun c => n (by
  have : Countable AlgNumbers := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1 : (AlgNumbers : Set ℂ).Countable)
  have d : ∀ (T : MvPolynomial σ ℂ) y, DifferentiableAt ℂ (eval · T) y := fun T y =>
    (AnalyticOnNhd.eval_mvPolynomial T y trivial).differentiableAt
  refine (countable_image_of_locally_const_on_fibers (B := {b | S b ∧ eval b Q ≠ 0}) (g := fun b => eval b P / eval b Q) (τ := combinedVector) (matrixCentralizer AlgNumbers) fun b m => ?_).mono
    (by rintro z ⟨b, u, v, e⟩; exact ⟨b, ⟨u, v⟩, (eq_div_of_mul_eq v e).symm⟩)
  obtain ⟨s, I, bs⟩ := Place2.exists_transcendence_basis b
  obtain ⟨f, hfSpec, H⟩ := A.filteredWindow s σ b I bs
  obtain ⟨β, ⟨hBetaMem, e1⟩, e2, -⟩ := H b (conicParam b) hfSpec
  have e := e2.self_of_nhds (conicParam b)
  have t : Tendsto β (𝓝 (b ∘ I)) (𝓝 b) := by have := hBetaMem.continuousAt.tendsto; rwa [← e] at this
  have k := constantLift (β := β) (w₀ := b ∘ I) (g := fun b => eval b P / eval b Q) (T := fun b => S b ∧ eval b Q ≠ 0) (by
      filter_upwards [hBetaMem.eventually_analyticAt, e1, t.eventually (eventually_mem_combinedVector_imp h m.1), t.eventually ((d Q b).continuousAt.eventually_ne m.2)]
        with w a1 a2 a3 hMulLeftLe using ⟨a1.differentiableAt, a3 a2.1, hMulLeftLe⟩)
    (fun y u => by simp only [div_eq_mul_inv]; exact (d P y).mul ((d Q y).inv u.2))
    fun x u v => by_contra fun z => c ⟨x, u, fun t a => (v t a).1, (v 0 (mem_ball_self one_pos)).2, z⟩
  filter_upwards [e2, (show Continuous fun y : σ → ℂ => y ∘ I by fun_prop).continuousAt.eventually k] with y a1 a2 u
  rwa [← a1 (u ▸ conicParam y), ← e] at a2)

theorem growthBound_scale : boundedPointVanishingCriterion := fun σ _ R S P b n h d z x s => by
  classical
  have : levelPowerOperator (hFrame7 b) (Fintype.card σ) 0 := ⟨n⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 b) h).comp
  obtain ⟨xs, hx⟩ := exists_finite_linear_vanishing_test (μ := polynomialGrowthLiftSubring σ R) (fun x m => ∏ i, x i ^ (m i).1) s
  have c := le_ack_six_of_scale_bound b (lexKey ℂ (polynomialGrowthLiftSubring σ R → σ → ℂ))
  obtain ⟨⟨hBaseProp, ⟨a, e⟩, q⟩, -⟩ := everyAtom.complex_fiber_witnesses Unit (polynomialGrowthLiftSubring σ R → σ → ℂ) _ (Setup6.hundred_le_lam b) (le_ack_six_of_scale_bound b _) c (fun _ p => (∀ m, S (p.2 m)) ∧
    ∀ c : polynomialGrowthLiftSubring σ R → ℂ, (∀ m, eval (p.2 m) (normalize_permutation_endpoints c) = 0) → ∀ x, S x → eval x (normalize_permutation_endpoints c) = 0) (predicate_bound_ack_six b) () () xs (by simpa only [eval_polynomial_of_coeffs] using hx)
  have al := everyAtom.coordinate_height_transfer.1 Unit _ _ (Setup6.hundred_le_lam (Setup6.hundred_le_lam b)) (Setup6.standardProductBasis (le_ack_six_of_scale_bound b _)) (Setup6.standardProductBasis c) () hBaseProp (·.elim) q
  rw [Setup6.A_comp_eq_add, Setup6.A_comp_eq_add] at al
  have := e (fun m => P.coeff (normExponent m))
  rw [polynomial_of_coeffs_eq_self2 d] at this
  exact this (fun m => z _ (a m) fun j => AlgebraicHeight.alg_bound_mono (al (m, j)) (Setup6.up le_rfl)) x s

end PureShimuraBounds2.Closure3.ThetaConstants
