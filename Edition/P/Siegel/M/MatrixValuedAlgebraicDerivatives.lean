/- Reading edition
Proves dual-functional criteria for subspace membership, analyticity and algebraicity of
functionals of matrix functions, and that derivatives stay in subspaces, then combines
these for matrix-valued algebraic functions.
-/

import Mathlib
import P.Siegel.L.LieAlgebraBoundAssembly
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Siegel2.AnalyticUniformization

private lemma dual_eq_sum_single {n : Type} [Fintype n] [DecidableEq n]
    (f : Module.Dual ℂ (Matrix n n ℂ)) (M : Matrix n n ℂ) :
    f M = ∑ p, ∑ q, f (Matrix.single p q 1) * M p q := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show Matrix.single p q (M p q) = M p q • Matrix.single p q (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma mem_of_dual_annihilator {n : Type} [Fintype n] (S : Submodule ℂ (Matrix n n ℂ))
    (M : Matrix n n ℂ) (h : ∀ f : Module.Dual ℂ (Matrix n n ℂ), (∀ x ∈ S, f x = 0) → f M = 0) :
    M ∈ S := by
  by_contra hM
  obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hM inferInstance
  refine hf (h f fun x hx => ?_)
  have hx' : f x ∈ S.map f := Submodule.mem_map_of_mem hx
  rwa [hS, Submodule.mem_bot] at hx'

private lemma analyticOn_dual_comp {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (F : (d → ℂ) → Matrix n n ℂ) (s : Set (d → ℂ)) (hF : matrixAnalyticOn ℂ F s)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : AnalyticOnNhd ℂ (fun w => f (F w)) s := by
  have e : (fun w => f (F w)) = fun w => ∑ p, ∑ q, f (Matrix.single p q 1) * F w p q :=
    funext fun w => dual_eq_sum_single f (F w)
  rw [e]
  exact Finset.analyticOnNhd_fun_sum _ fun p _ => Finset.analyticOnNhd_fun_sum _ fun q _ =>
    analyticOnNhd_const.mul (hF p q)

private lemma algebraic_dual_comp {d n : Type} [Fintype n] [DecidableEq n] (h0 : hPos13)
    (D : Set (d → ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (hF : ∀ p q, isAlgebraicFunction D fun w => F w p q)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : isAlgebraicFunction D fun w => f (F w) := by
  have h := (h0 (d → ℂ) d D id).1 (n × n) (fun w k => F w k.1 k.2)
    (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q))
    (fun k => hF k.1 k.2)
  have e : (fun w => f (F w)) = fun w => MvPolynomial.eval (fun k : n × n => F w k.1 k.2)
      (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q)) := by
    funext w
    rw [dual_eq_sum_single f (F w)]
    simp [map_sum]
  unfold isAlgebraicFunction
  rw [e]
  exact h

private lemma derivative_mem_of_eventually_mem {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (S : Submodule ℂ (Matrix n n ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (w v : d → ℂ)
    (hF : matrixAnalyticOn ℂ F {w}) (hS : ∀ᶠ y in 𝓝 w, F y ∈ S) : hNoPrimeFactor ℂ F w v ∈ S := by
  refine mem_of_dual_annihilator S _ fun f hf => ?_
  have hd : ∀ p q, HasFDerivAt (fun y => F y p q) (fderiv ℂ (fun y => F y p q) w) w :=
    fun p q => ((hF p q) w rfl).differentiableAt.hasFDerivAt
  have hsum : HasFDerivAt (fun y => f (F y))
      (∑ p, ∑ q, f (Matrix.single p q 1) • fderiv ℂ (fun y => F y p q) w) w := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun q _ => (hd p q).const_mul (f (Matrix.single p q 1))
    convert h using 1
    funext y
    exact dual_eq_sum_single f (F y)
  have hCompDerivZero : HasFDerivAt (fun y => f (F y)) (0 : (d → ℂ) →L[ℂ] ℂ) w :=
    (hasFDerivAt_const 0 w).congr_of_eventuallyEq (hS.mono fun y hy => hf _ hy)
  have h2 := congrArg (fun L : (d → ℂ) →L[ℂ] ℂ => L v) (hsum.unique hCompDerivZero)
  rw [dual_eq_sum_single]
  simpa [hNoPrimeFactor] using h2

private lemma span_commutator_closed {n : Type} [Fintype n] (s : Set (Matrix n n ℂ))
    (h : ∀ x ∈ s, ∀ y ∈ s, x * y - y * x ∈ Submodule.span ℂ s) : isLieSubalgebra (Submodule.span ℂ s) := by
  have h1 : ∀ x ∈ s, ∀ y ∈ Submodule.span ℂ s, x * y - y * x ∈ Submodule.span ℂ s := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz =>
      convert add_mem hy hz using 1
      noncomm_ring
    | smul r y _ hy =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r hy
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => exact h1 x hx y hy
  | zero => simp
  | add x z _ _ hx hz =>
    convert add_mem hx hz using 1
    noncomm_ring
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ r hx

theorem matrix_differential_assembly_proof : logDerivLieAlgebraFromInputs := by
  intro h0 h1 hA hB hC d n _ _ _ _ c a Δ D hCSpec hc hDetAux hHouseOneLe hClosedB
  obtain ⟨hom, hHomSpec, hchain⟩ := hA d n c D hCSpec.isOpenDomain hc hDetAux
  have hDerivSumZero : ∀ u ∈ Δ, ∑ i, deriv (fun t => a t i) u • logDeriv2 c i (a u) = 0 := by
    intro u hu
    have e := hchain a u (hCSpec.hAnalytic2 u hu) (hCSpec.maps hu)
    rw [hHouseOneLe u hu, mul_one] at e
    rw [← e]
    ext p q
    have hc1 : (fun t => c (a t) p q) =ᶠ[𝓝 u] fun _ => (1 : Matrix n n ℂ) p q :=
      Filter.eventually_of_mem (hCSpec.isOpen.mem_nhds hu) fun t ht => congrFun (congrFun (hHouseOneLe t ht) p) q
    simp only [hNoPrimeFactor, Matrix.of_apply, Matrix.zero_apply]
    rw [hc1.fderiv_eq]
    simp
  obtain ⟨baseParam, hu2, K, μ, hμ, hLocalSpan⟩ := hB d n (logDeriv2 c) a Δ D hCSpec hom hClosedB
  have hBaseMemD : a baseParam ∈ D := hCSpec.maps hu2
  have hΔ : ∀ᶠ u in 𝓝 baseParam, u ∈ Δ := hCSpec.isOpen.mem_nhds hu2
  have hEventuallyMemSpan : ∀ᶠ u in 𝓝 baseParam, ∀ j, logDeriv2 c j (a u) ∈
      Submodule.span ℂ (Set.range fun i => logDeriv2 c i (a baseParam)) := by
    refine hC d n (logDeriv2 c) a baseParam K μ (hCSpec.hAnalytic2 baseParam hu2)
      (fun i p q => (hom i p q).mono (Set.singleton_subset_iff.2 hBaseMemD)) hμ hLocalSpan ?_
    filter_upwards [hΔ] with u hu
    refine ⟨hDerivSumZero u hu, fun j => ?_⟩
    have hBlockAtU := hHomSpec (a u) (hCSpec.maps hu)
    calc ∑ i, deriv (fun t => a t i) u •
          (hNoPrimeFactor ℂ (logDeriv2 c j) (a u) (Pi.single i 1) - hNoPrimeFactor ℂ (logDeriv2 c i) (a u) (Pi.single j 1))
        = ∑ i, deriv (fun t => a t i) u •
          (logDeriv2 c i (a u) * logDeriv2 c j (a u) - logDeriv2 c j (a u) * logDeriv2 c i (a u)) :=
          Finset.sum_congr rfl fun i _ => by rw [hBlockAtU i j]
      _ = (∑ i, deriv (fun t => a t i) u • logDeriv2 c i (a u)) * logDeriv2 c j (a u) -
          logDeriv2 c j (a u) * ∑ i, deriv (fun t => a t i) u • logDeriv2 c i (a u) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_sub, smul_mul_assoc, mul_smul_comm]
      _ = 0 := by rw [hDerivSumZero u hu, zero_mul, mul_zero, sub_zero]
  have hBlockMemBaseSpan : ∀ w ∈ D, ∀ j, logDeriv2 c j w ∈ Submodule.span ℂ (Set.range fun i => logDeriv2 c i (a baseParam)) := by
    intro w hw j
    refine mem_of_dual_annihilator _ _ fun f hf => ?_
    refine (h1 d).1 D (fun w => f (logDeriv2 c j w)) a baseParam hCSpec.isOpenDomain hCSpec.conv.isPreconnected
      (analyticOn_dual_comp (logDeriv2 c j) D (hom j) f) (algebraic_dual_comp h0 D (logDeriv2 c j) (hClosedB j) f)
      (hCSpec.ind baseParam hu2) ?_ w hw
    filter_upwards [hEventuallyMemSpan, hΔ] with u hn hu
    exact ⟨hCSpec.maps hu, hf _ (hn j)⟩
  have hDerivMemSpan : ∀ i j, hNoPrimeFactor ℂ (logDeriv2 c j) (a baseParam) (Pi.single i 1) ∈
      Submodule.span ℂ (Set.range fun i => logDeriv2 c i (a baseParam)) := fun i j =>
    derivative_mem_of_eventually_mem _ _ _ _ (fun p q => (hom j p q).mono (Set.singleton_subset_iff.2 hBaseMemD))
      (Filter.eventually_of_mem (hCSpec.isOpenDomain.mem_nhds hBaseMemD) fun y hy => hBlockMemBaseSpan y hy j)
  refine ⟨baseParam, hu2, hDerivSumZero baseParam hu2, span_commutator_closed _ ?_, hBlockMemBaseSpan⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [← hHomSpec _ hBaseMemD i j]
  exact sub_mem (hDerivMemSpan i j) (hDerivMemSpan j i)

end Siegel2.AnalyticUniformization
