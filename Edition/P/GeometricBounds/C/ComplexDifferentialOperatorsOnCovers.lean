/- Reading edition
Uses local section identities and complex calculus to prove smoothness, weak closedness,
support preservation, divergence linearity, and Levi form addition on covers.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace chart_primality_step

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Hyperbolic2 (ComplexVec exists_conjugating wirtingerDbar restrictToVar leviForm2 isTestFunctionOn)

variable {n : ℕ}

theorem dbar_deriv_congr_of_eventuallyEq {f g : ComplexVec n → ℂ} {y : ComplexVec n} (h : f =ᶠ[𝓝 y] g) (v : ComplexVec n) :
    wirtingerDbar f y v = wirtingerDbar g y v := by
  unfold Hyperbolic2.wirtingerDbar; rw [h.fderiv_eq]

theorem wirtinger_deriv_congr_of_eventuallyEq {f g : ComplexVec n → ℂ} {y : ComplexVec n} (h : f =ᶠ[𝓝 y] g) (v : ComplexVec n) :
    exists_conjugating f y v = exists_conjugating g y v := by
  unfold Hyperbolic2.exists_conjugating; rw [h.fderiv_eq]

theorem dbar_congr_of_eventuallyEq {f g : ComplexVec n → ℂ} {y : ComplexVec n} (h : f =ᶠ[𝓝 y] g) :
    dbar f y = dbar g y := by
  funext j; exact dbar_deriv_congr_of_eventuallyEq h _

theorem divergence_congr_of_eventuallyEq {a b : ComplexVec n → ComplexVec n} {y : ComplexVec n} (h : a =ᶠ[𝓝 y] b) :
    complexDivergence2 a y = complexDivergence2 b y := by
  unfold complexDivergence2
  exact Finset.sum_congr rfl fun j _ => wirtinger_deriv_congr_of_eventuallyEq (h.mono fun z hz => congrFun hz j) _

theorem dbar_zero (y : ComplexVec n) : dbar (fun _ : ComplexVec n => (0 : ℂ)) y = 0 := by
  funext j; simp [dbar, Hyperbolic2.wirtingerDbar]

theorem divergence_zero (y : ComplexVec n) : complexDivergence2 (fun _ : ComplexVec n => (0 : ComplexVec n)) y = 0 := by
  simp [complexDivergence2, Hyperbolic2.exists_conjugating]

theorem contDiffOn_wirtinger_deriv (hK : FirstOrderComplexCalculus) {O : Set (ComplexVec n)} (hO : IsOpen O) {g : ComplexVec n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (v : ComplexVec n) : ContDiffOn ℝ ∞ (fun z => exists_conjugating g z v) O :=
  fun y hy => ((hK.smooth n g y v (hg.contDiffAt (hO.mem_nhds hy))).1).contDiffWithinAt

theorem integrableOn_smooth_mul_test (hK : SecondOrderComplexCalculus) {O : Set (ComplexVec n)} (hO : IsOpen O) {g θ : ComplexVec n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (hθ : isTestFunctionOn O θ) : IntegrableOn (fun y => g y * θ y) O := by
  have h := (hK.parts n O g θ 0 hO hg hθ).1
  exact (h.1.continuous.integrable_of_hasCompactSupport h.2.1).integrableOn

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {C : MeasuredChart Y n}

theorem local_section_germ_at (hG : C.ChartProperties) {O : Set (ComplexVec n)} {σ : ComplexVec n → Y} (hS : C.IsLocalSection O σ)
    {ξ : ComplexVec n} (hξ : ξ ∈ O) :
    σ ξ ∈ C.domain4 ∧ C.p (σ ξ) = ξ ∧ C.sec (σ ξ) =ᶠ[𝓝 ξ] σ := by
  have hp : C.p (σ ξ) = ξ := hS.2.2.2 ξ hξ
  refine ⟨?_, hp, (hG.hAddition3 O σ hS).2 ξ hξ⟩
  show C.p (σ ξ) ∈ C.base
  rw [hp]; exact hS.2.1 hξ

theorem eventually_eq_zero_outside_support (hG : C.ChartProperties) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} {K : Set (ComplexVec n)} (hf : C.HasBaseSupportIn K f) {x : Y} (hx : x ∈ C.domain4)
    (hxK : C.p x ∉ K) : f ∘ C.sec x =ᶠ[𝓝 (C.p x)] fun _ => 0 := by
  filter_upwards [hG.secLocal x hx, hf.1.isClosed.isOpen_compl.mem_nhds hxK] with ξ h1 h2
  exact hf.2.2 _ h1.1 (by rw [h1.2.1]; exact h2)

omit [TopologicalSpace Y] in
theorem smooth_of_locally_dbar_exact (hK : FirstOrderComplexCalculus) {v : Y → ComplexVec n} (hWitness : C.IsAdmissibleZeta v) : C.IsSmooth2 v := by
  intro x hx
  obtain ⟨g, hg⟩ := hWitness x hx
  have hEventuallyEq : (v ∘ C.sec x) =ᶠ[𝓝 (C.p x)] dbar g := hg.mono fun ξ h => h.2.symm
  have hgx : ContDiffAt ℝ ∞ g (C.p x) := hg.self_of_nhds.1
  refine ContDiffAt.congr_of_eventuallyEq ?_ hEventuallyEq
  rw [contDiffAt_pi]
  intro j
  exact (hK.smooth n g (C.p x) (restrictToVar j) hgx).2

theorem closed_of_locally_dbar_exact (hK : GaloisBasis) (hG : C.ChartProperties) {v : Y → ComplexVec n} (hWitness : C.IsAdmissibleZeta v) :
    C.Closed2 v := by
  have hs := smooth_of_locally_dbar_exact hK.first hWitness
  intro O σ hS θ hθ j k
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (v ∘ σ) O := (hG.smooth (ComplexVec n) v hs).2 O σ hS
  have hSmooth43 : ∀ i, ContDiffOn ℝ ∞ (fun y => (v ∘ σ) y i) O := fun i => contDiffOn_pi.mp hc i
  have ht : ∀ w, isTestFunctionOn O (fun y => wirtingerDbar θ y w) := fun w =>
    (hK.second.parts n O _ θ w hO (hSmooth43 j) hθ).2.2.2.1
  have hint : ∀ i w, IntegrableOn (fun y => (v ∘ σ) y i * wirtingerDbar θ y w) O := fun i w =>
    integrableOn_smooth_mul_test hK.second hO (hSmooth43 i) (ht w)
  have hIntK : ∫ y in O, (v ∘ σ) y k * wirtingerDbar θ y (restrictToVar j) =
      -∫ y in O, wirtingerDbar (fun z => (v ∘ σ) z k) y (restrictToVar j) * θ y :=
    (hK.second.parts n O _ θ (restrictToVar j) hO (hSmooth43 k) hθ).2.2.2.2.2
  have hIntJ : ∫ y in O, (v ∘ σ) y j * wirtingerDbar θ y (restrictToVar k) =
      -∫ y in O, wirtingerDbar (fun z => (v ∘ σ) z j) y (restrictToVar k) * θ y :=
    (hK.second.parts n O _ θ (restrictToVar k) hO (hSmooth43 j) hθ).2.2.2.2.2
  have hsym : EqOn (fun y => wirtingerDbar (fun z => (v ∘ σ) z k) y (restrictToVar j) * θ y)
      (fun y => wirtingerDbar (fun z => (v ∘ σ) z j) y (restrictToVar k) * θ y) O := by
    intro ξ hξ
    obtain ⟨hd, hp, hGerm12⟩ := local_section_germ_at hG hS hξ
    obtain ⟨g, hg⟩ := hWitness _ hd
    rw [hp] at hg
    have e : ∀ i, (fun z => (v ∘ σ) z i) =ᶠ[𝓝 ξ] fun z => wirtingerDbar g z (restrictToVar i) := fun i =>
      (hg.and hGerm12).mono fun z h => by
        show v (σ z) i = wirtingerDbar g z (restrictToVar i)
        rw [← h.2, ← h.1.2]; rfl
    have g2 : ContDiffAt ℝ 2 g ξ := hg.self_of_nhds.1.of_le (by simp)
    simp only
    rw [dbar_deriv_congr_of_eventuallyEq (e k), dbar_deriv_congr_of_eventuallyEq (e j), hK.second.symm n g ξ (restrictToVar k) (restrictToVar j) g2]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [integral_sub (hint k _) (hint j _), hIntK, hIntJ, setIntegral_congr_fun hO.measurableSet hsym]
  ring

theorem locally_exact_dbar_of_smooth (hG : C.ChartProperties) {u : Y → ℂ} (hu : C.IsSmooth2 u) : C.IsAdmissibleZeta (C.dbar2 u) := by
  intro x hx
  refine ⟨u ∘ C.sec x, ?_⟩
  filter_upwards [hG.secLocal x hx] with ξ h
  obtain ⟨hd, hp, hs⟩ := h
  have h1 := hu _ hd
  rw [hp] at h1
  have e : u ∘ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] u ∘ C.sec x := hs.fun_comp u
  refine ⟨h1.congr_of_eventuallyEq e.symm, ?_⟩
  unfold MeasuredChart.dbar2; rw [hp]; exact (dbar_congr_of_eventuallyEq e).symm

theorem base_support_dbar (hG : C.ChartProperties) {u : Y → ℂ} {K : Set (ComplexVec n)} (hu : C.HasBaseSupportIn K u) :
    C.HasBaseSupportIn K (C.dbar2 u) := by
  refine ⟨hu.1, hu.2.1, fun x hx hxK => ?_⟩
  unfold MeasuredChart.dbar2
  rw [dbar_congr_of_eventuallyEq (eventually_eq_zero_outside_support hG hu hx hxK), dbar_zero]

theorem smooth_complex_divergence (hK : FirstOrderComplexCalculus) (hG : C.ChartProperties) {a : Y → ComplexVec n} (ha : C.IsSmooth2 a) :
    C.IsSmooth2 (C.complexDivergence a) := by
  intro x hx
  have e : C.complexDivergence a ∘ C.sec x =ᶠ[𝓝 (C.p x)] complexDivergence2 (a ∘ C.sec x) := by
    filter_upwards [hG.secLocal x hx] with ξ h
    show C.complexDivergence a (C.sec x ξ) = _
    unfold MeasuredChart.complexDivergence; rw [h.2.1]; exact divergence_congr_of_eventuallyEq (h.2.2.fun_comp a)
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  unfold complexDivergence2
  refine ContDiffAt.sum fun j _ => ?_
  exact (hK.smooth n _ _ _ (contDiffAt_pi.mp (ha x hx) j)).1

theorem weak_divergence_of_smooth (hK : GaloisBasis) (hG : C.ChartProperties) {a : Y → ComplexVec n} (ha : C.IsSmooth2 a) :
    C.HasWeakComplexDivergence a (C.complexDivergence a) := by
  intro O σ hS θ hθ
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (a ∘ σ) O := (hG.smooth (ComplexVec n) a ha).2 O σ hS
  have hSmooth43 : ∀ j, ContDiffOn ℝ ∞ (fun y => (a ∘ σ) y j) O := fun j => contDiffOn_pi.mp hc j
  have P : ∀ j, ∫ y in O, (a ∘ σ) y j * exists_conjugating θ y (restrictToVar j) =
      -∫ y in O, exists_conjugating (fun z => (a ∘ σ) z j) y (restrictToVar j) * θ y := fun j =>
    (hK.second.parts n O _ θ (restrictToVar j) hO (hSmooth43 j) hθ).2.2.2.2.1
  have hIntegrable : ∀ j, IntegrableOn (fun y => (a ∘ σ) y j * exists_conjugating θ y (restrictToVar j)) O := fun j =>
    integrableOn_smooth_mul_test hK.second hO (hSmooth43 j) (hK.second.parts n O _ θ (restrictToVar j) hO (hSmooth43 j) hθ).2.2.1
  have hIntegrableDeriv : ∀ j, IntegrableOn (fun y => exists_conjugating (fun z => (a ∘ σ) z j) y (restrictToVar j) * θ y) O :=
    fun j => integrableOn_smooth_mul_test hK.second hO (contDiffOn_wirtinger_deriv hK.first hO (hSmooth43 j) _) hθ
  have e : EqOn (fun y => (C.complexDivergence a ∘ σ) y * θ y)
      (fun y => ∑ j, exists_conjugating (fun z => (a ∘ σ) z j) y (restrictToVar j) * θ y) O := by
    intro ξ hξ
    obtain ⟨_, hp, hGerm12⟩ := local_section_germ_at hG hS hξ
    show C.complexDivergence a (σ ξ) * θ ξ = _
    unfold MeasuredChart.complexDivergence
    rw [hp, divergence_congr_of_eventuallyEq (hGerm12.fun_comp a), complexDivergence2, Finset.sum_mul]
  rw [setIntegral_congr_fun hO.measurableSet e, integral_finsetSum _ (fun j _ => hIntegrableDeriv j),
    integral_finsetSum _ (fun j _ => hIntegrable j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [P j, neg_neg]

theorem base_support_divergence (hG : C.ChartProperties) {a : Y → ComplexVec n} {K : Set (ComplexVec n)} (ha : C.HasBaseSupportIn K a) :
    C.HasBaseSupportIn K (C.complexDivergence a) := by
  refine ⟨ha.1, ha.2.1, fun x hx hxK => ?_⟩
  unfold MeasuredChart.complexDivergence
  rw [divergence_congr_of_eventuallyEq (eventually_eq_zero_outside_support hG ha hx hxK), divergence_zero]

omit [TopologicalSpace Y] in
theorem complex_divergence_linear (hK : FirstOrderComplexCalculus) {a a' : Y → ComplexVec n} (c : ℂ) (ha : C.IsSmooth2 a)
    (ha' : C.IsSmooth2 a') : C.IsSmooth2 (a + a') ∧ C.IsSmooth2 (c • a) ∧ ∀ x ∈ C.domain4,
      C.complexDivergence (a + a') x = C.complexDivergence a x + C.complexDivergence a' x ∧ C.complexDivergence (c • a) x = c * C.complexDivergence a x := by
  have d : ∀ (b : Y → ComplexVec n), C.IsSmooth2 b → ∀ x ∈ C.domain4, ∀ j,
      DifferentiableAt ℝ (fun z => (b ∘ C.sec x) z j) (C.p x) := fun b hb x hx j =>
    (contDiffAt_pi.mp (hb x hx) j).differentiableAt (by simp)
  refine ⟨fun x hx => (ha x hx).add (ha' x hx), fun x hx => (ha x hx).const_smul c,
    fun x hx => ⟨?_, ?_⟩⟩
  · unfold MeasuredChart.complexDivergence complexDivergence2
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (hK.ring n _ _ (C.p x) (restrictToVar j) (d a ha x hx j) (d a' ha' x hx j)).1
  · unfold MeasuredChart.complexDivergence complexDivergence2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := (hK.ring n (fun _ => c) _ (C.p x) (restrictToVar j) (differentiableAt_const c)
      (d a ha x hx j)).2.2.2.2.1
    have h0 : exists_conjugating (fun _ : ComplexVec n => c) (C.p x) (restrictToVar j) = 0 := by simp [Hyperbolic2.exists_conjugating]
    rw [h0, zero_mul, add_zero] at h
    exact h

theorem levi_add_base_pullback (hK : SecondOrderComplexCalculus) (hG : C.ChartProperties) (hb : IsOpen C.base) {φ : Y → ℝ}
    {κ : ComplexVec n → ℝ} (hφ : C.IsSmooth2 φ) (hκ : ContDiffOn ℝ ∞ κ C.base) :
    C.IsSmooth2 (fun x => φ x + κ (C.p x)) ∧ ∀ x ∈ C.domain4, ∀ v,
      C.level2 (fun x => φ x + κ (C.p x)) x v = C.level2 φ x v + leviForm2 κ (C.p x) v := by
  have e : ∀ x ∈ C.domain4, (fun x => φ x + κ (C.p x)) ∘ C.sec x =ᶠ[𝓝 (C.p x)]
      fun z => (φ ∘ C.sec x) z + κ z := by
    intro x hx
    filter_upwards [hG.pull ℝ κ x hx] with z hz
    simp only [Function.comp_apply] at hz ⊢
    rw [hz]
  have hk : ∀ x ∈ C.domain4, ContDiffAt ℝ ∞ κ (C.p x) := fun x hx =>
    hκ.contDiffAt (hb.mem_nhds hx)
  refine ⟨fun x hx => ((hφ x hx).add (hk x hx)).congr_of_eventuallyEq (e x hx),
    fun x hx v => ?_⟩
  unfold MeasuredChart.level2
  rw [(hK.secondDerivAdd n _ _ _ v).2 (e x hx)]
  exact (hK.secondDerivRules n _ _ 0 _ v ((hφ x hx).of_le (by simp))
    ((hk x hx).of_le (by simp))).1

theorem forms2 (hK : GaloisBasis) (hG : C.ChartProperties) (hb : IsOpen C.base) : C.Approximation3 where
  exact _ hWitness := ⟨smooth_of_locally_dbar_exact hK.first hWitness, closed_of_locally_dbar_exact hK hG hWitness⟩
  dbar2 _ hu := ⟨locally_exact_dbar_of_smooth hG hu, fun _ h => base_support_dbar hG h⟩
  complexDivergence _ ha := ⟨smooth_complex_divergence hK.first hG ha, weak_divergence_of_smooth hK hG ha, fun _ h => base_support_divergence hG h⟩
  linear _ _ c ha ha' := complex_divergence_linear hK.first c ha ha'
  level2 _ _ hφ hκ := levi_add_base_pullback hK.second hG hb hφ hκ

end chart_primality_step

theorem chart_primality_step : ChartPrimalityStep := by
  intro hK hCover n Y _ _ C hC
  exact chart_primality_step.forms2 hK (hCover n Y C hC) hC.isOpen

end ArithmeticCore.MilnorWood2.TensorValuationExtension
