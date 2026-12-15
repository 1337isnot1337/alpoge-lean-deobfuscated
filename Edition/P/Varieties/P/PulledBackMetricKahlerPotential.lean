/- Reading edition
Shows that perturbing a pulled-back semidefinite metric by ε times a definite one stays
positive definite, with local Kähler primitives that combine linearly and force
continuity.
-/

import P.Varieties.P.PerturbedDeterminantContinuity
import P.Varieties.H.HolomorphicPullbackChartLemmas
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties2.OperatorModel
namespace PulledBackMetricPerturbation
variable {n : ℕ}

theorem pull_posSemidef (A : E n →L[ℝ] E n) {g : SquareMatrix n} (h : g.PosSemidef) : (pull A g).PosSemidef := by
  have e : (toMatrix5 A)ᵀ = ((toMatrix5 A).map (starRingEnd ℂ))ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [pull, e]
  exact h.conjTranspose_mul_mul_same _

theorem posSemidef_add_eps_posDef {g g' : SquareMatrix n} (h : g.PosSemidef) (h' : g'.PosDef) {ε : ℝ} (hε : 0 < ε) : (g + (ε : ℂ) • g').PosDef :=
  Matrix.PosDef.posSemidef_add h (h'.smul (by exact_mod_cast hε))

theorem complex_linear {φ ψ : E n → ℂ} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (a : ℂ) (k : Fin n) :
    antiholomorphicPartial k (fun z => φ z + a * ψ z) y = antiholomorphicPartial k φ y + a * antiholomorphicPartial k ψ y ∧
      holomorphicPartial k (fun z => φ z + a * ψ z) y = holomorphicPartial k φ y + a * holomorphicPartial k ψ y := by
  have e : fderiv ℝ (fun z => φ z + a * ψ z) y = fderiv ℝ φ y + a • fderiv ℝ ψ y :=
    (hφ.hasFDerivAt.add (hψ.hasFDerivAt.const_mul a)).fderiv
  simp only [antiholomorphicPartial, holomorphicPartial, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  constructor <;> ring

theorem kahler_primitive_linear_comb {g g' : E n → SquareMatrix n} {θ θ' : E n → Fin n → ℂ} {y : E n} (p : IsLocalKahlerPrimitive g θ y) (p' : IsLocalKahlerPrimitive g' θ' y) (a : ℂ) :
    IsLocalKahlerPrimitive (fun z => g z + a • g' z) (fun z => θ z + a • θ' z) y := by
  filter_upwards [p, p'] with z q q'
  have d := fun j k => complex_linear (((contDiffAt_pi.1 q.1) j).differentiableAt (by simp))
    (((contDiffAt_pi.1 q'.1) j).differentiableAt (by simp)) a k
  refine ⟨q.1.add (q'.1.const_smul a), fun j k => ⟨(d j k).1.trans ?_, (d j k).2.trans (Eq.trans ?_ (d k j).2.symm)⟩⟩
  · rw [(q.2 j k).1, (q'.2 j k).1]
    rfl
  · rw [(q.2 j k).2, (q'.2 j k).2]

theorem isLocalKahlerPrimitive_congr {g g' : E n → SquareMatrix n} {θ : E n → Fin n → ℂ} {y : E n} (p : IsLocalKahlerPrimitive g θ y) (e : g =ᶠ[𝓝 y] g') :
    IsLocalKahlerPrimitive g' θ y := by
  filter_upwards [p, e] with z q h
  rw [← h]
  exact q

theorem continuousAt_of_kahler_primitive (L : BaseLaws2) {g : E n → SquareMatrix n} {θ : E n → Fin n → ℂ} {y : E n} (p : IsLocalKahlerPrimitive g θ y) : ContinuousAt g y := by
  obtain ⟨m, ⟨G⟩⟩ := L.hOneLe11 n
  exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((L.E8 n _ G).1 g θ y p).self_of_nhds.1 j k).continuousAt

variable {Z X : KahlerManifold n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c : ComplexChart n Z.M} {c' : ComplexChart n X.M} {z : Z.M}

theorem rep (C : ChartAnalysisLaws) (hψ : IsHolomorphicWithJacobianDensity ψ F) (h : Pair ψ c c' z) :
    pull (fderiv ℝ (chartLocalRep ψ c c') (c z)) (chartMetric X.g c' (chartLocalRep ψ c c' (c z))) =
      chartMetric (fun z => pull (chartDerivAt ψ z) (X.g (ψ z))) c (c z) := by
  rw [ChartTransfer.chartLocalRep_apply_chart h.2.2.1, chartMetric, chartMetric, c.left_inv h.2.2.1, c'.left_inv h.2.2.2,
    ← (((C.hGNonneg8 n).1 _ (ChartTransfer.toP_complex_linear C h.2.1 h.2.2.2)).2.2.2.2.2 _).1, ← (((C.hGNonneg8 n).1 _ (ChartTransfer.local_derivative_complex_linear C hψ z)).2.2.2.2.2 _).1,
    ChartTransfer.transport_formula C hψ h]

theorem distancePotential (C : ChartAnalysisLaws) (P : PotentialPullbackCompatible) (hψ : IsHolomorphicWithJacobianDensity ψ F) (hc : IsHolomorphicChart c) (hz : z ∈ c.source) :
    ∃ θ, IsLocalKahlerPrimitive (chartMetric (fun z => pull (chartDerivAt ψ z) (X.g (ψ z))) c) θ (c z) := by
  obtain ⟨c', θ, h1, h2, h3⟩ := X.distancePotential (ψ z)
  have h : Pair ψ c c' z := ⟨hc, h1, hz, h2⟩
  rw [← ChartTransfer.chartLocalRep_apply_chart (c := c) hz] at h3
  exact ⟨_, isLocalKahlerPrimitive_congr (P n _ θ _ _ (ChartTransfer.holomorphic C hψ h) h3) (ChartTransfer.eventuallyEq_of_chart_eventually hz ((ChartTransfer.eventually_pair hψ.1 h).mono fun _ q => rep C hψ q))⟩

end PulledBackMetricPerturbation

theorem perturbedPullbackMetricFacts_of_laws : ChartAnalysisLaws → PullbackFormProperties → PotentialPullbackCompatible → PerturbedDeterminantContinuous → PerturbedPullbackMetricFacts := fun C _ P D n Z X ψ F hψ => by
  refine ⟨fun ε hε => ⟨fun z => PulledBackMetricPerturbation.posSemidef_add_eps_posDef (PulledBackMetricPerturbation.pull_posSemidef _ (X.pos _).posSemidef) (Z.pos z) hε, fun z => ?_⟩,
    D n Z (fun z => pull (chartDerivAt ψ z) (X.g (ψ z))) fun z => ?_⟩
  · obtain ⟨c, θ, h1, h2, h3⟩ := Z.distancePotential z
    obtain ⟨θ', h4⟩ := PulledBackMetricPerturbation.distancePotential C P hψ h1 h2
    exact ⟨c, _, h1, h2, PulledBackMetricPerturbation.isLocalKahlerPrimitive_congr (PulledBackMetricPerturbation.kahler_primitive_linear_comb h4 h3 ε) (Eventually.of_forall fun y => (PerturbedDeterminantContinuity.chartMetric_add_smul _ _ _ c y).symm)⟩
  · obtain ⟨θ, h⟩ := PulledBackMetricPerturbation.distancePotential C P hψ (Z.holomorphic z) (mem_chart_source _ z)
    exact ⟨_, Z.holomorphic z, mem_chart_source _ z, PulledBackMetricPerturbation.continuousAt_of_kahler_primitive C.toBaseLaws2 h⟩

end ProjectiveVarieties2.OperatorModel
