/- Reading edition
Shows local Kähler primitives, chart metrics and potential transport relations are stable
under linear combinations and finite sums, with positive definiteness lemmas, assembling a
metric change result.
-/

import P.Varieties.M.MetricQuadraticFormLimits

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties2.OperatorModel
namespace MetricLinearCombinations
variable {n : ℕ}

theorem fderiv_add_smul {f g : E n → ℂ} {y : E n} (a : ℂ) (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun z => f z + a • g z) y = fderiv ℝ f y + a • fderiv ℝ g y :=
  (p.hasFDerivAt.add (q.hasFDerivAt.const_smul a)).fderiv

theorem local_kahler_primitive_add_smul {g g' : E n → SquareMatrix n} {θ θ' : E n → Fin n → ℂ} {y₀ : E n} (a : ℂ) (p : IsLocalKahlerPrimitive g θ y₀) (q : IsLocalKahlerPrimitive g' θ' y₀) :
    IsLocalKahlerPrimitive (fun y => g y + a • g' y) (fun y => θ y + a • θ' y) y₀ := by
  unfold IsLocalKahlerPrimitive at p q ⊢
  filter_upwards [p, q] with y p q
  have d : ∀ j, DifferentiableAt ℝ (fun z => θ z j) y := fun j =>
    differentiableAt_pi.1 (p.1.differentiableAt (by simp)) j
  have d' : ∀ j, DifferentiableAt ℝ (fun z => θ' z j) y := fun j =>
    differentiableAt_pi.1 (q.1.differentiableAt (by simp)) j
  have e : ∀ j, fderiv ℝ (fun z => (θ z + a • θ' z) j) y = fderiv ℝ (fun z => θ z j) y + a • fderiv ℝ (fun z => θ' z j) y :=
    fun j => fderiv_add_smul a (d j) (d' j)
  refine ⟨p.1.add (q.1.const_smul a), fun j k => ?_⟩
  obtain ⟨p1, p2⟩ := p.2 j k
  obtain ⟨hEqLeft, hEqRight⟩ := q.2 j k
  unfold antiholomorphicPartial at p1 hEqLeft ⊢
  unfold holomorphicPartial at p2 hEqRight ⊢
  rw [e j, e k]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply] at p1 p2 hEqLeft hEqRight ⊢
  exact ⟨by linear_combination p1 + a * hEqLeft, by linear_combination p2 + a * hEqRight⟩

theorem local_kahler_primitive_zero (y₀ : E n) : IsLocalKahlerPrimitive (fun _ => (0 : SquareMatrix n)) (fun _ => 0) y₀ :=
  Eventually.of_forall fun y => ⟨contDiffAt_const, fun j k => by simp [antiholomorphicPartial, holomorphicPartial]⟩

theorem chart_metric_add_smul {Z : KahlerManifold n} (g g' : Z.M → SquareMatrix n) (a : ℂ) (c : ComplexChart n Z.M) :
    chartMetric (fun x => g x + a • g' x) c = fun y => chartMetric g c y + a • chartMetric g' c y := by
  funext y
  simp only [chartMetric, pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem chartMetric_zero {Z : KahlerManifold n} (c : ComplexChart n Z.M) : chartMetric (fun _ => (0 : SquareMatrix n)) c = fun _ => 0 := by
  funext y
  simp only [chartMetric, pull, Matrix.mul_zero, Matrix.zero_mul]

variable {Z₀ Z : KahlerManifold n}

def T (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) (c₀ : ComplexChart n Z₀.M) (c : ComplexChart n Z.M) (g₀ : Z₀.M → SquareMatrix n) (g : Z.M → SquareMatrix n)
    (η : Z₀.M → E n →L[ℝ] ℂ) : Prop :=
  ∃ (hBase64 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), IsLocalKahlerPrimitive (chartMetric g₀ c₀) hBase64 (c₀ x) ∧ IsLocalKahlerPrimitive (chartMetric g c) θ (c (Φ x)) ∧
    ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ chartCovector η c₀ y =
      ∑ j, θ (c (Φ (c₀.symm y))) j • (coordProj2 j ∘L translateWitt c₀ (pullbackChart Φ c) y) - ∑ j, hBase64 y j • coordProj2 j + fderiv ℝ ψ y

variable {Φ : Z₀.M ≃ₜ Z.M} {x : Z₀.M} {c₀ : ComplexChart n Z₀.M} {c : ComplexChart n Z.M}

theorem transport_relation_add_smul {g₀ g₀' : Z₀.M → SquareMatrix n} {g g' : Z.M → SquareMatrix n} {η η' : Z₀.M → E n →L[ℝ] ℂ} (a : ℂ) (p : T Φ x c₀ c g₀ g η)
    (q : T Φ x c₀ c g₀' g' η') :
    T Φ x c₀ c (fun x => g₀ x + a • g₀' x) (fun x => g x + a • g' x) (fun x => η x + a • η' x) := by
  obtain ⟨hBase64, θ, ψ, p1, p2, hPSpec⟩ := p
  obtain ⟨baseField4, θ', ψ', hEqLeft, hEqRight, hQSpec⟩ := q
  refine ⟨fun y => hBase64 y + a • baseField4 y, fun y => θ y + a • θ' y, fun y => ψ y + a • ψ' y, ?_, ?_, ?_⟩
  · rw [chart_metric_add_smul]; exact local_kahler_primitive_add_smul a p1 hEqLeft
  · rw [chart_metric_add_smul]; exact local_kahler_primitive_add_smul a p2 hEqRight
  filter_upwards [hPSpec, hQSpec] with y p q
  refine ⟨p.1.add (q.1.const_smul a), ?_⟩
  have e : chartCovector (fun x => η x + a • η' x) c₀ y = chartCovector η c₀ y + a • chartCovector η' c₀ y := rfl
  rw [e, p.2, q.2, fderiv_add_smul a (p.1.differentiableAt (by simp)) (q.1.differentiableAt (by simp))]
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, smul_add, smul_sub, Finset.smul_sum,
    smul_assoc]
  abel

theorem trivial_zero : T Φ x c₀ c (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, Eventually.of_forall fun y => ⟨contDiffAt_const, ?_⟩⟩
  · rw [chartMetric_zero]; exact local_kahler_primitive_zero _
  · rw [chartMetric_zero]; exact local_kahler_primitive_zero _
  · simp [chartCovector]

theorem transport_relation_sum {ι : Type} (s : Finset ι) {g₀ : ι → Z₀.M → SquareMatrix n} {g : ι → Z.M → SquareMatrix n} {η : ι → Z₀.M → E n →L[ℝ] ℂ}
    (h : ∀ i, T Φ x c₀ c (g₀ i) (g i) (η i)) :
    T Φ x c₀ c (fun x => ∑ i ∈ s, g₀ i x) (fun x => ∑ i ∈ s, g i x) (fun x => ∑ i ∈ s, η i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using trivial_zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi, one_smul] using transport_relation_add_smul 1 (h i) ih

theorem posDef_add_smul {A B : SquareMatrix n} {ε : ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (e : 0 < ε) : (A + (ε : ℂ) • B).PosDef :=
  Matrix.PosDef.posSemidef_add hA (hB.smul (by exact_mod_cast e))

theorem posSemidef_sum2 {ι : Type} (s : Finset ι) {A : ι → SquareMatrix n} (h : ∀ i, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef :=
  Finset.sum_induction A _ (fun _ _ a b => a.add b) Matrix.PosSemidef.zero fun i _ => h i

end MetricLinearCombinations

open MetricLinearCombinations in
theorem metric_change_assembly : ExtendedLaws → HomeomorphicVolumeEqual → MetricChangeVolumeComparison → PerturbedDeterminantContinuous → CohomologousVolumeInvariance := by
  intro h hValuationIff hFormulaMul hCoeffDeriv n V _ _ _ G Z K Z₀ K₀ Φ hΦ hs r γ₀ γ hγ
  obtain ⟨η, hη⟩ := hs
  choose ξ hξ using fun i => (hγ i).1
  have key : ∀ x, ∃ (c₀ : ComplexChart n Z₀.M) (c : ComplexChart n Z.M), IsHolomorphicChart c₀ ∧ IsHolomorphicChart c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
      T Φ x c₀ c (fun x => ∑ i, γ₀ i x) (fun x => ∑ i, γ i x) (fun x => ∑ i, ξ i x) ∧ T Φ x c₀ c Z₀.g Z.g η := fun x => by
    obtain ⟨c₀, c, hBase64, θ, ψ, a1, a2, a3, hSpan39, hEtaSpec⟩ := hη x
    exact ⟨c₀, c, a1, a2, a3, hSpan39, transport_relation_sum _ fun i => hξ i x c₀ c a1 a2 a3 hSpan39, hBase64, θ, ψ, hEtaSpec⟩
  have cont : ∀ {g : E n → SquareMatrix n} {θ y}, IsLocalKahlerPrimitive g θ y → ContinuousAt g y := fun p =>
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((h.E8 n V G).1 _ _ _ p).self_of_nhds.1 j k).continuousAt
  have d₀ := hCoeffDeriv n Z₀ (fun x => ∑ i, γ₀ i x) fun x => by
    obtain ⟨c₀, c, a1, -, a3, -, ⟨hBase64, θ, ψ, p, -⟩, -⟩ := key x
    exact ⟨c₀, a1, a3, cont p⟩
  have d := hCoeffDeriv n Z (fun x => ∑ i, γ i x) fun z => by
    obtain ⟨x, rfl⟩ := Φ.surjective z
    obtain ⟨c₀, c, -, a2, -, hSpan39, ⟨hBase64, θ, ψ, -, p, -⟩, -⟩ := key x
    exact ⟨c, a2, hSpan39, cont p⟩
  haveI := K.exists_measure_of_chart_densities.1
  haveI := K₀.exists_measure_of_chart_densities.1
  have l₀ := measureBound2.tendsto_integral_nhdsWithin_zero K₀.μ d₀
  have l := measureBound2.tendsto_integral_nhdsWithin_zero K.μ d
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at l₀ l
  refine tendsto_nhds_unique_of_eventuallyEq l₀ l (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have e0 : 0 < ε := hε
  have k₀ : IsKaehlerMetric Z₀ fun x => ∑ i, γ₀ i x + (ε : ℂ) • Z₀.g x :=
    ⟨fun x => posDef_add_smul (posSemidef_sum2 _ fun i => (hγ i).2.1 x) (Z₀.pos x) e0, fun x => by
      obtain ⟨c₀, c, a1, -, a3, -, p, q⟩ := key x
      obtain ⟨hBase64, θ, ψ, p, -⟩ := transport_relation_add_smul (ε : ℂ) p q
      exact ⟨c₀, hBase64, a1, a3, p⟩⟩
  have k : IsKaehlerMetric Z fun x => ∑ i, γ i x + (ε : ℂ) • Z.g x :=
    ⟨fun x => posDef_add_smul (posSemidef_sum2 _ fun i => (hγ i).2.2 x) (Z.pos x) e0, fun z => by
      obtain ⟨x, rfl⟩ := Φ.surjective z
      obtain ⟨c₀, c, -, a2, -, hSpan39, p, q⟩ := key x
      obtain ⟨hBase64, θ, ψ, -, p, -⟩ := transport_relation_add_smul (ε : ℂ) p q
      exact ⟨c, θ, a2, hSpan39, p⟩⟩
  obtain ⟨hDefinable⟩ := (h.modelsExist n V G (Z₀.withMetric _ k₀)).1
  obtain ⟨K'⟩ := (h.modelsExist n V G (Z.withMetric _ k)).1
  have v := hValuationIff n V G (Z.withMetric _ k) K' (Z₀.withMetric _ k₀) hDefinable Φ hΦ ⟨fun x => ∑ i, ξ i x + (ε : ℂ) • η x, fun x => by
    obtain ⟨c₀, c, a1, a2, a3, hSpan39, p, q⟩ := key x
    obtain ⟨hBase64, θ, ψ, p⟩ := transport_relation_add_smul (ε : ℂ) p q
    exact ⟨c₀, c, hBase64, θ, ψ, a1, a2, a3, hSpan39, p⟩⟩
  have r₀ := (hFormulaMul n V G Z₀ K₀ _ k₀ hDefinable).1 (fun _ => 1) continuous_const
  have r₁ := (hFormulaMul n V G Z K _ k K').1 (fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at r₀ r₁
  exact r₀.symm.trans (v.trans r₁)

end ProjectiveVarieties2.OperatorModel
