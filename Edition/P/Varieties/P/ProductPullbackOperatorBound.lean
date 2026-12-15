/- Reading edition
Builds the map into a product manifold from component maps, relates product charts to
component charts, and combines product chart properties with single-factor bounds to
obtain power bounds for multi-pullback operators.
-/

import P.Varieties.B.BlockDiagonalCoordinateMaps
import P.Varieties.H.HolomorphicPullbackChartLemmas
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties2.OperatorModel.etaPoly
open primeSelection2
variable {n r : ℕ} {Z Y : KahlerManifold (r * n)} {X : KahlerManifold n} (π : Y.M ≃ₜ (Fin r → X.M)) (ψ : Fin r → Z.M → X.M)

def up (z : Z.M) : Y.M := π.symm fun i => ψ i z
theorem proj_up_apply (z : Z.M) (i : Fin r) : π (up π ψ z) i = ψ i z := congrFun (π.apply_symm_apply _) i
theorem transition_of_productChart (c : ComplexChart (r * n) Z.M) (c' : Fin r → ComplexChart n X.M) :
    chartLocalRep (up π ψ) c (mk π c') = fun y => flattenTuple fun i => chartTransitionMap (ψ i) c (c' i) y :=
  funext fun y => congrArg flattenTuple (funext fun i => congrArg (c' i) (proj_up_apply π ψ (c.symm y) i))
theorem mem_productChart_source {c' : Fin r → ComplexChart n X.M} {z : Z.M} (h : ∀ i, ψ i z ∈ (c' i).source) : up π ψ z ∈ (mk π c').source :=
  (mk_isProductChart π c').mem_productChart_source.2 fun i => by rw [proj_up_apply]; exact h i
theorem pi_preserves {f : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, IsHolomorphicNear (f i) y) : IsHolomorphicNear (fun y => flattenTuple fun i => f i y) y :=
  (eventually_all.2 h).mono fun z q => (blockConcat ℂ).differentiableAt.comp z (differentiableAt_pi.2 q)

variable {π ψ}
theorem rel (C : ChartAnalysisLaws) (hp : IsProductManifold X Y π) {F : Z.M → ℂ} (o : IsHolomorphicWithJacobianDensity (up π ψ) F) {μ : Z.M → E (r * n) →L[ℝ] E (r * n)}
    {ν : X.M → E n →L[ℝ] E n} {ν' : Y.M → E (r * n) →L[ℝ] E (r * n)}
    (h : ∀ (c : Fin r → ComplexChart n X.M) c' (W : Fin r → E n → E n) y, IsProductChart π c c' → (∀ i, IsLocalRepresentative ν (c i) (W i) (π y i)) →
      IsLocalRepresentative ν' c' (fun z => flattenTuple fun i => W i (blockComponent2 z i)) y) (R : IsMultiCompatiblePair ψ μ ν) : IsPullbackCompatiblePotential (up π ψ) μ ν' := by
  obtain ⟨k, w, hw⟩ := R
  refine ⟨fun y => ?_, fun z => flattenTuple fun i => w i z, fun z => ?_⟩
  · choose c W q using fun i => k (π y i)
    exact ⟨_, _, h c _ W y (mk_isProductChart π c) q⟩
  obtain ⟨c, W, l, q⟩ := hw z
  choose c' W' l' q using q
  have hApplied := h c' _ W' (up π ψ z) (mk_isProductChart π c') fun i => by rw [proj_up_apply]; exact l' i
  have p : Pair (up π ψ) c (mk π c') z := ⟨l.1, hApplied.1, l.2.1, hApplied.2.1⟩
  refine ⟨c, _, W, _, l, hApplied, ((ChartTransfer.eventuallyEq_of_chart_eventually l.2.1 ?_).eventually_nhds.and (pi_preserves q)).mono fun y e => e.2.congr_of_eventuallyEq e.1⟩
  filter_upwards [ChartTransfer.eventually_pair o.1 p] with x a
  have d := ((ChartTransfer.differentiableAt_transition_comp C o a).restrictScalars ℝ).hasFDerivAt
  have e1 : ∀ i, chartTransitionMap (ψ i) c (c' i) = blockProj ℝ i ∘ chartLocalRep (up π ψ) c (mk π c') := fun i => by
    rw [transition_of_productChart]; exact funext fun y => (blockSplit_join (fun i => chartTransitionMap (ψ i) c (c' i) y) i).symm
  have e2 : ∀ i, fderiv ℝ (chartTransitionMap (ψ i) c (c' i)) (c x) (W (c x)) = blockComponent2 (fderiv ℝ (chartLocalRep (up π ψ) c (mk π c')) (c x) (W (c x))) i := fun i => by
    rw [e1, ((blockProj ℝ i).hasFDerivAt.comp _ d).fderiv]; rfl
  have hCoordEq : ∀ i, chartTransitionMap (ψ i) c (c' i) (c x) = c' i (π (up π ψ x) i) := fun i => by
    rw [proj_up_apply]; exact congrArg (fun x => c' i (ψ i x)) (c.left_inv a.2.2.1)
  have chartAt_pair : ∀ y, IsProductChart2 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := fun y => ⟨(hp.chartAt_pair y).1, (hp.chartAt_pair y).2⟩
  simp only [e2, hCoordEq]
  rw [ChartTransfer.chartLocalRep_apply_chart a.2.2.1, (chart_derivs_blockDiag chartAt_pair (mk_isProductChart π c') (fun i => (l' i).1) a.2.2.2).2, blockOp_apply]
  simp only [blockSplit_join, (mk_isProductChart π c').at a.2.2.2]
  conv_lhs => rw [← join_blockSplit (fderiv ℝ (chartLocalRep (up π ψ) c (mk π c')) (c x) (W (c x)))]
  rfl
end ProjectiveVarieties2.OperatorModel.etaPoly

namespace ProjectiveVarieties2.OperatorModel
open etaPoly SmoothHypersurfaces2.OperatorModel in
theorem multi_pullback_power_bound_of_inputs : ChartAnalysisLaws → PullbackFormProperties → ProductManifoldExists → ProductChartProperties → FormFactorsThroughPullback → PullbackOperatorPowerBound → MultiPullbackOperatorPowerBound := fun C _ productManifold pl formFactors pullbackPowerBound n r m G => by
  obtain ⟨C₀, c1, hC⟩ := pullbackPowerBound (r * n) (Fin m → ℂ) G
  refine ⟨C₀ * ((r * n : ℕ) : ℝ), by positivity, fun Z X K ψ Ω k b j μ ν a formA fb h => ?_⟩
  rcases j with _ | j
  · simp
  obtain ⟨Y, π, hp⟩ := productManifold n r X
  obtain ⟨p1, p2⟩ := pl n r X Y π hp
  choose ν' n1 hFirstBound4 using p2
  obtain ⟨F, o, rfl⟩ := formFactors (r * n) Z Y (up π ψ) Ω (π.symm.continuous.comp (continuous_pi formA.1)) fun z => by
    obtain ⟨c, c', f, a1, a2, a3, hRelation, hCondition⟩ := formA.2 z
    refine ⟨c, primeSelection2.mk π c', f, ⟨a1, ((p1 c').2 _ (primeSelection2.mk_isProductChart π c') fun i => (hRelation i).1).1, a2, mem_productChart_source π ψ fun i => (hRelation i).2.1⟩, ?_⟩
    rw [transition_of_productChart]
    exact ⟨pi_preserves fun i => (hRelation i).2.2, a3, hCondition⟩
  have q := hC Z Y K _ F k b (List.ofFn fun i => (μ i, ν' (ν i))) a o fb (List.forall_mem_ofFn_iff.2 fun i =>
    ⟨etaPoly.rel C hp o (n1 _) (h i).1, (h i).2.1, hFirstBound4 _ a (h i).2.2⟩)
  rw [List.map_ofFn, List.length_ofFn] at q
  refine q.trans (mul_le_mul_of_nonneg_right ?_ (by unfold normSq2; positivity))
  rw [mul_assoc, mul_pow C₀, mul_pow (C₀ ^ _), ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2]
  refine mul_le_mul_of_nonneg_right (le_self_pow₀ c1 (by omega)) ?_
  rw [pow_mul]
  exact sq_nonneg _
end ProjectiveVarieties2.OperatorModel
