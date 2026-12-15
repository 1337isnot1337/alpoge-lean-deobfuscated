/- Reading edition
Equips finite products of charted manifolds with block charts and block-diagonal metrics,
verifying the structure axioms and computing coordinate derivatives to show product
manifolds exist.
-/

import P.Varieties.B.BlockDiagonalCoordinateMaps
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties2.OperatorModel.primeSelection2
variable {n r : ℕ}

theorem fderiv_blockMap_single {θ : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt ℝ ∞ (θ i) (blockComponent2 z i)) (i i' : Fin r) (j k : Fin n) (a : ℂ) :
    fderiv ℝ (fun z => blockMap3 θ z (finProdFinEquiv (i, j))) z (Pi.single (finProdFinEquiv (i', k)) a) =
      if i = i' then fderiv ℝ (fun z => θ i z j) (blockComponent2 z i) (Pi.single k a) else 0 := by
  have e : (fun z => blockMap3 θ z (finProdFinEquiv (i, j))) = (fun z => θ i z j) ∘ blockProj ℝ i :=
    funext fun z => congrFun (blockSplit_join (fun i => θ i (blockComponent2 z i)) i) j
  have q : DifferentiableAt ℝ (fun z => θ i z j) (blockProj ℝ i z) := differentiableAt_pi.1 ((h i).differentiableAt (by simp)) j
  rw [e, (q.hasFDerivAt.comp z (blockProj ℝ i).hasFDerivAt).fderiv]
  show fderiv ℝ (fun z => θ i z j) (blockComponent2 z i) (blockComponent2 (Pi.single _ a) i) = _
  rw [blockSplit_single]
  by_cases t : i = i' <;> simp [t]

@[reducible] def piChartedSpace (r : ℕ) (X : KahlerManifold n) : ChartedSpace (E (r * n)) (Fin r → X.M) where
  atlas := Set.range fun y : Fin r → X.M => mk (.refl _) fun i => chartAt (E n) (y i)
  chartAt y := mk (.refl _) fun i => chartAt (E n) (y i)
  mem_chart_source y := (mk_isProductChart _ _).mem_productChart_source.2 fun i => mem_chart_source _ (y i)
  chart_mem_atlas y := ⟨y, rfl⟩

theorem distancePotential (X : KahlerManifold n) {Y : Type} [TopologicalSpace Y] {π : Y ≃ₜ (Fin r → X.M)} [ChartedSpace (E (r * n)) Y]
    (chartAt_pair : ∀ y, IsProductChart2 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (y : Y) :
    ∃ c θ, IsHolomorphicChart c ∧ y ∈ c.source ∧ IsLocalKahlerPrimitive (chartMetric (fun y => blockDiagonalReindex fun i => X.g (π y i)) c) θ (c y) := by
  choose c θ hc hm hp using fun i => X.distancePotential (π y i)
  have h := mk_isProductChart π c
  refine ⟨mk π c, blockMap3 θ, holomorphic chartAt_pair h hc, h.mem_productChart_source.2 hm, (h.ev (h.mem_productChart_source.2 hm) hp).mono ?_⟩
  rintro _ ⟨x, hx, rfl, q⟩
  have e : chartMetric (fun y => blockDiagonalReindex fun i => X.g (π y i)) (mk π c) (mk π c x) = blockDiagonalReindex fun i => chartMetric X.g (c i) (c i (π x i)) := by
    unfold chartMetric
    rw [(chart_derivs_blockDiag chartAt_pair h hc hx).1, (mk π c).left_inv hx, pull_blockDiag]
    exact congrArg blockDiagonalReindex (funext fun i => by rw [(c i).left_inv (h.mem_productChart_source.1 hx i)])
  rw [e]
  simp only [← h.at hx] at q ⊢
  refine ⟨contDiffAt_blockwise fun i => (q i).1, fun a b => ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', k⟩, rfl⟩ := finProdFinEquiv.surjective b
  simp only [antiholomorphicPartial, holomorphicPartial, fderiv_blockMap_single fun i => (q i).1, blockDiagonalReindex_apply]
  by_cases t : i = i'
  · subst t
    simp only [if_true]
    exact (q i).2 j k
  · simp [t, Ne.symm t]

theorem chartAt_pair (r : ℕ) (X : KahlerManifold n) (y : Fin r → X.M) :
    IsProductChart2 (.refl _) (fun i => chartAt (E n) (Homeomorph.refl (Fin r → X.M) y i)) (@chartAt (E (r * n)) _ _ _ (piChartedSpace r X) y) :=
  mk_isProductChart (.refl _) fun i => chartAt (E n) (y i)

def scale2 (r : ℕ) (X : KahlerManifold n) : KahlerManifold (r * n) :=
  letI := piChartedSpace r X
  { M := Fin r → X.M
    ch := piChartedSpace r X
    holomorphic := fun y => holomorphic (π := .refl _) (chartAt_pair r X) (chartAt_pair r X y) fun i => X.holomorphic (y i)
    g := fun y => blockDiagonalReindex fun i => X.g (Homeomorph.refl (Fin r → X.M) y i)
    pos := fun _ => posDef_blockMetric fun _ => X.pos _
    distancePotential := distancePotential X (π := .refl _) (chartAt_pair r X) }
end ProjectiveVarieties2.OperatorModel.primeSelection2

namespace ProjectiveVarieties2.OperatorModel
theorem product_manifold_exists : ChartAnalysisLaws → ProductManifoldExists := fun _ _ r X =>
  ⟨primeSelection2.scale2 r X, .refl (Fin r → X.M), fun y => ⟨(primeSelection2.chartAt_pair r X y).1, (primeSelection2.chartAt_pair r X y).2⟩, fun y w => primeSelection2.quadForm_blockMetric (fun i => X.g (y i)) w⟩
end ProjectiveVarieties2.OperatorModel
