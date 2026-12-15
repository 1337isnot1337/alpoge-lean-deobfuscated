/- Reading edition
Develops splitting and joining of ℂ^(r·n) into blocks, blockwise maps, block-diagonal
operators and metrics, proving derivative, composition, positivity and quadratic form
identities for product charts.
-/

import P.Varieties.P.ProjectiveGeometryInputPackage
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties2.OperatorModel.primeSelection2
variable {n r : ℕ}

theorem blockSplit_join (y : Fin r → E n) (i : Fin r) : blockComponent2 (flattenTuple y) i = y i := by
  funext j; simp only [blockComponent2, flattenTuple, Equiv.symm_apply_apply]
theorem join_blockSplit (y : E (r * n)) : flattenTuple (fun i => blockComponent2 y i) = y := by
  funext a; simp only [blockComponent2, flattenTuple, Prod.mk.eta, Equiv.apply_symm_apply]
theorem blockSplit_single (i i' : Fin r) (j : Fin n) (c : ℂ) :
    blockComponent2 (Pi.single (finProdFinEquiv (i', j)) c : E (r * n)) i = if i = i' then Pi.single j c else 0 := by
  funext k
  by_cases h : i = i' <;> simp [blockComponent2, Pi.single_apply, h]

def blockMap3 (f : Fin r → E n → E n) : E (r * n) → E (r * n) := fun z => flattenTuple fun i => f i (blockComponent2 z i)

section
variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
def blockProj (i : Fin r) : E (r * n) →L[𝕜] E n := ContinuousLinearMap.pi fun j => .proj (finProdFinEquiv (i, j))
def blockConcat : (Fin r → E n) →L[𝕜] E (r * n) := ContinuousLinearMap.pi fun a =>
  (ContinuousLinearMap.proj (finProdFinEquiv.symm a).2 : E n →L[𝕜] ℂ) ∘L .proj (finProdFinEquiv.symm a).1
variable {𝕜}
def blockOp (A : Fin r → E n →L[𝕜] E n) : E (r * n) →L[𝕜] E (r * n) := blockConcat 𝕜 ∘L ContinuousLinearMap.pi fun i => A i ∘L blockProj 𝕜 i
theorem blockOp_apply (A : Fin r → E n →L[𝕜] E n) (w : E (r * n)) : blockOp A w = flattenTuple fun i => A i (blockComponent2 w i) := rfl
theorem hasFDerivAt_blockwise {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, DifferentiableAt 𝕜 (f i) (blockComponent2 z i)) :
    HasFDerivAt (blockMap3 f) (blockOp fun i => fderiv 𝕜 (f i) (blockComponent2 z i)) z :=
  (blockConcat 𝕜).hasFDerivAt.comp z (hasFDerivAt_pi.2 fun i => HasFDerivAt.comp z (h i).hasFDerivAt (blockProj 𝕜 i).hasFDerivAt)
theorem contDiffAt_blockwise {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt 𝕜 ∞ (f i) (blockComponent2 z i)) : ContDiffAt 𝕜 ∞ (blockMap3 f) z :=
  (blockConcat 𝕜).contDiff.contDiffAt.comp z (contDiffAt_pi.2 fun i => ContDiffAt.comp z (h i) (blockProj 𝕜 i).contDiff.contDiffAt)
theorem blockDiag_comp (A B : Fin r → E n →L[𝕜] E n) : blockOp A ∘L blockOp B = blockOp fun i => A i ∘L B i := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, blockOp_apply, blockSplit_join]
end

theorem complexLinearPart_blockDiag (A : Fin r → E n →L[ℝ] E n) : complexLinearPart3 (blockOp A) = blockOp fun i => complexLinearPart3 (A i) :=
  ContinuousLinearMap.ext fun _ => funext fun _ => rfl

def finProdSwapEquiv2 : Fin (r * n) ≃ Fin n × Fin r := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
def blockDiagonalReindex (g : Fin r → SquareMatrix n) : SquareMatrix (r * n) := (blockDiagonal g).submatrix finProdSwapEquiv2 finProdSwapEquiv2
theorem blockDiagonalReindex_apply (g : Fin r → SquareMatrix n) (i i' : Fin r) (j j' : Fin n) :
    blockDiagonalReindex g (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = if i = i' then g i j j' else 0 := by
  simp only [blockDiagonalReindex, finProdSwapEquiv2, submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    blockDiagonal_apply]
theorem matrix_of_blockDiag (A : Fin r → E n →L[ℝ] E n) : toMatrix5 (blockOp A) = blockDiagonalReindex fun i => toMatrix5 (A i) := by
  ext a b
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [blockDiagonalReindex_apply]
  show blockComponent2 (blockOp A (Pi.single _ 1)) i j = _
  rw [blockOp_apply, blockSplit_join, blockSplit_single]
  by_cases h : i = i' <;> simp [h, toMatrix5]
theorem pull_blockDiag (A : Fin r → E n →L[ℝ] E n) (g : Fin r → SquareMatrix n) : pull (blockOp A) (blockDiagonalReindex g) = blockDiagonalReindex fun i => pull (A i) (g i) := by
  unfold pull
  rw [matrix_of_blockDiag]
  unfold blockDiagonalReindex
  rw [transpose_submatrix, ← submatrix_map, submatrix_mul_equiv, submatrix_mul_equiv, blockDiagonal_transpose,
    blockDiagonal_map _ _ (map_zero _), ← blockDiagonal_mul, ← blockDiagonal_mul]
theorem dot_blockMetric_expand (g : Fin r → SquareMatrix n) (w v : E (r * n)) : w ⬝ᵥ blockDiagonalReindex g *ᵥ v = ∑ i, blockComponent2 w i ⬝ᵥ g i *ᵥ blockComponent2 v i := by
  simp only [dotProduct, mulVec]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [blockDiagonalReindex_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl
theorem quadForm_blockMetric (g : Fin r → SquareMatrix n) (w : E (r * n)) : hermQuadForm (blockDiagonalReindex g) w = ∑ i, hermQuadForm (g i) (blockComponent2 w i) := by
  unfold hermQuadForm
  rw [dot_blockMetric_expand, Complex.re_sum]
  rfl
theorem posDef_blockMetric {g : Fin r → SquareMatrix n} (h : ∀ i, (g i).PosDef) : (blockDiagonalReindex g).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold blockDiagonalReindex IsHermitian
    rw [conjTranspose_submatrix, blockDiagonal_conjTranspose, funext fun i => (h i).1.eq]
  · rw [dot_blockMetric_expand]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    exact Finset.sum_pos' (fun l _ => (h l).posSemidef.dotProduct_mulVec_nonneg (blockComponent2 x l))
      ⟨i, Finset.mem_univ _, (h i).dotProduct_mulVec_pos (x := blockComponent2 x i) fun e => ha (congrFun e j)⟩

def piHomeomorph : (Fin r → E n) ≃ₜ E (r * n) where
  toFun := flattenTuple
  invFun y := fun i => blockComponent2 y i
  left_inv y := funext (blockSplit_join y)
  right_inv := join_blockSplit
  continuous_toFun := (blockConcat ℂ).continuous
  continuous_invFun := continuous_pi fun i => (blockProj ℂ i).continuous

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (π : Y ≃ₜ (Fin r → X))
def IsProductChart2 (c : Fin r → ComplexChart n X) (c' : ComplexChart (r * n) Y) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = flattenTuple fun i => c i (π y i)
def mk (c : Fin r → ComplexChart n X) : ComplexChart (r * n) Y :=
  π.transOpenPartialHomeomorph ((OpenPartialHomeomorph.pi c).transHomeomorph piHomeomorph)
theorem mk_isProductChart (c : Fin r → ComplexChart n X) : IsProductChart2 π c (mk π c) :=
  ⟨Set.ext fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩, fun _ _ => rfl⟩

variable {π} {c d : Fin r → ComplexChart n X} {c' d' : ComplexChart (r * n) Y} {y : Y}
theorem IsProductChart2.mem_productChart_source (h : IsProductChart2 π c c') : y ∈ c'.source ↔ ∀ i, π y i ∈ (c i).source := by rw [h.1]; rfl
theorem IsProductChart2.at (h : IsProductChart2 π c c') (hy : y ∈ c'.source) (i : Fin r) : blockComponent2 (c' y) i = c i (π y i) := by rw [h.2 y hy, blockSplit_join]
theorem IsProductChart2.ev (h : IsProductChart2 π c c') (hy : y ∈ c'.source) {P : Fin r → E n → Prop} (hP : ∀ i, ∀ᶠ z in 𝓝 (c i (π y i)), P i z) :
    ∀ᶠ z in 𝓝 (c' y), ∃ x ∈ c'.source, z = c' x ∧ ∀ i, P i (c i (π x i)) := by
  have e : ∀ i, ∀ᶠ z in 𝓝 (c' y), P i (blockComponent2 z i) := fun i =>
    ((blockProj ℂ i).continuous.tendsto' _ _ (h.at hy i)).eventually (hP i)
  filter_upwards [c'.open_target.mem_nhds (c'.map_source hy), eventually_all.2 e] with z hz hz'
  refine ⟨_, c'.map_target hz, (c'.right_inv hz).symm, fun i => ?_⟩
  rw [← h.at (c'.map_target hz), c'.right_inv hz]
  exact hz' i
theorem IsProductChart2.transition_eventuallyEq_blockMap (h : IsProductChart2 π c c') (h' : IsProductChart2 π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source) :
    d' ∘ c'.symm =ᶠ[𝓝 (c' y)] blockMap3 fun i => d i ∘ (c i).symm := by
  filter_upwards [h.ev hy (P := fun _ _ => True) fun _ => Eventually.of_forall fun _ => trivial,
    (c'.continuousAt_symm (c'.map_source hy)).preimage_mem_nhds (d'.open_source.mem_nhds (by rwa [c'.left_inv hy]))] with z hz hz'
  obtain ⟨x, hx, rfl, -⟩ := hz
  show d' (c'.symm (c' x)) = flattenTuple fun i => d i ((c i).symm (blockComponent2 (c' x) i))
  rw [h'.2 _ hz', c'.left_inv hx]
  exact congrArg flattenTuple (funext fun i => by rw [h.at hx, (c i).left_inv (h.mem_productChart_source.1 hx i)])
theorem IsProductChart2.translateWitt (h : IsProductChart2 π c c') (h' : IsProductChart2 π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source)
    (hd : ∀ i, DifferentiableAt ℂ (d i ∘ (c i).symm) (c i (π y i))) :
    DifferentiableAt ℂ (d' ∘ c'.symm) (c' y) ∧ translateWitt c' d' (c' y) = blockOp fun i => translateWitt (c i) (d i) (c i (π y i)) := by
  simp only [← h.at hy] at hd ⊢
  exact ⟨((hasFDerivAt_blockwise hd).congr_of_eventuallyEq (h.transition_eventuallyEq_blockMap h' hy hy')).differentiableAt,
    ((hasFDerivAt_blockwise fun i => (hd i).restrictScalars ℝ).congr_of_eventuallyEq (h.transition_eventuallyEq_blockMap h' hy hy')).fderiv⟩

variable [ChartedSpace (E n) X] [ChartedSpace (E (r * n)) Y]
  (chartAt_pair : ∀ y, IsProductChart2 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (h : IsProductChart2 π c c') (hc : ∀ i, IsHolomorphicChart (c i))
include chartAt_pair h hc
theorem holomorphic : IsHolomorphicChart c' := fun x₀ x hx =>
  have q := fun i => hc i (π x₀ i) (π x i) ⟨h.mem_productChart_source.1 hx.1 i, (chartAt_pair x₀).mem_productChart_source.1 hx.2 i⟩
  ⟨(h.translateWitt (chartAt_pair x₀) hx.1 hx.2 fun i => (q i).1).1, ((chartAt_pair x₀).translateWitt h hx.2 hx.1 fun i => (q i).2).1⟩
theorem chart_derivs_blockDiag (hy : y ∈ c'.source) : toP c' (c' y) = blockOp (fun i => toP (c i) (c i (π y i))) ∧
    fromChartDeriv c' (c' y) = blockOp fun i => fromChartDeriv (c i) (c i (π y i)) := by
  have q := fun i => hc i (π y i) (π y i) ⟨h.mem_productChart_source.1 hy i, mem_chart_source _ _⟩
  have e := fun i => (c i).left_inv (h.mem_productChart_source.1 hy i)
  simp only [toP, fromChartDeriv, c'.left_inv hy, e]
  exact ⟨(h.translateWitt (chartAt_pair y) hy (mem_chart_source _ _) fun i => (q i).1).2,
    ((chartAt_pair y).translateWitt h (mem_chart_source _ _) hy fun i => (q i).2).2⟩
end ProjectiveVarieties2.OperatorModel.primeSelection2
