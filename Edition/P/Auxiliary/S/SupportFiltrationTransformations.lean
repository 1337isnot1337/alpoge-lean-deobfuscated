/- Reading edition
Over infinite K, transports support filtrations and fibers under reindexing, shifts,
GL₂ and morphisms. At nonzero points dimension-preserving maps give a lower bound on
the target fiber norm. Step cancellation passes to fibers and yields a box-sum formula.
-/

module

public import P.Auxiliary.S.SupportFiltrationScores
import P.Auxiliary.P.ProductDataTransformations
import P.Auxiliary.G.GradedProjectionFiltrationSteps
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ}

theorem support_step_reindex_translate {k' : ℕ} (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).translate2 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.supportFiltration.step (a + (∑ v, q v : ℤ)) = D.supportFiltration.step a := by
  let R : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R' : Fin k' → ℕ := Function.extend e (fun v => (R v + q v).toNat) 0
  have hR : ∀ v, (R' (e v) : ℤ) = R v + q v := fun v => by
    simp only [R', R, e.injective.extend_apply]
    omega
  have hZeroOffRange : ∀ w ∉ Set.range e, R' w = 0 := fun w hw => Function.extend_apply' _ _ _ hw
  have int : ∀ v, IsIntegerStep (D.z v) (R v) := fun v => (D.int v).mono le_self_add
  have hIntExtended : ∀ w, IsIntegerStep (D'.z w) (R' w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      have := hR v
      rw [hz]
      exact ((D.int v).translate2 (q v)).mono (by simp only [R] at this; omega)
    · rw [h0 w hw, hZeroOffRange w hw]
      exact IsIntegerStep.zero_filtration
  have sum : ((∑ w, R' w : ℕ) : ℤ) = (∑ v, R v : ℕ) + ∑ v, q v := by
    rw [← Fintype.sum_of_injective e e.injective (fun v => R' (e v)) R' hZeroOffRange fun _ => rfl]
    simp only [Nat.cast_sum, hR, Finset.sum_add_distrib]
  rw [← BoundIndependence.step_with_bounds D R int, ← BoundIndependence.step_with_bounds D' R' hIntExtended]
  exact BoundIndependence.supportFiltration_shift (BoundIndependence.product_embed_eq (D := BoundIndependence.withBounds D R int) (D' := BoundIndependence.withBounds D' R' hIntExtended) hg hz h0 hR hZeroOffRange) sum a
theorem support_genericFiber_reindex_translate {k' : ℕ} (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).translate2 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.supportFiltration.eval2 (c • p) = (D.supportFiltration.eval2 p).translate2 (∑ v, q v : ℤ) := by
  refine Filtration2.ext (funext fun a => ?_)
  change (D'.supportFiltration.step a).eval2 (c • p) = (D.supportFiltration.step (a - (∑ v, q v : ℤ))).eval2 p
  rw [SaturatedFamily.eval_smul_of_ne_zero _ p hc, ← LocalModels.support_step_reindex_translate D D' e q hg hz h0, sub_add_cancel]
theorem support_step_mono (D D' : Data2 M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.supportFiltration.step a ≤ D'.supportFiltration.step a := fun e => by
  simpa only [SubmoduleModel.Sub.mapEnd_one] using
    BoundIndependence.supportFiltration_endo_le (f := 1) hg.symm (fun v b => (SubmoduleModel.Sub.mapEnd_one _).trans_le (hz v b)) a e
theorem support_step_changeCoordinates (D D' : Data2 M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.supportFiltration.step a = (D.supportFiltration.step a).changeCoordinates γ := by
  have int : ∀ v, IsIntegerStep (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← BoundIndependence.step_with_bounds D' D.R int]
  exact BoundIndependence.generatedFamily_changeCoordinates (D' := BoundIndependence.withBounds D' D.R int) γ hg hz rfl _
theorem support_genericFiber_changeCoordinates (D D' : Data2 M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.supportFiltration.eval2 p = D.supportFiltration.eval2 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  Filtration2.ext (funext fun a => (congrArg (SaturatedFamily.eval2 · p)
    (support_step_changeCoordinates D D' (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) hg hz a)).trans (SaturatedFamily.eval_change_coordinates _ _ p))
theorem support_step_hom {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A) (D : Data2 M k) (D' : Data2 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FiniteRankModel.mapFiltration φ hφ (D.z v)) (a : ℝ) :
    D'.supportFiltration.step a = (D.supportFiltration.step a).hom φ := by
  obtain ⟨R, h, h'⟩ := BoundIndependence.exists_common_bounds D D'
  rw [← BoundIndependence.step_with_bounds D R h, ← BoundIndependence.step_with_bounds D' R h']
  exact SaturatedFamily.ext (funext (BoundIndependence.saturatedFamily_hom_map (fun ι _ => dim_app_eq φ hφ ι) (D := BoundIndependence.withBounds D R h) (D' := BoundIndependence.withBounds D' R h') hg
    (fun v b => congrArg (Filtration2.step · b) (hz v)) rfl _))
theorem support_genericFiber_hom {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.relativeDimension (M := N) (φ.app Unit A) = FiniteRankModel.relativeDimension A) (D : Data2 M k) (D' : Data2 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FiniteRankModel.mapFiltration φ hφ (D.z v)) (p : K × K) :
    D'.supportFiltration.eval2 p = FiniteRankModel.mapFiltration φ hφ (D.supportFiltration.eval2 p) :=
  Filtration2.ext (funext fun a => (congrArg (SaturatedFamily.eval2 · p) (support_step_hom φ hφ D D' hg hz a)).trans (SaturatedFamily.eval_hom _ φ hφ p))
theorem norm_support_genericFiber_le_of_map {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.toFiltration3 (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm2 (D.supportFiltration.eval2 p) ≤ norm2 (D'.supportFiltration.eval2 p') := by
  obtain ⟨R, h, h'⟩ := BoundIndependence.exists_common_bounds D D'
  rw [← BoundIndependence.eval_with_bounds D R h, ← BoundIndependence.eval_with_bounds D' R h']
  set D₁ := BoundIndependence.withBounds D R h
  set D₁' := BoundIndependence.withBounds D' R h'
  have range : D₁'.totalRadius = D₁.totalRadius := rfl
  have hSumFirstMomentEq : ∑ v, (D₁'.z v).firstMoment = ∑ v, (D₁.z v).firstMoment :=
    Finset.sum_congr rfl fun v _ => (congrArg Filtration2.firstMoment (hz v)).trans (d.transfer_preserves_degree _)
  have hSumLe := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * D₁.totalRadius)) =>
    (d.rank_split_eq _ _).ge.trans (FiniteRankModel.dim_mono (map_sections_le d D₁ D₁' hg rfl hz (e + 1)))
  rw [D₁.sum_dim_sections_eq_norm_sq hp, ← range, D₁'.sum_dim_sections_eq_norm_sq hp', hSumFirstMomentEq, d.mass2] at hSumLe
  exact (sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (by linarith)
theorem endo_preserves_sections_and_fibers (D : Data2 M k) (f : M.toSubmoduleModel.endomorphismAlgebra) (hf : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D.z v).step a) :
    (∀ e, (D.sectionSpace e).mapEnd f ≤ D.sectionSpace e) ∧ (∀ e e', (D.saturatedFamilyAt e e').mapEnd f ≤ D.saturatedFamilyAt e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.supportFiltration.eval2 p).step a).mapEnd f ≤ (D.supportFiltration.eval2 p).step a :=
  ⟨BoundIndependence.product_endo_le rfl rfl hf, BoundIndependence.saturatedFamily_endo_le rfl rfl hf, fun p _ a => BoundIndependence.genericFiber_endo_le (BoundIndependence.supportFiltration_endo_le rfl hf a) p⟩
theorem cancelsOnSteps_support_genericFiber (n n' : M.F) (hn : Filtration2.IsOpposite n n') (D : Data2 M k) (hk : ∀ v, Filtration2.CancelsOnSteps n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : Filtration2.CancelsOnSteps n n' (D.supportFiltration.eval2 p) := fun a => by
  have word : SubmoduleModel.Generated {U | Filtration2.IsCellSplit n n' U} Unit ((D.supportFiltration.eval2 p).step a) := by
    rw [D.supportFiltration_eval_step, D.eval_generatedFamily_eq_diagonal _ hp]
    exact (D.word_saturatedFamily_and_sections (fun v b => .gen (hk v b)) _ _).1.map _
  simpa only [FiniteRankModel.filtration_pow_unit] using FiniteRankModel.compatible_of_generated hn (fun _ hU => hU) word
theorem support_genericFiber_box_sum (c : CellDecomposition M) (D D' : Data2 M k) (hg : D'.g = D.g)
    (hk : ∀ v, Filtration2.CancelsOnSteps c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.supportFiltration.eval2 p = D.supportFiltration.eval2 p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, hProjDecomp, total, hProjAction, steps, -, hCellSplitProj⟩ := c.exists_idempotent_of_opposite
  refine (Filtration2.box_eq_of_step_and_firstMoment_le (BoundIndependence.inf_smul_step_le_step_add hProjDecomp total steps fun m b => ?_) (le_of_eq ?_)).symm
  ·
    let translatedData : Data2 M k :=
      { D with z := fun v => (D.z v).translate2 (a v * m : ℤ), R := _, int := fun v => (D.int v).translate2 _ }
    have shift := support_step_reindex_translate D translatedData (.refl _) (fun v => a v * m) (fun v => ⟨1, (one_smul _ _).symm⟩) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) b
    rw [← Finset.sum_mul, ← Nat.cast_sum, Int.cast_mul, Int.cast_natCast] at shift
    change ((D.supportFiltration.step b).eval2 p).mapEnd (π m) ≤ _
    rw [← shift]
    refine BoundIndependence.genericFiber_endo_le (BoundIndependence.supportFiltration_endo_le (D := translatedData) hg (fun v b' => ?_) _) p
    rw [hz]
    exact BoundIndependence.proj_translate_step_le_add_smul hProjAction (fun b'' => (hCellSplitProj _).1 (hk v b'')) (a v) m b'
  · simp only [D.supportFiltration_degree_eq_sum hp, D'.supportFiltration_degree_eq_sum hp, hz, Filtration2.firstMoment_box, Filtration2.firstMoment_smul, Finset.sum_add_distrib,
      ← Finset.sum_mul, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_sum]
end LocalModels
end AuxiliaryTheory
