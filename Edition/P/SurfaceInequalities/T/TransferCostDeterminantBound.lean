/- Reading edition
Shows the supremum norm is orthonormal for the standard basis and admissible, integral
matrices have integral determinant, and bounds the transfer cost by a log-determinant
difference.
-/

import P.SurfaceInequalities.L.LocalDropStatementGraph
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields ExistsParameterWitness
open scoped NNReal Matrix

namespace MatrixDropDeterminantBounds

variable {Ω : Type} [Field Ω] {r s : ℕ}

theorem sum_smul_basisFun_eq (a : Fin s → Ω) : ∑ i, a i • Pi.basisFun Ω (Fin s) i = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem supNorm_orthonormal_basisFun (b : Valuation Ω ℝ≥0) :
    IsOrthonormal2 b (fun w : Fin s → Ω => Finset.univ.sup fun a => b (w a)) (Pi.basisFun Ω (Fin s)) := by
  intro a
  simp only [sum_smul_basisFun_eq]

theorem det_valuation_le_one2 (b : Valuation Ω ℝ≥0) (M : Matrix (Fin r) (Fin r) Ω) (hM : ∀ i j, b (M i j) ≤ 1) :
    b M.det ≤ 1 := by
  let M' : Matrix (Fin r) (Fin r) b.integer := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = b.integer.subtype.mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact M'.det.2

section UniformGrowthWitnessExistence

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem supNorm_admissible2 : HasGaloisOrthonormalBasis (fun (b : NormalizedPlace L t) (w : Fin s → Ω) => Finset.univ.sup fun a => b.1 (w a)) ⊤ := by
  refine ⟨fun b => ⟨s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, supNorm_orthonormal_basisFun b.1⟩,
    FiniteIntermediateField.baseField9, s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, ?_,
    1, one_ne_zero, fun b _ => supNorm_orthonormal_basisFun b.1⟩
  intro γ b b' hbb a
  simp only [sum_smul_basisFun_eq]
  exact Finset.sup_congr rfl fun i _ => hbb (a i)

theorem sup_with_matrix_admissible (k : NormMeanDegreeAxioms) (h : FunctionFieldBase L t) {ν : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0}
    (hν : HasGaloisOrthonormalBasis ν ⊤) (Ξ : Matrix (Fin s) (Fin r) Ω) :
    HasGaloisOrthonormalBasis (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) ⊤ := by
  let g : (Fin r → Ω) →ₗ[Ω] (Fin r → Ω) × (Fin s → Ω) := LinearMap.prod LinearMap.id Ξ.mulVecLin
  have hP := ((k.degree L Ω t h (Fin r → Ω) (Fin s → Ω) (Fin r → Ω)).prod ν _ ⊤ ⊤ hν supNorm_admissible2).1
  have hG := (k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).sub _ _
    (LinearMap.range g) hP (by rw [Submodule.prod_top]; exact le_top)
  have hQ := ((k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).shift_div_gen_eq _
    (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) _ hG).1
  have hFstTop : (LinearMap.range g).map (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) = ⊤ := by
    rw [← LinearMap.range_comp]
    simp [g]
  rw [hFstTop] at hQ
  refine hQ.congr fun b v _ => ?_
  unfold quotientNorm2
  have hFiberSet : {x | ∃ w ∈ LinearMap.range g, LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω) w = v ∧
      (ν b w.1 ⊔ Finset.univ.sup fun a => b.1 (w.2 a)) = x} =
      {ν b v ⊔ Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)} := by
    ext x
    constructor
    · rintro ⟨w, ⟨z, rfl⟩, hz, rfl⟩
      simp only [g, LinearMap.fst_apply, LinearMap.prod_apply] at hz
      subst hz
      rfl
    · rintro rfl
      exact ⟨g v, ⟨v, rfl⟩, rfl, rfl⟩
  rw [hFiberSet, csInf_singleton]
  rfl

end UniformGrowthWitnessExistence

theorem drop_le_neglog_det_sub (b : Valuation Ω ℝ≥0) (hN : LocalNormProperties Ω (Fin r → Ω) (Fin r → Ω) b)
    {n n' : (Fin r → Ω) → ℝ≥0} (hl : HasOrthogonalBasis b n ⊤) (hl' : HasOrthogonalBasis b n' ⊤) {m m' : Matrix (Fin r) (Fin r) Ω}
    (hm : ∀ v, n v ≤ 1 → v ∈ Submodule.span b.integer (Set.range m)) (hm' : ∀ j, n' (m' j) ≤ 1)
    (hDetNeZero28 : m'.det ≠ 0) : drop n n' (⊤ : Submodule Ω (Fin r → Ω)) ≤ size2 (b m'.det) - size2 (b m.det) := by
  obtain ⟨r', e, c, hs, he, hce, hCommonProp⟩ := hN.common n n' ⊤ hl hl'
  have hr : r' = r := by
    have := HasOrthogonalBasis.finrank_eq_of_span_eq he hs
    rw [finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  subst hr
  rw [hCommonProp]
  have hc : ∀ k, c k ≠ 0 := by
    intro k hk
    have h1 : n' (c k • e k) = 1 := hce.apply k
    rw [hk, zero_smul, hce.apply_zero2] at h1
    exact zero_ne_one h1
  have hx : ∀ j, ∃ x : Fin r' → Ω, ∑ k, x k • e k = m' j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hs ▸ Submodule.mem_top)
  choose X hX using hx
  have hy : ∀ k, ∃ y : Fin r' → b.integer, ∑ l, y l • m l = e k := fun k =>
    (Submodule.mem_span_range_iff_exists_fun _).1 (hm _ (he.apply k).le)
  choose Y hY using hy
  let G : Matrix (Fin r') (Fin r') Ω := fun j k => X j k / c k
  let H : Matrix (Fin r') (Fin r') Ω := fun k l => (Y k l : Ω)
  have hG : ∀ j k, b (G j k) ≤ 1 := by
    intro j k
    have h1 := hce fun i => X j i / c i
    have h2 : ∑ i, (X j i / c i) • (c i • e i) = m' j := by
      rw [← hX j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, div_mul_cancel₀ _ (hc i)]
    rw [h2] at h1
    exact (Finset.le_sup (f := fun i => b (X j i / c i)) (Finset.mem_univ k)).trans (h1 ▸ hm' j)
  have hX' : Matrix.of X = G * Matrix.diagonal c := by
    ext j k
    rw [Matrix.of_apply, Matrix.mul_diagonal]
    exact (div_mul_cancel₀ _ (hc k)).symm
  have hMatEq : Matrix.of e = H * m := by
    ext k l
    rw [Matrix.of_apply, ← hY k]
    simp only [Finset.sum_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul]
    rfl
  have hMatrixMul : m' = Matrix.of X * Matrix.of e := by
    ext j l
    rw [← hX j]
    simp [Matrix.mul_apply]
  have hDetEq : m'.det = G.det * (∏ k, c k) * H.det * m.det := by
    rw [hMatrixMul, Matrix.det_mul, hX', hMatEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  have hmDetNe : m.det ≠ 0 := fun h0 => hDetNeZero28 (by rw [hDetEq, h0, mul_zero])
  have hle : b m'.det ≤ (∏ k, b (c k)) * b m.det := by
    rw [hDetEq, map_mul, map_mul, map_mul, map_prod]
    have h1 := det_valuation_le_one2 b G hG
    have h2 := det_valuation_le_one2 b H fun k l => (Y k l).2
    calc b G.det * (∏ k, b (c k)) * b H.det * b m.det
        ≤ 1 * (∏ k, b (c k)) * 1 * b m.det := by gcongr
      _ = (∏ k, b (c k)) * b m.det := by ring
  have hpos : 0 < b m'.det := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff b).2 hDetNeZero28
  have hcNonzero : ∀ k ∈ Finset.univ, b (c k) ≠ 0 := fun k _ => (Valuation.ne_zero_iff b).2 (hc k)
  have hbDetNe : b m.det ≠ 0 := (Valuation.ne_zero_iff b).2 hmDetNe
  have h3 := neg_log_le_of_le hpos hle
  rw [neg_log_mul (Finset.prod_ne_zero_iff.2 hcNonzero) hbDetNe, dim_prod2 _ _ hcNonzero] at h3
  linarith

end MatrixDropDeterminantBounds

theorem transfer_cost_proof : MatrixDropBoundsOfBase := by
  intro k L Ω _ _ _ t h r ν hν s Ξ
  have hA := MatrixDropDeterminantBounds.sup_with_matrix_admissible k.degreeSub h hν Ξ
  refine ⟨hA, ((k.degreeSub.degree L Ω t h (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)).drop_eq _ _ _ hν hA).1, ?_⟩
  intro b m m' hm hm' hDetNeZero28
  exact MatrixDropDeterminantBounds.drop_le_neglog_det_sub b.1 (k.degreeSub.norm Ω (Fin r → Ω) (Fin r → Ω) b.1) (hν.1 b) (hA.1 b) hm
    (fun j => sup_le (hm' j).1 (Finset.sup_le fun a _ => (hm' j).2 a)) hDetNeZero28

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
