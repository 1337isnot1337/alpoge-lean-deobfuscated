/- Reading edition
Characterizes nontrivial two-torsion points by a vanishing y-relation and roots of the
two-torsion polynomial, then uses this in assembling the final elliptic torsion statement
from its components.
-/

module
public import P.Consequences.U.UniformizationAndGaloisStatements
import P.Consequences.H.HeightInvarianceAndRootBound

public section

namespace ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion

open StatementData Module Matrix Polynomial

private lemma two_torsion_y_relation {W : WeierstrassCurve AlgebraicNumbers2} {u v : AlgebraicNumbers2}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    2 * v + W.a₁ * u + W.a₃ = 0 := by
  rw [two_smul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some] at h2
  have hy := (WeierstrassCurve.Affine.Point.some.inj h2).2
  simp only [WeierstrassCurve.Affine.negY] at hy
  linear_combination hy

private lemma two_torsion_x_root {W : WeierstrassCurve AlgebraicNumbers2} {u v : AlgebraicNumbers2}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    W.twoTorsionPolynomial.toPoly.IsRoot u :=
  WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hT
    (by rwa [two_smul] at h2)

theorem final_assembly_holds2 : FinalAssemblyStatement := by
  intro hU hScale hLatticeCoordBound hInvariant hPolynomialData exists_torsion_coordinates2 F _ _ W p _ hΔ hcSpec hp hGrowth
  have : IsAlgClosed AlgebraicNumbers2 := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ι⟩ : Nonempty (F →+* AlgebraicNumbers2) := inferInstance
  set mappedCurve := W.map ι with hMapEq73
  have hMappedDeltaNeZero : mappedCurve.Δ ≠ 0 := by rw [hMapEq73, WeierstrassCurve.map_Δ]; exact (map_ne_zero ι).2 hΔ
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq mappedCurve.Δ (n := 12) (by norm_num)
  have hDeltaNe : δ ≠ 0 := by rintro rfl; exact hMappedDeltaNeZero (by rw [← hδ]; ring)
  have hDeltaCastNe : (δ : ℂ) ≠ 0 := (map_ne_zero (algebraMap AlgebraicNumbers2 ℂ)).2 hDeltaNe
  set complexCurve := mappedCurve.map (algebraMap AlgebraicNumbers2 ℂ) with hCurveEq3
  have hDiscrEqDeltaPow : complexCurve.Δ = (δ : ℂ) ^ 12 := by rw [hCurveEq3, WeierstrassCurve.map_Δ, ← hδ, map_pow]; rfl
  have hC4Cast : complexCurve.c₄ = ((mappedCurve.c₄ : AlgebraicNumbers2) : ℂ) := by rw [hCurveEq3, WeierstrassCurve.map_c₄]; rfl
  have hC6Cast : complexCurve.c₆ = ((mappedCurve.c₆ : AlgebraicNumbers2) : ℂ) := by rw [hCurveEq3, WeierstrassCurve.map_c₆]; rfl
  have hrel : 1728 * (δ : ℂ) ^ 12 = (mappedCurve.c₄ : ℂ) ^ 3 - (mappedCurve.c₆ : ℂ) ^ 2 := by
    rw [← hDiscrEqDeltaPow, ← hC4Cast, ← hC6Cast]; exact complexCurve.c_relation
  obtain ⟨L₀, hUniformization⟩ := hU complexCurve (by rw [hDiscrEqDeltaPow]; exact pow_ne_zero _ hDeltaCastNe)
  set c : ℂ := (δ : ℂ) / 6 with hc
  have hc0 : c ≠ 0 := div_ne_zero hDeltaCastNe (by norm_num)
  obtain ⟨Λ₁, -, -, -, -, -, hScaledG2, hScaledG3⟩ := hScale L₀ c hc0
  obtain ⟨Λ, hLambdaSpec, -, -, -, hg₂, hg₃⟩ := hLatticeCoordBound Λ₁
  obtain ⟨L₀', hω₁, hω₂, hLatticeMem, hP', hD', hG2, hG3⟩ := hScale Λ c⁻¹ (inv_ne_zero hc0)
  have hGTwoScaled : Λ.g₂ = c⁻¹ ^ 4 * ((mappedCurve.c₄ : ℂ) / 12) := by rw [hg₂, hScaledG2, hUniformization.1, hC4Cast]
  have hGThreeScaled : Λ.g₃ = c⁻¹ ^ 6 * ((mappedCurve.c₆ : ℂ) / 216) := by rw [hg₃, hScaledG3, hUniformization.2, hC6Cast]
  have hper : IsCompatiblePeriodPair complexCurve L₀' := by
    refine ⟨?_, ?_⟩
    · rw [hG2, hGTwoScaled, hC4Cast]; field_simp
    · rw [hG3, hGThreeScaled, hC6Cast]; field_simp
  obtain ⟨e, x, y, he, hcov, hxy, hPeriodComparison⟩ := exists_torsion_coordinates2 mappedCurve L₀' p hMappedDeltaNeZero (by omega) hper
  obtain ⟨K, A, hEmbeddingMemK, hKFinite, hKSpec, hA, hKBound⟩ := hInvariant F ι W p e hp he hcov hGrowth
  have hf : mappedCurve.twoTorsionPolynomial.toPoly = W.twoTorsionPolynomial.toPoly.map ι := by
    simp [hMapEq73, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
  have h4 : mappedCurve.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have hcast : ∀ n : ℕ, ((n : AlgebraicNumbers2) : ℂ) = n := fun n => map_natCast (algebraMap AlgebraicNumbers2 ℂ) n
  have hDeltaPowMemK : δ ^ 12 ∈ K := by rw [hδ, hMapEq73, WeierstrassCurve.map_Δ]; exact hEmbeddingMemK _
  obtain ⟨L, hKL, hLFinite, hDegreeBound, hDeltaMemL, hroots⟩ := hPolynomialData K δ mappedCurve.twoTorsionPolynomial.toPoly hKFinite hDeltaPowMemK
    (Cubic.ne_zero_of_a_ne_zero h4) (Cubic.natDegree_of_a_ne_zero h4).le
    (fun i => by rw [hf, Polynomial.coeff_map]; exact hEmbeddingMemK _)
  have hEmbeddingMemL : ∀ t, ι t ∈ L := fun t => hKL (hEmbeddingMemK t)
  have : FiniteDimensional ℚ L := hLFinite
  have hNF : NumberField L := ⟨⟩
  have hSixDivDeltaMemL : 6 / δ ∈ L := div_mem (ofNat_mem L 6) hDeltaMemL
  have hC4MemL : mappedCurve.c₄ ∈ L := by rw [hMapEq73, WeierstrassCurve.map_c₄]; exact hEmbeddingMemL _
  have hC6MemL : mappedCurve.c₆ ∈ L := by rw [hMapEq73, WeierstrassCurve.map_c₆]; exact hEmbeddingMemL _
  have hj : ι (jInv2 W) = mappedCurve.c₄ ^ 3 / δ ^ 12 := by
    rw [hδ, hMapEq73, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]; simp only [jInv2, map_div₀, map_pow]
  refine ⟨L, hNF, ⟨ι (jInv2 W), hEmbeddingMemL _⟩, Λ, A, by omega, ?_, hLambdaSpec, ?_, hA, ?_⟩
  · let _ : Algebra F L := (ι.codRestrict L hEmbeddingMemL).toAlgebra
    exact ArithmeticResults.height_algebraMap_eq (L := L) (jInv2 W)
  · intro α hα
    refine hcSpec ((algebraMap AlgebraicNumbers2 ℂ).comp ι) L₀' (by rw [← WeierstrassCurve.map_map]; exact hper)
      α fun ω hω => ?_
    rw [hLatticeMem] at hω ⊢
    rw [mul_left_comm]
    exact hα _ hω
  refine ⟨?_, ?_, ⟨⟨(6 / δ) ^ 4 * mappedCurve.c₄ / 12, div_mem (mul_mem (pow_mem hSixDivDeltaMemL 4) hC4MemL) (ofNat_mem L 12)⟩,
    ⟨(6 / δ) ^ 6 * mappedCurve.c₆ / 216, div_mem (mul_mem (pow_mem hSixDivDeltaMemL 6) hC6MemL) (ofNat_mem L 216)⟩, ?_, ?_⟩,
    fun h a => (6 / δ) ^ 2 * x h a, fun h a => (6 / δ) ^ 3 * y h a, ?_, ?_⟩
  · rw [hGTwoScaled, hGThreeScaled]
    calc _ = (6 / (δ : ℂ)) ^ 12 * (((mappedCurve.c₄ : ℂ) ^ 3 - (mappedCurve.c₆ : ℂ) ^ 2) / 1728) := by rw [hc]; ring
      _ = 6 ^ 12 := by rw [← hrel]; field_simp
  · show ((ι (jInv2 W) : AlgebraicNumbers2) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3
    rw [hj, hGTwoScaled, hc]
    push_cast
    field_simp
    ring
  · show (((6 / δ) ^ 4 * mappedCurve.c₄ / 12 : AlgebraicNumbers2) : ℂ) = Λ.g₂
    rw [hGTwoScaled, hc]; push_cast; rw [show ((6 : AlgebraicNumbers2) : ℂ) = 6 from hcast 6,
      show ((12 : AlgebraicNumbers2) : ℂ) = 12 from hcast 12]; field_simp
  · show (((6 / δ) ^ 6 * mappedCurve.c₆ / 216 : AlgebraicNumbers2) : ℂ) = Λ.g₃
    rw [hGThreeScaled, hc]; push_cast; rw [show ((6 : AlgebraicNumbers2) : ℂ) = 6 from hcast 6,
      show ((216 : AlgebraicNumbers2) : ℂ) = 216 from hcast 216]; field_simp
  · intro h a
    have hPeriodScale : halfPeriodAddTorsionLift L₀' h a = c⁻¹ * halfPeriodAddTorsionLift Λ h a := by
      simp only [halfPeriodAddTorsionLift, torsionLift, hω₁, hω₂]; ring
    have hcc : c⁻¹⁻¹ * (c⁻¹ * halfPeriodAddTorsionLift Λ h a) = halfPeriodAddTorsionLift Λ h a := by field_simp
    obtain ⟨hx, hy⟩ := hxy h a
    rw [hPeriodScale, hP', hcc] at hx
    rw [hPeriodScale, hD', hcc] at hy
    constructor
    · push_cast; rw [hx, hc, show ((6 : AlgebraicNumbers2) : ℂ) = 6 from hcast 6]; field_simp
    · push_cast; rw [hy, hc, show ((6 : AlgebraicNumbers2) : ℂ) = 6 from hcast 6]; field_simp
  · intro σ hσ
    have hfσ : ∀ z ∈ L, σ z = z := (IntermediateField.mem_fixingSubgroup_iff L σ).1 hσ
    obtain ⟨g, hgA, hgU, hsend⟩ := hKBound σ (IntermediateField.fixingSubgroup_antitone hKL hσ)
    have hSigmaFixesCurve : mappedCurve.map (σ : AlgebraicNumbers2 →+* AlgebraicNumbers2) = mappedCurve := by
      rw [hMapEq73, WeierstrassCurve.map_map]
      congr 1
      exact RingHom.ext fun t => hfσ _ (hEmbeddingMemL t)
    have h2 : ∀ (u v : AlgebraicNumbers2) (hT : mappedCurve.toAffine.Nonsingular u v),
        2 • (.some u v hT : mappedCurve.toAffine.Point) = 0 → σ u = u ∧ σ v = v := by
      intro u v hT hTorsionCondition
      have hUMemL : u ∈ L := hroots u (two_torsion_x_root hT hTorsionCondition)
      have hVEq : v = -(mappedCurve.a₁ * u + mappedCurve.a₃) / 2 := by
        rw [eq_div_iff two_ne_zero]; linear_combination two_torsion_y_relation hT hTorsionCondition
      have ha₁ : mappedCurve.a₁ ∈ L := by rw [hMapEq73, WeierstrassCurve.map_a₁]; exact hEmbeddingMemL _
      have ha₃ : mappedCurve.a₃ ∈ L := by rw [hMapEq73, WeierstrassCurve.map_a₃]; exact hEmbeddingMemL _
      refine ⟨hfσ u hUMemL, hfσ v ?_⟩
      rw [hVEq]
      exact div_mem (neg_mem (add_mem (mul_mem ha₁ hUMemL) ha₃)) (ofNat_mem L 2)
    refine ⟨g, hgA, hgU, fun h a => ?_⟩
    obtain ⟨hx, hy⟩ := hPeriodComparison σ g hSigmaFixesCurve h2 hsend h a
    exact ⟨by rw [map_mul, hfσ _ (pow_mem hSixDivDeltaMemL 2), hx], by rw [map_mul, hfσ _ (pow_mem hSixDivDeltaMemL 3), hy]⟩

end ArithmeticResults.EllipticTorsionTheory.AnalyticTorsion
