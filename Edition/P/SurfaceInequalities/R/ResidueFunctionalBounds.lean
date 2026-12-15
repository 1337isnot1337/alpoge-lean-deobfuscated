/- Reading edition
Defines residue functionals as linear maps, and bounds a functional on the span of an
orthonormal family and the residue sums at node pairs by the given norms.
-/

import P.SurfaceInequalities.F.FrameFunctionsWithPolarCorrections

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.FramesExistence

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] {S : NodalConfiguration L}
  (X : Frame Ω F) (M : GaussianRayAgreement Ω F S)

def residuePairing (hC : FunctionFieldInputs) (y : Place5 Ω F) (g : F) : F →ₗ[Ω] Ω where
  toFun q := X.residue4 y (g * q)
  map_add' q q' := by
    rw [mul_add]
    exact (hC.basisData3 Ω F X y _ _ 0).1
  map_smul' c q := by
    rw [Algebra.smul_def, mul_left_comm, (hC.basisData3 Ω F X y _ 0 c).2]
    rfl

theorem residueFunctional_apply (hC : FunctionFieldInputs) (y : Place5 Ω F) (g q : F) : residuePairing X hC y g q = X.residue4 y (g * q) := rfl

omit [Algebra L Ω] [IsCurveFunctionField Ω F] in
theorem functional_le_norm_on_span {ρ : ℕ} (b : Valuation Ω ℝ≥0) (ν : F → ℝ≥0) {η : Fin ρ → F} {w : Fin ρ → Ω}
    (hon : IsOrthonormal2 b ν fun j => (w j)⁻¹ • η j) (φ : F →ₗ[Ω] Ω) (hφ : ∀ k, b (φ (η k)) ≤ b (w k)) {q : F}
    (hq : q ∈ Submodule.span Ω (Set.range η)) : b (φ q) ≤ ν q := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hq
  have hw : ∀ k, w k ≠ 0 := fun k h => by
    have h1 := hon.apply k
    simp only [h, inv_zero, zero_smul] at h1
    rw [hon.apply_zero2] at h1
    exact zero_ne_one h1
  have e : ∑ k, a k • η k = ∑ k, (a k * w k) • (w k)⁻¹ • η k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hw k), mul_one]
  have h := hon fun k => a k * w k
  simp only at h
  rw [e, h, ← e, map_sum]
  refine b.map_sum_le fun k _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  calc b (a k) * b (φ (η k)) ≤ b (a k) * b (w k) := mul_le_mul_of_nonneg_left (hφ k) zero_le
    _ = b (a k * w k) := (map_mul _ _ _).symm
    _ ≤ _ := Finset.le_sup (f := fun i => b (a i * w i)) (Finset.mem_univ k)

theorem val_sub_residue_sum_le (hC : FunctionFieldInputs) {b : Valuation Ω ℝ≥0} (hF : GoodLocalFrame X b M) (hb2 : b 2 = 1) {β : S.ComponentPlace}
    (hβ : β ∈ S.nodeSupport2) {c : Ω} (hc : c ≠ 0) {y y' : Place5 Ω F} (hy : M.Over y β) (hy' : M.Over y' β)
    (hres : ∀ y'' ∈ ({y, y'} : Set (Place5 Ω F)), ∀ a, y''.OrderAtLeast3 0 a →
      2 * c * X.residue4 y'' (a / (M.gen X β * M.par β * (M.par β - M.par (S.other4 β)))) = y''.val a)
    (hRecursion4 : ∀ a ∈ M.CoordPolynomial β, (∃ a' ∈ M.CoordPolynomial β, ∃ a'' ∈ M.CoordPolynomial β, a = M.par β * a' + M.par (S.other4 β) * a'') →
      b (y.val a + y'.val a) ≤ b c)
    {η : F} {scaleCoeff δ : Ω} (hwk : scaleCoeff ≠ 0) (hδ : δ = 0 ∨ scaleCoeff = c ∧ δ = 1)
    (hη : ∃ a ∈ M.CoordPolynomial β, ∃ a' ∈ M.CoordPolynomial β, scaleCoeff⁻¹ • η * M.gen X β ^ 2 - algebraMap Ω F δ =
      M.par β * a + M.par (S.other4 β) * a') :
    b (δ - (X.residue4 y (nodeCorrectionTerm X M β * η) + X.residue4 y' (nodeCorrectionTerm X M β * η))) ≤ b scaleCoeff := by
  obtain ⟨a, ha, a', ha', he⟩ := hη
  have hParSumMem : M.par β * a + M.par (S.other4 β) * a' ∈ M.CoordPolynomial β := by
    have hp' : M.par (S.other4 β) ∈ M.CoordPolynomial β := by
      rw [← M.local_ring_swap_eq β]
      exact hF.parMem _
    rw [← M.mem_coordinateRing_criterion hC β] at ha ha' hp' ⊢
    exact add_mem (mul_mem ((M.mem_coordinateRing_criterion hC β).2 (hF.parMem β)) ha) (mul_mem hp' ha')
  have h2 : (2 : Ω) ≠ 0 := fun h => by
    rw [h, map_zero] at hb2
    exact zero_ne_one hb2
  obtain ⟨-, hx, -, hxy⟩ := hF.node β hβ
  have hg0 := hF.genNeZero β
  have hProdEq : nodeCorrectionTerm X M β * η = algebraMap Ω F scaleCoeff *
      (algebraMap Ω F δ * (1 / (M.gen X β * M.par β * (M.par β - M.par (S.other4 β)))) +
        (M.par β * a + M.par (S.other4 β) * a') / (M.gen X β * M.par β * (M.par β - M.par (S.other4 β)))) := by
    rw [← he, Algebra.smul_def, map_inv₀]
    unfold nodeCorrectionTerm
    have hw : algebraMap Ω F scaleCoeff ≠ 0 := (map_ne_zero _).2 hwk
    field_simp
    ring
  have hOverPair : ∀ y'' ∈ ({y, y'} : Set (Place5 Ω F)), M.Over y'' β →
      2 * c * X.residue4 y'' (nodeCorrectionTerm X M β * η) = scaleCoeff * (δ + y''.val (M.par β * a + M.par (S.other4 β) * a')) := by
    intro y'' hyMem hOver
    have h1 := hres y'' hyMem 1 (by simpa using y''.ordGe_zero_algebraMap hC.valZero 1)
    have h3 := hres y'' hyMem _ (hParSumMem.1 y'' hOver)
    rw [y''.val_one2 hC] at h1
    rw [hProdEq, (hC.basisData3 Ω F X y'' _ 0 scaleCoeff).2, (hC.basisData3 Ω F X y'' _ _ 0).1,
      (hC.basisData3 Ω F X y'' _ 0 δ).2]
    linear_combination scaleCoeff * δ * h1 + scaleCoeff * h3
  have hR := hOverPair y (by simp) hy
  have hR' := hOverPair y' (by simp) hy'
  have hμ := hRecursion4 _ hParSumMem ⟨a, ha, a', ha', rfl⟩
  have e1 : X.residue4 y (nodeCorrectionTerm X M β * η) = scaleCoeff * (δ + y.val (M.par β * a + M.par (S.other4 β) * a')) / (2 * c) := by
    rw [← hR]
    field_simp
  have e2 : X.residue4 y' (nodeCorrectionTerm X M β * η) =
      scaleCoeff * (δ + y'.val (M.par β * a + M.par (S.other4 β) * a')) / (2 * c) := by
    rw [← hR']
    field_simp
  have key : δ - (X.residue4 y (nodeCorrectionTerm X M β * η) + X.residue4 y' (nodeCorrectionTerm X M β * η)) =
      -(scaleCoeff * (y.val (M.par β * a + M.par (S.other4 β) * a') + y'.val (M.par β * a + M.par (S.other4 β) * a'))) /
        (2 * c) := by
    rw [e1, e2]
    rcases hδ with rfl | ⟨rfl, rfl⟩
    · field_simp
      ring
    · field_simp
      ring
  have hbc : 0 < b c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff b).2 hc)
  rw [key, map_div₀, Valuation.map_neg, map_mul, map_mul, hb2, one_mul, div_le_iff₀ hbc]
  exact mul_le_mul_of_nonneg_left hμ zero_le

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.FramesExistence
