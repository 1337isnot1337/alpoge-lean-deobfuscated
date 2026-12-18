/- Reading edition
Shows that lattice translations give matching scalar multipliers for theta products at
sums and differences and for the corresponding products of individual coordinates.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.AdditionalResults.T.ThetaGrowthAndHermitianPositivity
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.ThetaTensorTranslations
open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Module

def complexTensor {I J : Type} (x : I → ℂ) (y : J → ℂ) : I × J → ℂ := fun p => x p.1 * y p.2

section
variable {I J : Type}

theorem complex_tensor_smul_smul (c d : ℂ) (x : I → ℂ) (y : J → ℂ) : complexTensor (c • x) (d • y) = (c * d) • complexTensor x y := by
  funext p
  simp only [complexTensor, Pi.smul_apply, smul_eq_mul]
  ring

theorem complex_tensor_smul_left (c : ℂ) (x : I → ℂ) (y : J → ℂ) : complexTensor (c • x) y = c • complexTensor x y := by
  funext p
  simp only [complexTensor, Pi.smul_apply, smul_eq_mul]
  ring

theorem complex_tensor_smul_right (c : ℂ) (x : I → ℂ) (y : J → ℂ) : complexTensor x (c • y) = c • complexTensor x y := by
  funext p
  simp only [complexTensor, Pi.smul_apply, smul_eq_mul]
  ring

theorem complex_tensor_ne_zero {x : I → ℂ} {y : J → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : complexTensor x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem to_tensor_ne_zero {x : I → Q} {y : J → Q} (hx : x ≠ 0) (hy : y ≠ 0) : toTensor2 x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem complex_tensor_map_embedding (e : Q →+* ℂ) (a : I → Q) (b : J → Q) : complexTensor (e ∘ a) (e ∘ b) = e ∘ toTensor2 a b := by
  funext p
  simp only [complexTensor, toTensor2, Function.comp_apply, map_mul]

theorem differentiable_complex_tensor [Fintype I] [Fintype J] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → I → ℂ} {f' : E → J → ℂ}
    (h : Differentiable ℂ f) (h' : Differentiable ℂ f') : Differentiable ℂ fun z => complexTensor (f z) (f' z) :=
  differentiable_pi.2 fun p => (differentiable_pi.1 h p.1).mul (differentiable_pi.1 h' p.2)

end

theorem exp_product_eq_of_add_eq (χ χ' a b c d : ℂ) (h : a + b = c + d) :
    χ * Complex.exp a * (χ' * Complex.exp b) = χ * Complex.exp c * (χ' * Complex.exp d) := by
  have e : Complex.exp a * Complex.exp b = Complex.exp c * Complex.exp d := by
    rw [← Complex.exp_add, ← Complex.exp_add, h]
  linear_combination χ * χ' * e

variable {g : ℕ}

theorem hfa2 (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : hermitianForm H (z + w) l = hermitianForm H z l + hermitianForm H w l := by
  simp only [hermitianForm, Matrix.mulVec_add, dotProduct_add]

theorem hFrameEstimate (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : hermitianForm H (z - w) l = hermitianForm H z l - hermitianForm H w l := by
  simp only [hermitianForm, Matrix.mulVec_sub, dotProduct_sub]

theorem hermitian_pairing_neg_left (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : hermitianForm H (-z) l = -hermitianForm H z l := by
  simp only [hermitianForm, Matrix.mulVec_neg, dotProduct_neg]

theorem hermitian_pairing_neg_right (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : hermitianForm H z (-l) = -hermitianForm H z l := by
  simp only [hermitianForm, star_neg, neg_dotProduct]

theorem cone_of_tensor_pair {ι : Type} [Fintype ι] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → ι → ℂ}
    (h : IsProjectiveTorusParametrization (RingHom.id ℂ) Λ X) : Cone Set.univ fun p : (Fin g → ℂ) × (Fin g → ℂ) => complexTensor (X p.1) (X p.2) := by
  have hd : Differentiable ℂ fun p : (Fin g → ℂ) × (Fin g → ℂ) => complexTensor (X p.1) (X p.2) :=
    differentiable_complex_tensor (h.diff.comp differentiable_fst) (h.diff.comp differentiable_snd)
  refine ⟨isOpen_univ, isPreconnected_univ, Transcendence.K.analyticOnNhd_of_differentiableOn2 isOpen_univ hd.differentiableOn,
    fun p _ => complex_tensor_ne_zero (h.ne _) (h.ne _), ?_, ?_⟩
  · obtain ⟨C, hC, hc⟩ := h.hCompact2
    refine ⟨C ×ˢ C, hC.prod hC, Set.subset_univ _, fun p _ => ?_⟩
    obtain ⟨z, hz, h1⟩ := hc p.1
    obtain ⟨w, hw, h2⟩ := hc p.2
    obtain ⟨c, e1⟩ := (h.inj _ _).2 h1
    obtain ⟨d, e2⟩ := (h.inj _ _).2 h2
    refine ⟨(z, w), ⟨hz, hw⟩, c * d, ?_⟩
    show complexTensor (X p.1) (X p.2) = (c * d) • complexTensor (X z) (X w)
    rw [e1, e2, complex_tensor_smul_smul]
  · intro p _ t c hc
    have key : ∀ i j, X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i = c * (X p.1 i * X p.2 j) := by
      intro i j
      have a1 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.1 i)
          (((ContinuousLinearMap.proj i).comp (fderiv ℂ X p.1)).comp (ContinuousLinearMap.fst ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.1).hasFDerivAt i).comp p hasFDerivAt_fst
      have a2 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.2 j)
          (((ContinuousLinearMap.proj j).comp (fderiv ℂ X p.2)).comp (ContinuousLinearMap.snd ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.2).hasFDerivAt j).comp p hasFDerivAt_snd
      have a3 := hasFDerivAt_pi'.1 (hd p).hasFDerivAt (i, j)
      have hDerivUnique := a3.unique (a1.mul a2)
      have hFderivEq : fderiv ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) => complexTensor (X p.1) (X p.2)) p t (i, j) =
          X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i := DFunLike.congr_fun hDerivUnique t
      rw [← hFderivEq, hc]
      rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne p.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne p.2)
    rw [Pi.zero_apply] at hi hj
    refine Prod.ext (h.hFderivInj p.1 t.1 (c - fderiv ℂ X p.2 t.2 j / X p.2 j) ?_)
      (h.hFderivInj p.2 t.2 (c - fderiv ℂ X p.1 t.1 i / X p.1 i) ?_)
    · funext i'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hj ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.2 t.2 j) hj
      linear_combination key i' j + X p.1 i' * e
    · funext j'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hi ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.1 t.1 i) hi
      linear_combination key i j' + X p.2 j' * e

variable {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ}

theorem theta_tensor_translate_left (h : AuxIndex2 Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    complexTensor (ϑ (z + l + w)) (ϑ (z + l - w)) = c • complexTensor (ϑ (z + w)) (ϑ (z - w)) ∧ complexTensor (ϑ (z + l)) (ϑ (z + l)) = c • complexTensor (ϑ z) (ϑ z) := by
  obtain ⟨χ, -, e⟩ := h.remaining_condition l hl
  refine ⟨_, ?_, by rw [e, complex_tensor_smul_smul]⟩
  rw [add_right_comm z l w, add_sub_right_comm z l w, e, e, complex_tensor_smul_smul]
  congr 1
  refine exp_product_eq_of_add_eq _ _ _ _ _ _ ?_
  rw [hfa2, hFrameEstimate]
  ring

theorem theta_tensor_translate_right (h : AuxIndex2 Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    complexTensor (ϑ (z + (w + l))) (ϑ (z - (w + l))) = c • complexTensor (ϑ (z + w)) (ϑ (z - w)) ∧
      complexTensor (ϑ (w + l)) (ϑ (-(w + l))) = c • complexTensor (ϑ w) (ϑ (-w)) := by
  obtain ⟨χ, -, e⟩ := h.remaining_condition l hl
  obtain ⟨χ', -, e'⟩ := h.remaining_condition (-l) (neg_mem hl)
  refine ⟨_, ?_, by rw [neg_add, e, e', complex_tensor_smul_smul]⟩
  rw [← add_assoc, show z - (w + l) = z - w + -l by abel, e, e', complex_tensor_smul_smul]
  congr 1
  refine exp_product_eq_of_add_eq _ _ _ _ _ _ ?_
  simp only [hfa2, hFrameEstimate, hermitian_pairing_neg_left, hermitian_pairing_neg_right]
  ring

theorem theta_tensor_translate_both (h : AuxIndex2 Λ H ϑ) {l m : Fin g → ℂ} (hl : l ∈ Λ) (hm : m ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    complexTensor (ϑ (z + l + (w + m))) (ϑ (z + l - (w + m))) = c • complexTensor (ϑ (z + w)) (ϑ (z - w)) ∧
      complexTensor (complexTensor (ϑ (z + l)) (ϑ (z + l))) (complexTensor (ϑ (w + m)) (ϑ (-(w + m)))) = c • complexTensor (complexTensor (ϑ z) (ϑ z)) (complexTensor (ϑ w) (ϑ (-w))) := by
  obtain ⟨c, h1, h2⟩ := theta_tensor_translate_left h hl z (w + m)
  obtain ⟨d, h3, h4⟩ := theta_tensor_translate_right h hm z w
  exact ⟨c * d, by rw [h1, h3, smul_smul], by rw [h2, h4, complex_tensor_smul_smul]⟩

end CanonicalHeights2.P.ThetaTensorTranslations

open CanonicalHeights2.P.ThetaTensorTranslations in
theorem CanonicalHeights2.P.theta_height_consequence_of_comparison (hk : CanonicalHeights2.ProjectiveHeightLaws) (quadratic_limit_of_bounded_defect : CanonicalHeights2.ApproximateParallelogramLimit) (cmp : CanonicalHeights2.HolomorphicCoordinateHeightComparison) : CanonicalHeights2.ThetaCanonicalHeightApproximation := by
  intro g G _ e Λ u hb I _ H y hs
  obtain ⟨ϑ, hT, hThetaNeZero, hThetaProjection⟩ := hs.ex
  obtain ⟨n, Λ', X, hle, hX⟩ := hb.consequence_of_common_and_shared
  obtain ⟨r, hr⟩ := ThetaArithmetic.T.exists_bounded_lattice_translate hb.localShiftPoint
  obtain ⟨B, hB⟩ := cmp ((Fin g → ℂ) × (Fin g → ℂ)) (I × I) ((I × I) × (I × I)) (Fin n × Fin n) e
    (fun p => complexTensor (ϑ (p.1 + p.2)) (ϑ (p.1 - p.2))) (fun p => complexTensor (complexTensor (ϑ p.1) (ϑ p.1)) (complexTensor (ϑ p.2) (ϑ (-p.2))))
    (fun p => complexTensor (X p.1) (X p.2)) (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r)
    (differentiable_complex_tensor (hT.diff.comp (differentiable_fst.add differentiable_snd))
      (hT.diff.comp (differentiable_fst.sub differentiable_snd)))
    (differentiable_complex_tensor (differentiable_complex_tensor (hT.diff.comp differentiable_fst) (hT.diff.comp differentiable_fst))
      (differentiable_complex_tensor (hT.diff.comp differentiable_snd) (hT.diff.comp differentiable_snd.neg)))
    (fun p => ⟨complex_tensor_ne_zero (hThetaNeZero _) (hThetaNeZero _), complex_tensor_ne_zero (complex_tensor_ne_zero (hThetaNeZero _) (hThetaNeZero _)) (complex_tensor_ne_zero (hThetaNeZero _) (hThetaNeZero _))⟩) (cone_of_tensor_pair hX)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (by
      rintro ⟨z, w⟩
      obtain ⟨l, hl, h1⟩ := hr z
      obtain ⟨m, hm, h2⟩ := hr w
      obtain ⟨c, h3, h4⟩ := theta_tensor_translate_both hT (neg_mem hl) (neg_mem hm) (z + l) (w + m)
      rw [add_neg_cancel_right, add_neg_cancel_right] at h3 h4
      obtain ⟨c1, e1⟩ := (hX.inj z (z + l)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hl))
      obtain ⟨c2, e2⟩ := (hX.inj w (w + m)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hm))
      refine ⟨(z + l, w + m), ⟨h1, h2⟩, c, c1 * c2, h3, h4, ?_⟩
      show complexTensor (X z) (X w) = (c1 * c2) • complexTensor (X (z + l)) (X (w + m))
      rw [← complex_tensor_smul_smul, ← e1, ← e2])
  have hy : ∀ a, y a ≠ 0 := by
    intro a h0
    obtain ⟨z, hz⟩ := hb.jet_block_map_eq_top a
    obtain ⟨c, hc⟩ := hThetaProjection z a hz
    refine hThetaNeZero z ?_
    rw [hc, h0]
    funext i
    simp
  have main : ∀ a b, |(CanonicalHeights2.ht ∘ y) (a + b) + (CanonicalHeights2.ht ∘ y) (a - b) - 2 * (CanonicalHeights2.ht ∘ y) a - (CanonicalHeights2.ht ∘ y) b -
      (CanonicalHeights2.ht ∘ y) (-b)| ≤ B := by
    intro a b
    obtain ⟨z, hz⟩ := hb.jet_block_map_eq_top a
    obtain ⟨w, hw⟩ := hb.jet_block_map_eq_top b
    obtain ⟨c1, e1⟩ := hThetaProjection (z + w) (a + b) (add_mem hz hw)
    obtain ⟨c2, e2⟩ := hThetaProjection (z - w) (a - b) (sub_mem hz hw)
    obtain ⟨zScalar, hzProjection⟩ := hThetaProjection z a hz
    obtain ⟨slotLabels, hwProjection⟩ := hThetaProjection w b hw
    obtain ⟨widthFactor, hNegWProjection⟩ := hThetaProjection (-w) (-b) (neg_mem hw)
    have h1 := hB (z, w) (CanonicalHeights2.toTensor2 (y (a + b)) (y (a - b))) (CanonicalHeights2.toTensor2 (CanonicalHeights2.toTensor2 (y a) (y a)) (CanonicalHeights2.toTensor2 (y b) (y (-b))))
      (c1 * c2) (zScalar * zScalar * (slotLabels * widthFactor)) (by
        show complexTensor (ϑ (z + w)) (ϑ (z - w)) = _
        rw [e1, e2, complex_tensor_smul_smul, complex_tensor_map_embedding]) (by
        show complexTensor (complexTensor (ϑ z) (ϑ z)) (complexTensor (ϑ w) (ϑ (-w))) = _
        rw [hzProjection, hwProjection, hNegWProjection, complex_tensor_smul_smul, complex_tensor_smul_smul, complex_tensor_smul_smul, complex_tensor_map_embedding, complex_tensor_map_embedding, complex_tensor_map_embedding])
    rw [(hk I I _ _).2.2.2.1 (hy _) (hy _),
      (hk (I × I) (I × I) _ _).2.2.2.1 (to_tensor_ne_zero (hy _) (hy _)) (to_tensor_ne_zero (hy _) (hy _)),
      (hk I I (y a) (y a)).2.2.2.1 (hy _) (hy _), (hk I I (y b) (y (-b))).2.2.2.1 (hy _) (hy _)] at h1
    simp only [Function.comp_apply]
    convert h1 using 2
    ring
  obtain ⟨h1, h2⟩ := quadratic_limit_of_bounded_defect G (CanonicalHeights2.ht ∘ y) B (fun a => (hk I I (y a) (y a)).1) main
  exact ⟨h1, 4 * B, h2⟩
