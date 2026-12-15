/- Reading edition
Relates differential forms built from coordinate families, shows field places yield
normalized valuations, and transfers the frame property between families whose forms agree
up to sign and scalar.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
import P.AbelianHeights.V.ValuationComapAndSupremumBound

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual
open scoped NNReal ENNReal

variable {F Ω : Type} [Field F] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 Ω] {g : ℕ}

namespace FrameTransfer

theorem tripleForm_eq_smul_one {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    tripleForm L ψ T = ψ • tripleForm L 1 T := by
  simp [tripleForm, smul_smul]

theorem triple_form_neg4 {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} (ψ : K) (T : Fin n → K) :
    tripleForm L (-ψ) T = -tripleForm L ψ T := by
  simp [tripleForm, neg_smul]

theorem isNormalized_of_fieldPlace {s : FinitePlace5} {w : Valuation Ω ℝ≥0} (h : IsLocallyDiscreteExtension s w) : isValueCompatible s w := by
  classical
  refine ⟨h.const, fun y => ?_⟩
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  obtain ⟨K, π, h₁, -, -, -, h₅⟩ := h.level {y}
  obtain ⟨n, hn⟩ := h₅ y (h₁ (by simp)) hy
  exact ⟨π ^ n, by rw [hn, map_zpow₀]⟩

theorem triple_form_ne_zero_of_algebraic_independent (hB : TopFormCoordinates) {K : Type} [Field K] [Algebra AlgebraicNumbers3 K] {n : ℕ} {ψ : K} {T : Fin n → K}
    (hT : AlgebraicIndependent AlgebraicNumbers3 T) (hψ : ψ ≠ 0) : tripleForm AlgebraicNumbers3 ψ T ≠ 0 := by
  rw [tripleForm_eq_smul_one]
  exact smul_ne_zero hψ ((hB AlgebraicNumbers3 K n T).2.1.1 hT)

theorem isFrame_of_tripleForm_eq (hB : TopFormCoordinates) {n : ℕ} {w : Valuation Ω ℝ≥0} {U V : Fin n → Ω} (hU : IsBoundedDifferentialFrame w U)
    (hV : ∀ i, w (V i) ≤ 1) {α β : Ω} (h : tripleForm AlgebraicNumbers3 α V = tripleForm AlgebraicNumbers3 β U ∨ tripleForm AlgebraicNumbers3 α V = -tripleForm AlgebraicNumbers3 β U)
    (hβ : β ≠ 0) (hw : w α = w β) : IsBoundedDifferentialFrame w V := by
  classical
  choose M hM₁ hM using fun i => hU.span (V i) (hV i)
  let A : Matrix (Fin n) (Fin n) Ω := M
  have hFormDet : ∀ φ : Ω, tripleForm AlgebraicNumbers3 φ V = tripleForm AlgebraicNumbers3 (φ * A.det) U := fun φ => (hB AlgebraicNumbers3 Ω n U).1 φ V A fun i => hM i
  have uniq : ∀ ψ ψ' : Ω, tripleForm AlgebraicNumbers3 ψ U = tripleForm AlgebraicNumbers3 ψ' U → ψ = ψ' := fun ψ ψ' e => by
    obtain ⟨y, -, hy⟩ := ((hB AlgebraicNumbers3 Ω n U).2.2 hU.basis).1 (tripleForm AlgebraicNumbers3 ψ U)
    exact (hy ψ rfl).trans (hy ψ' e).symm
  have hWDet : w (α * A.det) = w β := by
    rcases h with h | h
    · rw [uniq _ _ ((hFormDet α).symm.trans h)]
    · rw [uniq _ _ (((hFormDet α).symm.trans h).trans (triple_form_neg4 β U).symm), Valuation.map_neg]
  have hα : w α ≠ 0 := by rw [hw]; exact (Valuation.ne_zero_iff w).2 hβ
  have hDetOne : w A.det = 1 := by
    apply mul_left_cancel₀ hα
    rw [mul_one, ← map_mul, hWDet, hw]
  have hDetNe : A.det ≠ 0 := fun h₀ => by simp [h₀] at hDetOne
  have hadj : ∀ i j, w (A.adjugate i j) ≤ 1 := by
    intro i j
    let A' : Matrix (Fin n) (Fin n) w.integer := fun i j => ⟨A i j, hM₁ i j⟩
    have hA : A = w.integer.subtype.mapMatrix A' := by ext i j; rfl
    rw [hA, ← RingHom.map_adjugate]
    exact (A'.adjugate i j).2
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) Ω, N = A.det⁻¹ • A.adjugate := ⟨_, rfl⟩
  have hNA : N * A = 1 := by
    rw [hN, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hDetNe, one_smul]
  have hN₁ : ∀ i j, w (N i j) ≤ 1 := fun i j => by
    rw [hN, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hDetOne, inv_one, one_mul]
    exact hadj i j
  have hDiffEq : ∀ j, KaehlerDifferential.D AlgebraicNumbers3 Ω (U j) = ∑ k, N j k • KaehlerDifferential.D AlgebraicNumbers3 Ω (V k) := by
    intro j
    simp_rw [hM, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have hc : ∀ l, ∑ k, N j k * M k l = (N * A) j l := fun l => (Matrix.mul_apply ..).symm
    simp_rw [hc, hNA]
    simp [Matrix.one_apply]
  refine ⟨?_, hV, fun f hf => ?_⟩
  · refine ((hB AlgebraicNumbers3 Ω n U).2.2 hU.basis).2.1 V ((hB AlgebraicNumbers3 Ω n V).2.1.2 ?_)
    rw [hFormDet 1, one_mul, tripleForm_eq_smul_one]
    exact smul_ne_zero hDetNe ((hB AlgebraicNumbers3 Ω n U).2.1.1 hU.basis.1)
  · obtain ⟨a, ha₁, ha⟩ := hU.span f hf
    refine ⟨fun k => ∑ j, a j * N j k, fun k => w.map_sum_le fun j _ => ?_, ?_⟩
    · rw [map_mul]; exact mul_le_one' (ha₁ j) (hN₁ j k)
    · rw [ha]
      simp_rw [hDiffEq, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]

end FrameTransfer

public theorem productForm_eq_of_tripleForm_eq (hP : DifferentialTransfer) (a b : F →ₐ[AlgebraicNumbers3] Ω) {φ ψ ψ' : F} {x T T' : Fin g → F}
    (hx : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x) (h : tripleForm AlgebraicNumbers3 φ x = tripleForm AlgebraicNumbers3 ψ T) (h' : tripleForm AlgebraicNumbers3 φ x = tripleForm AlgebraicNumbers3 ψ' T') :
    productTripleForm a b φ x = tripleForm AlgebraicNumbers3 (a ψ * b ψ') (Fin.append (a ∘ T) (b ∘ T')) := by
  let i : Bool → (F →ₐ[AlgebraicNumbers3] Ω) := fun j => bif j then b else a
  let e : Fin (g + g) ≃ Bool × Fin g := finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm
  have key := hP Bool (fun _ => F) Ω i g (g + g) e (fun _ => φ) (fun j => bif j then ψ' else ψ) (fun _ => x)
    (fun j => bif j then T' else T) (fun _ => hx) (fun j => by cases j <;> assumption)
  have vec : ∀ y y' : Fin g → F, (fun n => i (e n).1 ((bif (e n).1 then y' else y) (e n).2)) =
      Fin.append (a ∘ y) (b ∘ y') := by
    intro y y'
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n <;>
      simp only [e, i, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Fin.append_left, Fin.append_right] <;> simp
  calc productTripleForm a b φ x = tripleForm AlgebraicNumbers3 (∏ j : Bool, i j φ) fun n => i (e n).1 (x (e n).2) := by
        unfold productTripleForm
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · simpa using (vec x x).symm
    _ = tripleForm AlgebraicNumbers3 (∏ j : Bool, i j (bif j then ψ' else ψ)) fun n => i (e n).1 ((bif (e n).1 then T' else T) (e n).2) :=
        key
    _ = _ := by
        congr 1
        · rw [Fintype.prod_bool, mul_comm]; rfl
        · exact vec T T'

public theorem frame_transfer_holds : FrameTransferStep := by
  intro K hF F Φ _ _ _ _ a b c s w g φ x t₁ t₂ hab hcb hx hφ hSign hw hVanish h₁ h₂
  have weak := FrameTransfer.isNormalized_of_fieldPlace hw
  obtain ⟨⟨T₁, ψ₁, c₁, e₁, v₁⟩, -⟩ := (K.dual_core_package F s (segmentPoint w a) g).2 _ _ h₁
  obtain ⟨⟨T₂, ψ₂, c₂, e₂, v₂⟩, -⟩ := (K.dual_core_package F s (segmentPoint w b) g).2 _ _ h₂
  subst v₁ v₂
  have frameRatio2 : IsBoundedDifferentialFrame w (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    (hF F F Φ a b s w weak g g T₁ T₂ hab hw c₁ c₂).1 hVanish
  have hComap3 : IsLocallyDiscreteExtension s (segmentPoint w c) := hw.comap2 c
  obtain ⟨T₃, c₃⟩ : ∃ T₃ : Fin g → F, IsSharpFrame s (segmentPoint w c) T₃ := by
    letI : Algebra F Φ := (c : F →+* Φ).toAlgebra
    haveI : IsScalarTower AlgebraicNumbers3 F Φ := IsScalarTower.of_algebraMap_eq fun r => (c.commutes r).symm
    obtain ⟨T', hT', hG⟩ := K.dual_foundation_bound F Φ s w g (g + g) x _ hx frameRatio2.basis (K.dual_core_upgrade Φ s w _ _ hw frameRatio2)
    exact (K.dual_core_package F s (segmentPoint w c) g).1 T' hComap3 hT' hG
  obtain ⟨psiTwo, e₃, -⟩ := ((K.dual_foundation AlgebraicNumbers3 F g T₃).2.2 c₃.frame.basis).1 (tripleForm AlgebraicNumbers3 φ x)
  refine ⟨segmentPoint w c psiTwo, ⟨hComap3, T₃, psiTwo, c₃.frame, e₃, rfl⟩, ?_⟩
  have hFormAB : productTripleForm a b φ x = tripleForm AlgebraicNumbers3 (a ψ₁ * b ψ₂) (Fin.append (a ∘ T₁) (b ∘ T₂)) :=
    productForm_eq_of_tripleForm_eq K.dual_foundation_pair a b hx e₁ e₂
  have hFormCB : productTripleForm c b φ x = tripleForm AlgebraicNumbers3 (c psiTwo * b ψ₂) (Fin.append (c ∘ T₃) (b ∘ T₂)) :=
    productForm_eq_of_tripleForm_eq K.dual_foundation_pair c b hx e₃ e₂
  have integral : ∀ {d : F →ₐ[AlgebraicNumbers3] Φ} {T : Fin g → F}, IsBoundedDifferentialFrame (segmentPoint w d) T →
      ∀ i, w (Fin.append (d ∘ T) (b ∘ T₂) i) ≤ 1 := fun hT i => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · rw [Fin.append_left]; exact hT.mem k
    · rw [Fin.append_right]; exact c₂.frame.mem k
  have hTripleFormNeZero : tripleForm AlgebraicNumbers3 φ x ≠ 0 := FrameTransfer.triple_form_ne_zero_of_algebraic_independent K.dual_foundation hx.1 hφ
  have hψ₁ : ψ₁ ≠ 0 := by rintro rfl; exact hTripleFormNeZero (by rw [e₁]; simp [tripleForm])
  have hψ₂ : ψ₂ ≠ 0 := by rintro rfl; exact hTripleFormNeZero (by rw [e₂]; simp [tripleForm])
  have pos₂ : 0 < w (b ψ₂) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ((map_ne_zero b).2 hψ₂))
  have hDualCore := fun ω t => (K.dual_core_package Φ s w (g + g)).2 ω t
  have le₁ : w (a ψ₁ * b ψ₂) ≤ w (c psiTwo * b ψ₂) := by
    have hNormAB : isFormNormAt s w (productTripleForm a b φ x) (w (a ψ₁ * b ψ₂)) := ⟨hw, _, _, frameRatio2, hFormAB, rfl⟩
    rcases hSign with h | h
    · exact (hDualCore _ _ hNormAB).2 _ _ (integral c₃.frame) (by rw [← h, hFormCB])
    · have := (hDualCore _ _ hNormAB).2 _ (-(c psiTwo * b ψ₂)) (integral c₃.frame)
        (by rw [FrameTransfer.triple_form_neg4, ← hFormCB, h, neg_neg])
      rwa [Valuation.map_neg] at this
  rw [map_mul, map_mul] at le₁
  have hSegmentLe : segmentPoint w a ψ₁ ≤ segmentPoint w c psiTwo := le_of_mul_le_mul_right le₁ pos₂
  refine ⟨hSegmentLe, fun hf => le_antisymm ?_ hSegmentLe, fun heq => ?_⟩
  · have hfConsequence := (hF F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).1 hf
    have hNormCB : isFormNormAt s w (productTripleForm c b φ x) (w (c psiTwo * b ψ₂)) := ⟨hw, _, _, hfConsequence, hFormCB, rfl⟩
    have le₂ : w (c psiTwo * b ψ₂) ≤ w (a ψ₁ * b ψ₂) := by
      rcases hSign with h | h
      · exact (hDualCore _ _ hNormCB).2 _ _ (integral c₁.frame) (by rw [h, hFormAB])
      · have := (hDualCore _ _ hNormCB).2 _ (-(a ψ₁ * b ψ₂)) (integral c₁.frame) (by rw [h, hFormAB, FrameTransfer.triple_form_neg4])
        rwa [Valuation.map_neg] at this
    rw [map_mul, map_mul] at le₂
    exact le_of_mul_le_mul_right le₂ pos₂
  · refine (hF F F Φ c b s w weak g g T₃ T₂ hcb hw c₃ c₂).2 (FrameTransfer.isFrame_of_tripleForm_eq K.dual_foundation frameRatio2
      (integral c₃.frame) (by rw [← hFormAB, ← hFormCB]; exact hSign)
      (mul_ne_zero ((map_ne_zero a).2 hψ₁) ((map_ne_zero b).2 hψ₂)) ?_)
    rw [map_mul, map_mul]
    exact congrArg (· * w (b ψ₂)) heq

end ArithmeticCore.AbelianHeights2.Semistable2
