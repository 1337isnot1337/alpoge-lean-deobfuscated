/- Reading edition
Shows that ℚ-linear functionals ℝ → ℚ commute with rational matrix multiplication, trace
pairings and the Heisenberg form, and uses this to prove the normalised lift statement.
-/

import Mathlib
import P.MixedShimura.H.HeisenbergFormAndCauchyRiemann
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type} [Fintype m] (l : ℝ →ₗ[ℚ] ℚ)
theorem map_rat_mul2 (q : ℚ) (x : ℝ) : l (q * x) = q * l x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem map_ratMatrix_mul_left (A : Matrix k m ℚ) (y : Matrix m n ℝ) : (realMatrix A * y).map l = A * y.map l := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, realMatrix, map_rat_mul2]
theorem map_mul_ratMatrix_right (y : Matrix k m ℝ) (A : Matrix m n ℚ) : (y * realMatrix A).map l = y.map l * A := by
  ext i j
  simp only [map_apply, Matrix.mul_apply, map_sum, realMatrix, mul_comm (y _ _), map_rat_mul2, mul_comm (l _)]
theorem realCast_mul (A : Matrix k m ℚ) (B : Matrix m n ℚ) : realMatrix (A * B) = realMatrix A * realMatrix B :=
  Matrix.map_mul (f := Rat.castHom ℝ)
theorem trace_pairing_map [Fintype n] (μ : Matrix m n ℝ) (A : Matrix m n ℚ) :
    ((realMatrix (μ.map l))ᵀ * realMatrix A).trace = l (μᵀ * realMatrix A).trace := by
  have h1 : ∀ Z : Matrix n n ℚ, (realMatrix Z).trace = (Z.trace : ℚ) := fun Z => by simp [trace, realMatrix]
  have h2 : ∀ Z : Matrix n n ℝ, l Z.trace = (Z.map l).trace := fun Z => by simp [trace]
  rw [h2, map_mul_ratMatrix_right, ← h1, realCast_mul]
  rfl
theorem exists_real_extension_functional [Fintype n] (ν : Matrix m n ℚ →ₗ[ℚ] ℚ) : ∃ ν' : Matrix m n ℝ →ₗ[ℝ] ℝ, ∀ x, ν' (realMatrix x) = ν x := by
  classical
  refine ⟨∑ i, ∑ j, (ν (single i j 1) : ℝ) • entryLinearMap ℝ ℝ i j, fun x => ?_⟩
  conv_rhs => rw [matrix_eq_sum_single x]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, Rat.cast_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (x i j) = x i j • single i j (1 : ℚ) by rw [smul_single, smul_eq_mul, mul_one], map_smul,
    smul_eq_mul, Rat.cast_mul, mul_comm]
  rfl
end
theorem heisenbergForm_map (l : ℝ →ₗ[ℚ] ℚ) (b : IsPowerProductForm g r ℚ) (y : IsPowerProductForm g r ℝ) : (scaledBoxBudget (realMatrix b) y).map l = scaledBoxBudget b (y.map l) := by
  have hJCast : Matrix.J (Fin g) ℝ = realMatrix (Matrix.J (Fin g) ℚ) := by
    ext (i | i) (j | j) <;> simp [realMatrix, Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  rw [scaledBoxBudget, Matrix.map_sub _ (map_sub l), hJCast, map_mul_ratMatrix_right, map_mul_ratMatrix_right, show (realMatrix b)ᵀ = realMatrix bᵀ from rfl, ← realCast_mul, map_ratMatrix_mul_left]
  rfl
theorem pairing_transpose {R : Type} [Field R] (x y : IsPowerProductForm g r R) : (scaledBoxBudget x y)ᵀ = scaledBoxBudget x y := by
  simp only [scaledBoxBudget, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel

theorem normalized_lift_proof : NormalizedLiftFromInputs := by
  intro mean connectedFamilyArith auxLemma translationMap liftLemma G g r d e _ _ h S Γ hc hconn X B y W 𝔫 hn
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  have hb := fun γ => real_matrix_mem_rational_span (W.mem γ)
  let N : Submodule ℝ (ReducedFourVertexData r ℝ) := Submodule.span ℝ {A | (∃ x ∈ baseChangeSubmodule ℝ B, ∃ x' ∈ baseChangeSubmodule ℝ B, A = scaledBoxBudget x x') ∨
    ∃ p ∈ S, ∃ q ∈ S, A = X.s₂ p.2.1 - X.s₂ q.2.1 ∨
      A = X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • scaledBoxBudget (X.v p.2.1 - X.v q.2.1) y}
  have n1 : ∀ x ∈ baseChangeSubmodule ℝ B, ∀ x' ∈ baseChangeSubmodule ℝ B, scaledBoxBudget x x' ∈ N := fun x hx x' hx' =>
    Submodule.subset_span (.inl ⟨x, hx, x', hx', rfl⟩)
  have hDiffMem : ∀ p ∈ S, ∀ q ∈ S, X.s₂ p.2.1 - X.s₂ q.2.1 ∈ N ∧
      X.s₁ p.2.1 - X.s₁ q.2.1 + (2 : ℝ)⁻¹ • scaledBoxBudget (X.v p.2.1 - X.v q.2.1) y ∈ N := fun p hp q hq =>
    ⟨Submodule.subset_span (.inr ⟨p, hp, q, hq, .inl rfl⟩), Submodule.subset_span (.inr ⟨p, hp, q, hq, .inr rfl⟩)⟩
  have hNSymm : ∀ A ∈ N, Aᵀ = A := fun A hA => by
    refine Submodule.span_le (p := LinearMap.eqLocus (transposeLinearEquiv _ _ ℝ ℝ).toLinearMap LinearMap.id)
      |>.2 ?_ hA
    rintro A (⟨x, -, x', -, rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    · exact pairing_transpose x x'
    · exact (X.ran p hp).2.2.2.2.sub (X.ran q hq).2.2.2.2
    · exact ((X.ran p hp).2.2.2.1.sub (X.ran q hq).2.2.2.1).add (IsSymm.smul (pairing_transpose _ _) _)
  have hShiftMem : ∀ γ, realMatrix (X.c γ) + scaledBoxBudget (realMatrix (X.b γ)) y ∈ N := fun γ => by
    obtain ⟨h1, -, h2⟩ := X.law γ p0 hp0
    have h3 : X.s₁ (act5 γ.1 p0.2.1) - _ + (2 : ℝ)⁻¹ • scaledBoxBudget (X.v (act5 γ.1 p0.2.1) - _) y ∈ N :=
      (hDiffMem _ (hc.exists_stabilize_of_monotone γ.1 γ.2 p0 hp0) p0 hp0).2
    have h4 := baseChange_stable W.diagonal_equalizer_stable γ _ (W.pt p0 hp0).1
    have h5 : scaledBoxBudget (repMatrix ℝ (X.π γ) * X.v p0.2.1) y = scaledBoxBudget (X.v p0.2.1) y := by
      conv_lhs => rw [← W.inv γ, pairing_invariant]
    rw [Matrix.mul_sub, W.inv] at h4
    refine Set.mem_of_eq_of_mem ?_ (N.sub_mem h3 (N.smul_mem (2 : ℝ)⁻¹ (n1 _ (hb γ) _ h4)))
    rw [h1, h2]
    simp only [pairing_eq_bilin, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h5 ⊢
    rw [h5]
    module
  have key : ∀ (l : ReducedFourVertexData r ℝ →ₗ[ℝ] ℝ) (μ : IsPowerProductForm g r ℚ →ₗ[ℚ] ℚ), (∀ x ∈ B, ∀ x' ∈ B, l (realMatrix (scaledBoxBudget x x')) = 0) →
      (∀ γ, l (realMatrix (X.c γ)) = μ (X.b γ)) → ∀ A ∈ N, l A = 0 := fun l μ h1 h2 A hA => by
    obtain ⟨μ', hμ⟩ := exists_real_extension_functional μ
    have h3 : ∀ x ∈ baseChangeSubmodule ℝ B, ∀ x' ∈ baseChangeSubmodule ℝ B, l (scaledBoxBudget x x') = 0 := fun x hx =>
      map_mem_of_span ⊥ (l ∘ₗ pairingBilin ℝ x) fun x' hx' => map_mem_of_span ⊥ (l ∘ₗ (pairingBilin ℝ).flip (realMatrix x'))
        (fun z hz => (congrArg l (realMatrix_heisenbergForm z x')).symm.trans (h1 z hz x' hx')) x hx
    obtain ⟨-, h4⟩ := liftLemma G g r d e h S Γ hc hconn X B y W l (μ' + l ∘ₗ (pairingBilin ℝ).flip y) h3 fun γ => by
      rw [map_add, h2, ← hμ]
      rfl
    refine Submodule.span_le (p := LinearMap.ker l) |>.2 ?_ hA
    rintro A (⟨x, hx, x', hx', rfl⟩ | ⟨p, hp, q, hq, rfl | rfl⟩)
    exacts [h3 x hx x' hx', (h4 p hp q hq).1, (h4 p hp q hq).2]
  obtain ⟨L, hL⟩ := (auxLemma _ _).2 N fun μ hμ l => key (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ (realMatrix (μ.map l))ᵀ)
    (-(l ∘ₗ (traceLinearMap _ ℝ ℝ ∘ₗ mulLeftLinearMap _ ℝ μᵀ ∘ₗ (pairingBilin ℝ).flip y).restrictScalars ℚ ∘ₗ ratToRealLinear2 _ _))
    (fun x hx x' hx' => (trace_pairing_map l μ _).trans (by
      rw [realMatrix_heisenbergForm, hμ _ (n1 _ (real_matrix_mem_rational_span hx) _ (real_matrix_mem_rational_span hx')), map_zero, Rat.cast_zero]))
    fun γ => (trace_pairing_map l μ _).trans (congrArg _ (by
      have := hμ _ (hShiftMem γ)
      rw [Matrix.mul_add, trace_add] at this
      rw [eq_neg_of_add_eq_zero_left this, map_neg]
      rfl))
  obtain ⟨relativeMass, hRelMassOne⟩ : ∃ l : ℝ →ₗ[ℚ] ℚ, l 1 = 1 := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have hMapCast : ∀ A : ReducedFourVertexData r ℚ, (realMatrix A).map relativeMass = A := fun A => by
    ext i j
    have := map_rat_mul2 relativeMass (A i j) 1
    rwa [mul_one, hRelMassOne, mul_one] at this
  have hmem : ∀ A ∈ N, A.map relativeMass ∈ L := fun A hA => ((auxLemma _ _).1 L A).1 (hL ▸ hA) relativeMass
  have hCastEq : ∀ γ : SubFamily g, realMatrix (repMatrix ℚ γ) = repMatrix ℝ γ := fun γ => by
    ext i j
    simp [realMatrix, repMatrix]
  have hFixed : ∀ γ, repMatrix ℚ (X.π γ) * y.map relativeMass = y.map relativeMass := fun γ => by rw [← map_ratMatrix_mul_left, hCastEq, W.inv]
  have hMemL : ∀ γ, X.c γ + scaledBoxBudget (X.b γ) (y.map relativeMass) ∈ L := fun γ => by
    have := hmem _ (hShiftMem γ)
    rwa [Matrix.map_add _ (map_add relativeMass), hMapCast, heisenbergForm_map] at this
  generalize y.map relativeMass = v₁ at hFixed hMemL
  have hScaledMem : ∀ x ∈ baseChangeSubmodule ℝ B, scaledBoxBudget x (y - realMatrix v₁) ∈ N := fun x hx => mem_of_annihilators_vanish N _ fun l hl =>
    functional_vanishes_on_baseChange W.subfamily_of_twisted_relation (l ∘ₗ (pairingBilin ℝ).flip (y - realMatrix v₁)) 0 0 (fun γ => by
      have h1 := hl _ (N.sub_mem (hShiftMem γ) (hL ▸ real_matrix_mem_rational_span (hMemL γ)))
      rw [real_matrix_add, realMatrix_heisenbergForm, add_sub_add_left_eq_sub, pairing_eq_bilin, pairing_eq_bilin, ← map_sub] at h1
      exact h1.trans (sub_zero 0).symm) x hx
  obtain ⟨Y, t1, t2, hYSpec⟩ := translationMap G g r d e h S Γ hc hconn X v₁
  have hPiEq : Y.π = X.π := congrArg PeriodicAnalyticData.π t1
  have f670928 : Y.pr = X.pr := congrArg PeriodicAnalyticData.pr t1
  have hBEq : Y.b = X.b := funext fun γ => by rw [(hYSpec γ).1, hFixed, add_sub_cancel_right]
  have hCEq : ∀ γ, Y.c γ = X.c γ + scaledBoxBudget (X.b γ) v₁ := fun γ => by
    have h1 : scaledBoxBudget v₁ (X.b γ + v₁) = -scaledBoxBudget (X.b γ) v₁ := by
      rw [pairing_eq_bilin, map_add, ← pairing_eq_bilin, ← pairing_eq_bilin, heisenbergForm_antisymm v₁ (X.b γ), show scaledBoxBudget v₁ v₁ = 0 from sub_self _, add_zero]
    rw [(hYSpec γ).2, hFixed, h1]
    module
  have hDiffMemSpan : ∀ p ∈ S, ∀ q ∈ S, X.v p.2.1 - X.v q.2.1 ∈ baseChangeSubmodule ℝ B := fun p hp q hq => by
    have := (baseChangeSubmodule ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
    rwa [sub_sub_sub_cancel_right] at this
  have hArith := (connectedFamilyArith G d e h S Γ hc hconn g X.toPeriodicAnalyticData).2 𝔫 hn
  refine ⟨v₁, Y, L, ⟨t1, t2, hYSpec⟩, ⟨by rw [hPiEq, f670928]; exact hn, ⟨hn.sp, fun A hA => ?_, fun a ha x hx => ?_,
    fun x hx x' hx' => ?_⟩, ⟨Y.spliceComm, mean G d e h S Γ hc hconn g Y.toPeriodicAnalyticData, hPiEq ▸ W.diagonal_equalizer_stable,
    fun γ => ⟨hBEq ▸ W.mem γ, hCEq γ ▸ hMemL γ⟩, by rw [hPiEq, hBEq]; exact W.subfamily_of_twisted_relation, fun l μ h1 h2 A hA => ?_⟩,
    fun p hp q hq => ?_, fun p hp => ⟨fun x hx => ⟨f670928 ▸ (W.pt p hp).2 _ (real_matrix_mem_rational_span hx), ?_⟩, fun a ha => ?_⟩⟩, hFixed⟩
  · have := congrArg (fun Z => Z.map relativeMass) (hNSymm _ (hL ▸ real_matrix_mem_rational_span hA))
    exact (hMapCast Aᵀ).symm.trans (this.trans (hMapCast A))
  · obtain ⟨s, t, rfl, -⟩ := hArith a ha
    rw [Matrix.sum_mul]
    refine B.sum_mem fun γ _ => ?_
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
    exact B.smul_mem _ (B.sub_mem (W.diagonal_equalizer_stable γ x hx) hx)
  · have := hmem _ (n1 _ (real_matrix_mem_rational_span hx) _ (real_matrix_mem_rational_span hx'))
    rwa [← realMatrix_heisenbergForm, hMapCast] at this
  · obtain ⟨l', hl'⟩ := exists_real_extension_functional l
    have := key l' (-μ - l ∘ₗ (pairingBilin ℚ).flip v₁) (fun x hx x' hx' => by rw [hl', h1 x hx x' hx', Rat.cast_zero])
      (fun γ => by
        have h3 := h2 γ
        rw [hCEq, hBEq, map_add] at h3
        rw [hl']
        refine congrArg _ (show _ = -μ _ - l (scaledBoxBudget _ _) by linarith)) _ (hL ▸ real_matrix_mem_rational_span hA)
    rwa [hl', Rat.cast_eq_zero] at this
  · rw [hL, (t2 _).1, (t2 _).1, (t2 _).2.1, (t2 _).2.1, (t2 _).2.2, (t2 _).2.2, sub_sub_sub_cancel_right]
    refine ⟨hDiffMemSpan p hp q hq, Set.mem_of_eq_of_mem ?_ (N.sub_mem (hDiffMem p hp q hq).2
      (N.smul_mem (2 : ℝ)⁻¹ (hScaledMem _ (hDiffMemSpan p hp q hq)))), (hDiffMem p hp q hq).1⟩
    rw [heisenbergForm_antisymm (realMatrix v₁), heisenbergForm_antisymm (realMatrix v₁)]
    simp only [pairing_eq_bilin, map_sub, LinearMap.sub_apply]
    module
  · rw [hL, (t2 _).1, heisenbergForm_antisymm, ← sub_add_sub_cancel _ y, pairing_eq_bilin, map_add]
    exact N.neg_mem (N.add_mem (n1 _ (real_matrix_mem_rational_span hx) _ (W.pt p hp).1) (hScaledMem _ (real_matrix_mem_rational_span hx)))
  · obtain ⟨s, t, rfl, -⟩ := hArith a ha
    rw [(t2 _).1, show toR _ = ratToRealLinear2 _ _ _ from rfl, map_sum, Matrix.sum_mul]
    refine Submodule.sum_mem _ fun γ _ => ?_
    have h1 := (baseChangeSubmodule ℝ B).sub_mem (baseChange_stable W.diagonal_equalizer_stable γ _ (W.pt p hp).1) (W.pt p hp).1
    rw [Matrix.mul_sub, W.inv, sub_sub_sub_cancel_right] at h1
    rw [show ratToRealLinear2 _ _ _ = realMatrix _ from rfl, cast_smul4, real_matrix_sub, ← cast_matrix_one2 ℚ, hCastEq, hCastEq, cast_matrix_one2, Matrix.smul_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← real_matrix_cast_mul, hFixed, sub_sub_sub_cancel_right]
    exact Submodule.smul_mem _ _ h1

end MixedShimura2.AnalyticUniformization
