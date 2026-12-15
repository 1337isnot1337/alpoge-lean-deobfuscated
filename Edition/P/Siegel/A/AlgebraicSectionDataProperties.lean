/- Reading edition
Develops closure lemmas for algebraic functions on open sets and uses an identity
principle to show section data matches coordinates, satisfies the flag relation, and is
constant in transverse directions.
-/

import Mathlib
import P.Siegel.A.AlgebraicFunctionClosureFramework
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace Siegel2.AnalyticUniformization

section isAlgebraicFunction

variable {d : Type}

private lemma analyticOnNhd_mvEval [Fintype d] {κ : Type} {D : Set (d → ℂ)} {φ : (d → ℂ) → κ → ℂ}
    (h : ∀ k, AnalyticOnNhd ℂ (fun w => φ w k) D) (R : MvPolynomial κ ℂ) :
    AnalyticOnNhd ℂ (fun w => MvPolynomial.eval (φ w) R) D := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (A := ℂ) h R

private lemma analyticOnNhd_polyEval [Fintype d] {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, AnalyticOnNhd ℂ (fun w => ξ w k) D) (hφ : AnalyticOnNhd ℂ φ D)
    (R : Polynomial (MvPolynomial κ ℂ)) : AnalyticOnNhd ℂ (fun w => polyEvalAt R (ξ w) (φ w)) D := by
  have expand : ∀ w, polyEvalAt R (ξ w) (φ w) = ∑ i ∈ Finset.range (R.natDegree + 1),
      MvPolynomial.eval (ξ w) (R.coeff i) * φ w ^ i := by
    intro w
    unfold polyEvalAt
    rw [Polynomial.eval_eq_sum_range'
      (lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _))]
    simp [Polynomial.coeff_map]
  simp_rw [expand]
  intro w hw
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticOnNhd_mvEval hξ _ w hw).mul ((hφ w hw).pow i)

private lemma analyticOnNhd_coord [Fintype d] {D : Set (d → ℂ)} (i : d) :
    AnalyticOnNhd ℂ (fun w : d → ℂ => w i) D :=
  fun _ _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt _

private lemma algebraicOn_mvEval (n0 : hPos13) {κ : Type} {D : Set (d → ℂ)}
    {φ : (d → ℂ) → κ → ℂ} (h : ∀ k, isAlgebraicFunction D fun w => φ w k) (R : MvPolynomial κ ℂ) :
    isAlgebraicFunction D fun w => MvPolynomial.eval (φ w) R :=
  (n0 (d → ℂ) d D id).1 κ φ R h

private lemma algebraicOn_coord (n0 : hPos13) (D : Set (d → ℂ)) (i : d) : isAlgebraicFunction D fun w => w i := by
  show isAlgebraicOver D id fun w => w i
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.X i)

private lemma algebraicOn_polyEval (n0 : hPos13) {κ : Type} {D : Set (d → ℂ)} {ξ : (d → ℂ) → κ → ℂ}
    {φ : (d → ℂ) → ℂ} (hξ : ∀ k, isAlgebraicFunction D fun w => ξ w k) (hφ : isAlgebraicFunction D φ)
    (R : Polynomial (MvPolynomial κ ℂ)) : isAlgebraicFunction D fun w => polyEvalAt R (ξ w) (φ w) :=
  (n0 (d → ℂ) d D id).2.2.2.2.2 κ ξ φ R hξ hφ

private lemma algebraicOn_add (n0 : hPos13) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : isAlgebraicFunction D φ)
    (hψ : isAlgebraicFunction D ψ) : isAlgebraicFunction D fun w => φ w + ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).1

private lemma algebraicOn_mul (n0 : hPos13) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : isAlgebraicFunction D φ)
    (hψ : isAlgebraicFunction D ψ) : isAlgebraicFunction D fun w => φ w * ψ w :=
  ((n0 (d → ℂ) d D id).2.2.1 φ ψ hφ hψ).2

private lemma algebraicOn_const (n0 : hPos13) (D : Set (d → ℂ)) (c : ℂ) : isAlgebraicFunction D fun _ => c := by
  show isAlgebraicOver D id fun _ => c
  simpa using (n0 (d → ℂ) d D id).2.1 (MvPolynomial.C c)

private lemma algebraicOn_sub (n0 : hPos13) {D : Set (d → ℂ)} {φ ψ : (d → ℂ) → ℂ} (hφ : isAlgebraicFunction D φ)
    (hψ : isAlgebraicFunction D ψ) : isAlgebraicFunction D fun w => φ w - ψ w := by
  simpa [sub_eq_add_neg] using algebraicOn_add n0 hφ (algebraicOn_mul n0 (algebraicOn_const n0 D (-1)) hψ)

private lemma algebraicOn_finsetSum (n0 : hPos13) {D : Set (d → ℂ)} {ι : Type} (s : Finset ι)
    {φ : ι → (d → ℂ) → ℂ} (h : ∀ i ∈ s, isAlgebraicFunction D (φ i)) : isAlgebraicFunction D fun w => ∑ i ∈ s, φ i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using algebraicOn_const n0 D 0
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact algebraicOn_add n0 (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma eq_zero_of_vanishing_on_curve [Fintype d] (n1 : hNPos4) {a : ℂ → d → ℂ} {Δ : Set ℂ} {D : Set (d → ℂ)}
    (hA : GenericArcInDomain a Δ D) {δ : (d → ℂ) → ℂ} (han : AnalyticOnNhd ℂ δ D) (hn : isAlgebraicFunction D δ)
    (h0 : ∀ u ∈ Δ, δ (a u) = 0) : ∀ w ∈ D, δ w = 0 := by
  obtain ⟨u0, hu0⟩ := hA.ne
  exact (n1 d).1 D δ a u0 hA.isOpenDomain hA.conv.isPreconnected han hn (hA.ind u0 hu0)
    (Filter.eventually_of_mem (hA.isOpen.mem_nhds hu0) fun u hu => ⟨hA.maps hu, h0 u hu⟩)

end isAlgebraicFunction

private lemma fderiv_eq_zero_of_components {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] {f : E → ι → ℂ} {w z : E} (hf : DifferentiableAt ℂ f w)
    (h : ∀ i, fderiv ℂ (fun y => f y i) w z = 0) : fderiv ℂ f w z = 0 := by
  funext i
  have := congrArg (fun L : E →L[ℂ] ℂ => L z) (fderiv_apply hf i)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at this
  rw [← this, h i, Pi.zero_apply]

private lemma DefiningMatrices.poly_ne_zero {d ι : Type} (Q : DefiningMatrices d ι) (j : ι) : Q.P j ≠ 0 := by
  intro h
  have := Q.lc j
  rw [h, Polynomial.leadingCoeff_zero, zero_dvd_iff] at this
  exact Q.ne this

section GaussianRayAgreement

variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : Uniform2 g m}
  {v1 : Point3 g} {C : LocalChartModel U v1} {α : ℂ → Point3 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private lemma LocalChartData3.algebraicOn_sumElim (X : LocalChartData3 C α ρ a) (j : m ⊕ hNLeMul3 g × hNLeMul3 g) :
    isAlgebraicFunction X.D fun w => Sum.elim (X.ξ w) (fun e : hNLeMul3 g × hNLeMul3 g => X.hgZero2 w e.1 e.2) j := by
  refine ⟨X.Q.P j, X.Q.poly_ne_zero j, fun w hw => ?_⟩
  exact (X.frameEquations w hw).2 j

private lemma LocalChartData3.analyticOnNhd_xi (X : LocalChartData3 C α ρ a) (j : m) :
    AnalyticOnNhd ℂ (fun w => X.ξ w j) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.hAnalyticMiddle w hw) j

private lemma LocalChartData3.analyticOnNhd_sigma_apply (X : LocalChartData3 C α ρ a) (p : archimedeanSum g) :
    AnalyticOnNhd ℂ (fun w => X.σ w p) X.D :=
  fun w hw => analyticAt_pi_iff.1 (X.hAnalyticLeft w hw) p

private lemma LocalChartData3.algebraicOver_inl_of_vanishing (n0 : hPos13) (n1 : hNPos4) (X : LocalChartData3 C α ρ a)
    {φ : (d1 ⊕ d2 → ℂ) → ℂ} (han : AnalyticOnNhd ℂ φ X.D) (hn : isAlgebraicFunction X.D φ)
    {R : Polynomial (MvPolynomial d1 ℂ)} (hR : R ≠ 0)
    (h0 : ∀ u ∈ X.Δ, polyEvalAt R (fun i => a u (.inl i)) (φ (a u)) = 0) :
    isAlgebraicOver X.D (fun w i => w (.inl i)) φ := by
  have han' := analyticOnNhd_polyEval (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ)
    (fun i => analyticOnNhd_coord (Sum.inl i : d1 ⊕ d2)) han R
  have hn' := algebraicOn_polyEval (ξ := fun (w : d1 ⊕ d2 → ℂ) (i : d1) => w (.inl i)) (φ := φ) n0
    (fun i => algebraicOn_coord n0 X.D (Sum.inl i : d1 ⊕ d2)) hn R
  exact ⟨R, hR, eq_zero_of_vanishing_on_curve n1 X.arithmetic_action_preserves_curve han' hn' h0⟩

private lemma LocalChartData3.algebraicOn_xi (X : LocalChartData3 C α ρ a) (j : m) : isAlgebraicFunction X.D fun w => X.ξ w j := by
  simpa using X.algebraicOn_sumElim (.inl j)

private lemma LocalChartData3.algebraicOn_matrix_entry (X : LocalChartData3 C α ρ a) (k l : hNLeMul3 g) : isAlgebraicFunction X.D fun w => X.hgZero2 w k l := by
  simpa using X.algebraicOn_sumElim (.inr (k, l))

private lemma GaussianRayAgreement.algebraicOn_coord_comp_section (hInputA2 : algebraicRelationRestricts) (hRayInput : algebraicityFromRelation) (X : GaussianRayAgreement C α ρ a) (j : m) :
    isAlgebraicFunction X.D fun w => U.x (X.s w) j := by
  obtain ⟨u0, hu0⟩ := X.arithmetic_action_preserves_curve.ne
  have hT : (X.s '' X.D).Nonempty := ⟨X.s (a u0), a u0, X.arithmetic_action_preserves_curve.maps hu0, rfl⟩
  have hCoordsAnalytic : AnalyticOnNhd ℂ (fun v (p : archimedeanSum g) => U.x v (C.f p)) C.W := fun v hWitness =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.hAnalytic2 v (C.sub hWitness)) (C.f p)
  have hcont : ContinuousOn (fun v => U.x v j) C.W := fun v hWitness =>
    (analyticAt_pi_iff.1 (U.hAnalytic2 v (C.sub hWitness)) j).continuousAt.continuousWithinAt
  obtain ⟨R, ⟨_, ⟨basePoint, hw0, rfl⟩, hRAtBase⟩, hR⟩ := hInputA2 (archimedeanSum g) C.W (X.s '' X.D)
    (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen hCoordsAnalytic C.chart2 hcont (C.exists_poly_eval_ne_zero j)
    (Set.image_subset_iff.2 fun w hw => (X.mem_props w hw).1) hT
  have hCoordsEq : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.mem_props w hw).2.2 p
  refine hRayInput (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (archimedeanSum g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => U.x (X.s w) j) R X.arithmetic_action_preserves_curve.isOpenDomain X.arithmetic_action_preserves_curve.conv.isPreconnected
    (fun i => analyticOnNhd_coord i)
    (fun k => ⟨X.analyticOnNhd_xi (C.f k), X.algebraicOn_xi (C.f k)⟩) ⟨basePoint, hw0, ?_⟩ ?_
  · rw [← hCoordsEq basePoint hw0]
    exact hRAtBase
  · intro w hw
    show polyEvalAt R (fun p => X.ξ w (C.f p)) (U.x (X.s w) j) = 0
    rw [← hCoordsEq w hw]
    exact hR (X.s w) ⟨w, hw, rfl⟩

private lemma GaussianRayAgreement.coords_section_eq_xi (n0 : hPos13) (n1 : hNPos4) (hInputA2 : algebraicRelationRestricts) (hRayInput : algebraicityFromRelation) (X : GaussianRayAgreement C α ρ a) :
    ∀ w ∈ X.D, U.x (X.s w) = X.ξ w := by
  intro w hw
  funext j
  have han : AnalyticOnNhd ℂ (fun w => U.x (X.s w) j - X.ξ w j) X.D := fun w hw =>
    ((analyticAt_pi_iff.1 (U.hAnalytic2 _ (C.sub (X.mem_props w hw).1)) j).comp (X.analytic3 w hw)).sub
      (X.analyticOnNhd_xi j w hw)
  have hn := algebraicOn_sub n0 (X.algebraicOn_coord_comp_section hInputA2 hRayInput j) (X.algebraicOn_xi j)
  refine sub_eq_zero.1 (eq_zero_of_vanishing_on_curve n1 X.arithmetic_action_preserves_curve han hn (fun u hu => ?_) w hw)
  simp [X.extensionCandidates u hu, (X.val u hu).2.1]

private lemma GaussianRayAgreement.toBlocks12_eq_sym_mul_toBlocks22 (n0 : hPos13) (n1 : hNPos4) (hP : FrameReduction C α ρ a) (X : GaussianRayAgreement C α ρ a) :
    ∀ w ∈ X.D, (X.hgZero2 w).toBlocks₁₂ = sym (X.σ w) * (X.hgZero2 w).toBlocks₂₂ := by
  intro w hw
  ext i j
  have hsym : ∀ k, AnalyticOnNhd ℂ (fun w => sym (X.σ w) i k) X.D ∧
      isAlgebraicFunction X.D fun w => sym (X.σ w) i k := by
    intro k
    by_cases h : i ≤ k
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.analyticOnNhd_sigma_apply _, X.hPolynomialLeft _⟩
    · simp only [sym, Matrix.of_apply, h, ↓reduceDIte]
      exact ⟨X.analyticOnNhd_sigma_apply _, X.hPolynomialLeft _⟩
  have han : AnalyticOnNhd ℂ (fun w => X.hgZero2 w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.hgZero2 w (.inr k) (.inr j)) X.D := fun w hw =>
    (X.coeff_mem6 _ _ w hw).sub (Finset.analyticAt_fun_sum _ fun k _ =>
      ((hsym k).1 w hw).mul (X.coeff_mem6 _ _ w hw))
  have hn : isAlgebraicFunction X.D fun w => X.hgZero2 w (.inl i) (.inr j) -
      ∑ k, sym (X.σ w) i k * X.hgZero2 w (.inr k) (.inr j) :=
    algebraicOn_sub n0 (X.algebraicOn_matrix_entry _ _) (algebraicOn_finsetSum n0 _ fun k _ => algebraicOn_mul n0 (hsym k).2 (X.algebraicOn_matrix_entry _ _))
  have hz := eq_zero_of_vanishing_on_curve n1 X.arithmetic_action_preserves_curve han hn (fun u hu => ?_) w hw
  · simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, sub_eq_zero] using hz
  have hWitness : α u ∈ U.Ω := C.sub (hP.mem (X.sub hu))
  have hfl := congrArg (fun M => M i j) (C.flag (α u) hWitness)
  simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Matrix.of_apply] at hfl
  simp only [(X.val u hu).1, (X.val u hu).2.2, LocalChartModel.G, Matrix.smul_apply, smul_eq_mul]
  rw [hfl, Finset.mul_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma LocalChartData3.fderiv_eq_zero_of_inl_zero (n0 : hPos13) (n1 : hNPos4) (hPeriod2 : hSmulUnit)
    (X : LocalChartData3 C α ρ a) {φ : (d1 ⊕ d2 → ℂ) → ℂ} {ψ : ℂ → ℂ} (han : AnalyticOnNhd ℂ φ X.D)
    (hn : isAlgebraicFunction X.D φ) (hψ : isAlgebraicOver (ball 0 ρ) (fun u i => a u (.inl i)) ψ)
    (hCompEq16 : ∀ u ∈ X.Δ, φ (a u) = ψ u) :
    ∀ w ∈ X.D, ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ φ w z = 0 := by
  obtain ⟨R, hR, hRelation⟩ := hψ
  have halg := X.algebraicOver_inl_of_vanishing n0 n1 han hn hR fun u hu => by
    rw [hCompEq16 u hu]
    exact hRelation u (X.sub hu)
  exact hPeriod2.2 d1 d2 X.D φ X.arithmetic_action_preserves_curve.isOpenDomain han halg

private lemma GaussianRayAgreement.fderiv_sigma_eq_zero_of_inl_zero (n0 : hPos13) (n1 : hNPos4) (hPeriod2 : hSmulUnit) (hP : FrameReduction C α ρ a)
    (X : GaussianRayAgreement C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.σ w z = 0 :=
  fderiv_eq_zero_of_components (X.hAnalyticLeft w hw).differentiableAt fun p =>
    X.fderiv_eq_zero_of_inl_zero n0 n1 hPeriod2 (X.analyticOnNhd_sigma_apply p) (X.hPolynomialLeft p) (hP.coordAnalytic p)
      (fun u hu => by simp [(X.val u hu).1]) w hw z hz

private lemma GaussianRayAgreement.fderiv_section_eq_zero_of_inl_zero (n0 : hPos13) (n1 : hNPos4) (hPeriod2 : hSmulUnit) (hP : FrameReduction C α ρ a)
    (X : GaussianRayAgreement C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (z : d1 ⊕ d2 → ℂ)
    (hz : ∀ i, z (.inl i) = 0) : fderiv ℂ X.s w z = 0 := by
  have hSectionMem := (X.mem_props w hw).1
  have hCoordsDifferentiable : DifferentiableAt ℂ (fun v (p : archimedeanSum g) => U.x v (C.f p)) (X.s w) :=
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.hAnalytic2 _ (C.sub hSectionMem)) (C.f p)).differentiableAt
  have hSectionDifferentiable : DifferentiableAt ℂ X.s w := (X.analytic3 w hw).differentiableAt
  have heq : (fun v (p : archimedeanSum g) => U.x v (C.f p)) ∘ X.s =ᶠ[𝓝 w] fun y p => X.ξ y (C.f p) :=
    Filter.eventually_of_mem (X.arithmetic_action_preserves_curve.isOpenDomain.mem_nhds hw) fun y hy =>
      funext fun p => (X.mem_props y hy).2.2 p
  have hXiDifferentiable : DifferentiableAt ℂ (fun y (p : archimedeanSum g) => X.ξ y (C.f p)) w :=
    (analyticAt_pi_iff.2 fun p => X.analyticOnNhd_xi (C.f p) w hw).differentiableAt
  have hXiDerivZero : fderiv ℂ (fun y (p : archimedeanSum g) => X.ξ y (C.f p)) w z = 0 :=
    fderiv_eq_zero_of_components hXiDifferentiable fun p =>
      X.fderiv_eq_zero_of_inl_zero n0 n1 hPeriod2 (X.analyticOnNhd_xi (C.f p)) (X.algebraicOn_xi (C.f p))
        (hP.exists_poly_eval_ne_zero (C.f p)) (fun u hu => by simp [(X.val u hu).2.1]) w hw z hz
  apply C.chart2 _ hSectionMem
  rw [map_zero, ← ContinuousLinearMap.comp_apply, ← fderiv_comp w hCoordsDifferentiable hSectionDifferentiable, heq.fderiv_eq, hXiDerivZero]

end GaussianRayAgreement

theorem tangent_lift_holds2 : SectionDataPropertiesFromInputs := by
  intro n0 n1 hInputA2 hRayInput hPeriod2 g m d1 d2 _ _ _ U v1 C α ρ a hP X w hw
  exact ⟨X.coords_section_eq_xi n0 n1 hInputA2 hRayInput w hw, X.toBlocks12_eq_sym_mul_toBlocks22 n0 n1 hP w hw, fun z hz =>
    ⟨X.fderiv_sigma_eq_zero_of_inl_zero n0 n1 hPeriod2 hP w hw z hz, X.fderiv_section_eq_zero_of_inl_zero n0 n1 hPeriod2 hP w hw z hz⟩⟩

end Siegel2.AnalyticUniformization
