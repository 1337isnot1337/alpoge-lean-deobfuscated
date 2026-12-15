/- Reading edition
Proves entrywise algebraicity is closed under matrix products, sums, scaling and
inversion, then shows the transition matrix of section data is analytic, invertible,
trivial on the arc, with algebraic logarithmic derivatives.
-/

import Mathlib
import P.Siegel.A.AlgebraicFunctionClosureFramework

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

section Closure
variable {d : Type} {D : Set (d → ℂ)}

private def IsAlgebraicMatrixOn {n p : Type} (D : Set (d → ℂ)) (M : (d → ℂ) → Matrix n p ℂ) : Prop :=
  ∀ i j, isAlgebraicFunction D fun w => M w i j

private theorem algebraicOn_add2 (h0 : hPos13) {φ ψ : (d → ℂ) → ℂ} (hφ : isAlgebraicFunction D φ) (hψ : isAlgebraicFunction D ψ) :
    isAlgebraicFunction D fun w => φ w + ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).1

private theorem algebraicOn_mul2 (h0 : hPos13) {φ ψ : (d → ℂ) → ℂ} (hφ : isAlgebraicFunction D φ) (hψ : isAlgebraicFunction D ψ) :
    isAlgebraicFunction D fun w => φ w * ψ w :=
  ((h0 _ d D id).2.2.1 φ ψ hφ hψ).2

private theorem algebraicOn_const2 (h0 : hPos13) (z : ℂ) : isAlgebraicFunction D fun _ => z := by
  have h := (h0 _ d D id).2.1 (MvPolynomial.C z)
  simp only [MvPolynomial.eval_C] at h
  exact h

private theorem algebraicOn_sum (h0 : hPos13) {κ : Type} (s : Finset κ) {f : κ → (d → ℂ) → ℂ}
    (hf : ∀ k, isAlgebraicFunction D (f k)) : isAlgebraicFunction D fun w => ∑ k ∈ s, f k w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using algebraicOn_const2 h0 (D := D) 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact algebraicOn_add2 h0 (hf k) ih

private theorem det_adjugate_eq_eval_generic {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    A.det = MvPolynomial.eval (fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ).det ∧
      ∀ i j, A.adjugate i j =
        MvPolynomial.eval (fun e : n × n => A e.1 e.2) ((mvPolynomialX n n ℂ).adjugate i j) := by
  have hX : (MvPolynomial.eval fun e : n × n => A e.1 e.2).mapMatrix (mvPolynomialX n n ℂ) = A := by
    ext i j
    simp [mvPolynomialX]
  refine ⟨?_, fun i j => ?_⟩
  · rw [RingHom.map_det, hX]
  · have h := congrFun (congrFun (RingHom.map_adjugate
      (MvPolynomial.eval fun e : n × n => A e.1 e.2) (mvPolynomialX n n ℂ)) i) j
    rw [hX] at h
    rw [← h]
    rfl

private theorem algebraicMatrix_mul (h0 : hPos13) {n p q : Type} [Fintype p] {A : (d → ℂ) → Matrix n p ℂ}
    {B : (d → ℂ) → Matrix p q ℂ} (hA : IsAlgebraicMatrixOn D A) (hB : IsAlgebraicMatrixOn D B) :
    IsAlgebraicMatrixOn D fun w => A w * B w := by
  intro i j
  simp only [Matrix.mul_apply]
  exact algebraicOn_sum h0 _ fun k => algebraicOn_mul2 h0 (hA i k) (hB k j)

private theorem algebraicMatrix_sub (h0 : hPos13) {n p : Type} {A B : (d → ℂ) → Matrix n p ℂ}
    (hA : IsAlgebraicMatrixOn D A) (hB : IsAlgebraicMatrixOn D B) : IsAlgebraicMatrixOn D fun w => A w - B w := by
  intro i j
  have h := algebraicOn_add2 h0 (hA i j) (algebraicOn_mul2 h0 (algebraicOn_const2 h0 (-1)) (hB i j))
  simpa [sub_eq_add_neg] using h

private theorem algebraicMatrix_sum_smul (h0 : hPos13) {κ n p : Type} [Fintype κ] {φ : κ → (d → ℂ) → ℂ}
    {B : κ → (d → ℂ) → Matrix n p ℂ} (hφ : ∀ k, isAlgebraicFunction D (φ k)) (hB : ∀ k, IsAlgebraicMatrixOn D (B k)) :
    IsAlgebraicMatrixOn D fun w => ∑ k, φ k w • B k w := by
  intro i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact algebraicOn_sum h0 _ fun k => algebraicOn_mul2 h0 (hφ k) (hB k i j)

private theorem algebraicMatrix_inv (h0 : hPos13) {n : Type} [Fintype n] [DecidableEq n]
    {A : (d → ℂ) → Matrix n n ℂ} (hA : IsAlgebraicMatrixOn D A) (hDetNeZero16 : ∀ w ∈ D, (A w).det ≠ 0) :
    IsAlgebraicMatrixOn D fun w => (A w)⁻¹ := by
  intro i j
  have hφ : ∀ e : n × n, isAlgebraicFunction D fun w => A w e.1 e.2 := fun e => hA e.1 e.2
  have hd : isAlgebraicFunction D fun w => (A w).det := by
    simp only [fun w => (det_adjugate_eq_eval_generic (A w)).1]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hadj : isAlgebraicFunction D fun w => (A w).adjugate i j := by
    simp only [fun w => (det_adjugate_eq_eval_generic (A w)).2 i j]
    exact (h0 _ d D id).1 _ _ _ hφ
  have hinv := (h0 _ d D id).2.2.2.1 _ hd hDetNeZero16
  have h := algebraicOn_mul2 h0 hinv hadj
  simpa [Matrix.inv_def, Ring.inverse_eq_inv] using h

end Closure

section GaussianRayAgreement
variable {g : ℕ} {m d1 d2 : Type} [Fintype m] [Fintype d1] [Fintype d2] {U : Uniform2 g m} {v1 : Point3 g}
  {C : LocalChartModel U v1} {α : ℂ → Point3 g} {ρ : ℝ} {a : ℂ → d1 ⊕ d2 → ℂ}

private theorem analytic_and_det_ne_zero :
    matrixAnalyticOn ℂ C.G C.W ∧ ∀ v ∈ C.W, (C.G v).det ≠ 0 := by
  refine ⟨fun i j v hWitness => ?_, fun v hWitness => ?_⟩
  · have h := ((C.analytic2 v hWitness).inv (C.ne v hWitness).1).mul (C.entryAnalytic i j v (C.sub hWitness))
    exact h
  · simp [LocalChartModel.G, (C.ne v hWitness).1, (C.ne v hWitness).2]

private theorem analytic_comp_section_and_det_ne_zero (X : GaussianRayAgreement C α ρ a) :
    matrixAnalyticOn ℂ (fun w => C.G (X.s w)) X.D ∧ ∀ w ∈ X.D, (C.G (X.s w)).det ≠ 0 := by
  refine ⟨fun i j w hw => ?_, fun w hw => analytic_and_det_ne_zero.2 _ (X.mem_props w hw).1⟩
  exact (analytic_and_det_ne_zero.1 i j _ (X.mem_props w hw).1).comp (X.analytic3 w hw)

private theorem fderiv_comp_section_eq (X : GaussianRayAgreement C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) :
    hNoPrimeFactor ℂ (fun y => C.G (X.s y)) w v = C.G (X.s w) *
      ∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) • C.B k (X.s w) := by
  have hDiff15 := (X.mem_props w hw).1
  have hchain : hNoPrimeFactor ℂ (fun y => C.G (X.s y)) w v = hNoPrimeFactor ℂ C.G (X.s w) (fderiv ℂ X.s w v) := by
    ext i j
    have hG := (analytic_and_det_ne_zero.1 i j _ hDiff15).differentiableAt
    have hs := (X.analytic3 w hw).differentiableAt
    simp only [hNoPrimeFactor, of_apply]
    rw [show (fun y => C.G (X.s y) i j) = (fun v => C.G v i j) ∘ X.s from rfl,
      fderiv_comp w hG hs, ContinuousLinearMap.comp_apply]
  rw [hchain]
  exact C.conn _ hDiff15 _

private theorem fderiv_coord_comp_section (X : GaussianRayAgreement C α ρ a) (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D)
    (v : d1 ⊕ d2 → ℂ) (k : archimedeanSum g) :
    fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w v) =
      fderiv ℂ (fun y => X.ξ y (C.f k)) w v := by
  have hDiff15 := (X.mem_props w hw).1
  have hx : DifferentiableAt ℂ (fun y => U.x y (C.f k)) (X.s w) :=
    (analyticAt_pi_iff.mp (U.hAnalytic2 _ (C.sub hDiff15)) (C.f k)).differentiableAt
  have hs := (X.analytic3 w hw).differentiableAt
  have heq : (fun y => U.x (X.s y) (C.f k)) =ᶠ[𝓝 w] fun y => X.ξ y (C.f k) :=
    Filter.eventually_of_mem (X.arithmetic_action_preserves_curve.isOpenDomain.mem_nhds hw) fun y hy => (X.mem_props y hy).2.2 k
  rw [← heq.fderiv_eq, show (fun y => U.x (X.s y) (C.f k)) = (fun y => U.x y (C.f k)) ∘ X.s from rfl,
    fderiv_comp w hx hs, ContinuousLinearMap.comp_apply]

private theorem block_derivative_eq (h1 : hNeg) (h2 : MatrixInvDetDerivative) [DecidableEq d1] [DecidableEq d2] (X : GaussianRayAgreement C α ρ a)
    (w : d1 ⊕ d2 → ℂ) (hw : w ∈ X.D) (i : d1 ⊕ d2) :
    logDeriv2 X.c i w = hNoPrimeFactor ℂ X.hgZero2 w (Pi.single i 1) * (X.hgZero2 w)⁻¹ - X.hgZero2 w *
      (∑ k, fderiv ℂ (fun y => U.x y (C.f k)) (X.s w) (fderiv ℂ X.s w (Pi.single i 1)) •
        C.B k (X.s w)) * (X.hgZero2 w)⁻¹ := by
  obtain ⟨hK, hDetNe7⟩ := analytic_comp_section_and_det_ne_zero X
  have hunit : IsUnit (C.G (X.s w)).det := isUnit_iff_ne_zero.mpr (hDetNe7 w hw)
  have hAnalyticInv : matrixAnalyticOn ℂ (fun y => (C.G (X.s y))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun y => C.G (X.s y)) hK).2.2 hDetNe7
  have hBasisVecResult := ((h1 ℂ _ X.D).1 _ _ _ X.hgZero2 _ X.coeff_mem6 hAnalyticInv).2 w hw (Pi.single i 1)
  have hinv := (h2 ℂ _ _ (fun y => C.G (X.s y)) w (Pi.single i 1)
    (fun p q => (hK p q).mono (Set.singleton_subset_iff.mpr hw)) (hDetNe7 w hw)).1
  have hGInvMul : (C.G (X.s w))⁻¹ * C.G (X.s w) = 1 := Matrix.nonsing_inv_mul _ hunit
  unfold logDeriv2 GaussianRayAgreement.c
  rw [hBasisVecResult, hinv, fderiv_comp_section_eq X w hw, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ hunit]
  simp only [add_mul, mul_neg, neg_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc, hGInvMul, Matrix.one_mul, sub_eq_add_neg]

private theorem algebraicOn_xi_and_matrix (X : GaussianRayAgreement C α ρ a) :
    (∀ j, isAlgebraicFunction X.D fun w => X.ξ w j) ∧ IsAlgebraicMatrixOn X.D X.hgZero2 := by
  have hPNeZero : ∀ j, X.Q.P j ≠ 0 := by
    intro j hj
    have hlc := X.Q.lc j
    rw [hj, Polynomial.leadingCoeff_zero, zero_dvd_iff] at hlc
    exact X.Q.ne hlc
  exact ⟨fun j => ⟨X.Q.P (.inl j), hPNeZero _, fun w hw => (X.frameEquations w hw).2 (.inl j)⟩,
    fun p q => ⟨X.Q.P (.inr (p, q)), hPNeZero _, fun w hw => (X.frameEquations w hw).2 (.inr (p, q))⟩⟩

private theorem algebraicMatrix_comp_section (hCompact5 : algebraicRelationRestricts) (h2b : algebraicityFromRelation) (X : GaussianRayAgreement C α ρ a) (k : archimedeanSum g) :
    IsAlgebraicMatrixOn X.D fun w => C.B k (X.s w) := by
  intro i j
  have hXAnalyticOnNhd : AnalyticOnNhd ℂ (fun y p => U.x y (C.f p)) C.W := fun v hWitness =>
    analyticAt_pi_iff.mpr fun p => analyticAt_pi_iff.mp (U.hAnalytic2 v (C.sub hWitness)) (C.f p)
  have hT : X.s '' X.D ⊆ C.W := by
    rintro _ ⟨w, hw, rfl⟩
    exact (X.mem_props w hw).1
  have hImageNonempty : (X.s '' X.D).Nonempty := by
    obtain ⟨u, hu⟩ := X.arithmetic_action_preserves_curve.ne
    exact ⟨_, _, X.arithmetic_action_preserves_curve.maps hu, rfl⟩
  obtain ⟨R, ⟨_, ⟨basePoint, hw0, rfl⟩, hBasePointMem⟩, hRT⟩ := hCompact5 (archimedeanSum g) C.W (X.s '' X.D)
    (fun y p => U.x y (C.f p)) (fun v => C.B k v i j) C.isOpen hXAnalyticOnNhd C.chart2
    (C.regularB k i j).continuousOn (C.algDomain k i j) hT hImageNonempty
  have hx : ∀ w ∈ X.D, (fun p => U.x (X.s w) (C.f p)) = fun p => X.ξ w (C.f p) :=
    fun w hw => funext fun p => (X.mem_props w hw).2.2 p
  have hAnalytic28 := (algebraicOn_xi_and_matrix X).1
  refine h2b (d1 ⊕ d2 → ℂ) (d1 ⊕ d2) (archimedeanSum g) X.D id (fun w p => X.ξ w (C.f p))
    (fun w => C.B k (X.s w) i j) R X.arithmetic_action_preserves_curve.isOpenDomain X.arithmetic_action_preserves_curve.conv.isPreconnected
    (fun l => analyticOnNhd_pi_iff.mp (analyticOnNhd_id (𝕜 := ℂ)) l)
    (fun p => ⟨analyticOnNhd_pi_iff.mp X.hAnalyticMiddle (C.f p), hAnalytic28 (C.f p)⟩) ⟨basePoint, hw0, ?_⟩ ?_
  · rw [← hx basePoint hw0]
    exact hBasePointMem
  · intro w hw
    have h := hRT (X.s w) ⟨w, hw, rfl⟩
    show polyEvalAt R (fun p => X.ξ w (C.f p)) (C.B k (X.s w) i j) = 0
    rw [← hx w hw]
    exact h

end GaussianRayAgreement

theorem block_derivative_formula_holds : TransitionMatrixFromInputs := by
  intro h1 h2 h0 hCompact5 h2b h4 g m d1 d2 _ _ _ _ _ U v1 C α ρ a X
  obtain ⟨hK, hDetNe7⟩ := analytic_comp_section_and_det_ne_zero X
  have hDetNeZero : ∀ w ∈ X.D, (X.hgZero2 w).det ≠ 0 := fun w hw => (X.mem_props w hw).2.1
  have hAnalyticInv : matrixAnalyticOn ℂ (fun w => (C.G (X.s w))⁻¹) X.D :=
    ((h1 ℂ _ X.D).2.2 _ (fun w => C.G (X.s w)) hK).2.2 hDetNe7
  obtain ⟨hAnalytic28, hDomainAux⟩ := algebraicOn_xi_and_matrix X
  have hopen : IsOpen X.D := X.arithmetic_action_preserves_curve.isOpenDomain
  refine ⟨((h1 ℂ _ X.D).1 _ _ _ X.hgZero2 _ X.coeff_mem6 hAnalyticInv).1, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp [GaussianRayAgreement.c, hDetNeZero w hw, hDetNe7 w hw]
  · intro u hu
    have hmem := X.arithmetic_action_preserves_curve.maps hu
    have hDetNeZero16 := hDetNe7 _ hmem
    rw [X.extensionCandidates u hu] at hDetNeZero16
    simp only [GaussianRayAgreement.c, (X.val u hu).2.2, X.extensionCandidates u hu]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDetNeZero16)
  · intro i p q
    have hMatrixEntryProperty : IsAlgebraicMatrixOn X.D fun w => hNoPrimeFactor ℂ X.hgZero2 w (Pi.single i 1) := fun p q =>
      h4.1 _ X.D (fun w => X.hgZero2 w p q) _ hopen (X.coeff_mem6 p q) (hDomainAux p q)
    have hXiDerivProperty : ∀ k, isAlgebraicFunction X.D fun w => fderiv ℂ (fun y => X.ξ y (C.f k)) w (Pi.single i 1) :=
      fun k => h4.1 _ X.D (fun w => X.ξ w (C.f k)) _ hopen (analyticOnNhd_pi_iff.mp X.hAnalyticMiddle _)
        (hAnalytic28 _)
    have key := algebraicMatrix_sub h0 (algebraicMatrix_mul h0 hMatrixEntryProperty (algebraicMatrix_inv h0 hDomainAux hDetNeZero))
      (algebraicMatrix_mul h0 (algebraicMatrix_mul h0 hDomainAux
        (algebraicMatrix_sum_smul h0 hXiDerivProperty fun k => algebraicMatrix_comp_section hCompact5 h2b X k))
        (algebraicMatrix_inv h0 hDomainAux hDetNeZero))
    obtain ⟨P, hP, hPPointwise⟩ := key p q
    refine ⟨P, hP, fun w hw => ?_⟩
    have h := block_derivative_eq h1 h2 X w hw i
    simp only [fderiv_coord_comp_section X w hw] at h
    show polyEvalAt P (id w) (logDeriv2 X.c i w p q) = 0
    rw [h]
    exact hPPointwise w hw
  · intro w hw i hi
    rw [block_derivative_eq h1 h2 X w hw i, hi]
    simp

end Siegel2.AnalyticUniformization
