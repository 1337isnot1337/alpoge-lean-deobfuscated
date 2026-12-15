/- Reading edition
Shows derivatives of matrix functions transforming linearly under the arithmetic action
transform equivariantly, and that admissible function algebras are closed under
vector-field derivatives, assembling two further conditional statements.
-/

import Mathlib
import P.Siegel.S.SymmetricCoordinatesAndMatrixCalculus
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ} {m : Type} [Fintype m] {U : Uniform2 g m} {f : archimedeanSum g → m} {𝓜 : Subalgebra ℂ (Point3 g → ℂ)}

theorem AdmissibleFunctionAlgebra.field (h : AdmissibleFunctionAlgebra U f 𝓜) {X : Point3 g → Point3 g} (hX : ∀ q, (fun v => X v q) ∈ 𝓜) {φ : Point3 g → ℂ}
    (hφ : φ ∈ 𝓜) : (fun v => fderiv ℂ φ v (X v)) ∈ 𝓜 := by
  have : (fun v => fderiv ℂ φ v (X v)) = fun v => ∑ q, X v q * fderiv ℂ φ v (Pi.single q 1) := by
    funext v
    conv_lhs => rw [pi_eq_sum_univ' (X v)]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [this]
  exact finset_sum_mem _ fun q => 𝓜.mul_mem (hX q) (h.shiftDerivation φ hφ _)

theorem deriv_equivariant_of_transform (action_identities_hold : ActionCocycleIdentities) {k l n : Type} [Fintype k] {F : Point3 g → Matrix k n ℂ} {F' : Point3 g → Matrix l n ℂ}
    (hF : matrixAnalyticOn ℂ F U.Ω) (hF' : matrixAnalyticOn ℂ F' U.Ω) {γ : SubFamily g} (hγ : γ ∈ U.Γ) (A : Matrix l k ℂ)
    (h : ∀ v ∈ U.Ω, F' (act5 γ v) = A * F v) {v : Point3 g} (hWitness : v ∈ U.Ω) (z : Point3 g) :
    hNoPrimeFactor ℂ F' (act5 γ v) (fderiv ℂ (act5 γ) v z) = A * hNoPrimeFactor ℂ F v z := by
  rw [← matrixFderiv_comp (fun i j => (hF' i j _ (U.exists_stabilize_of_monotone γ hγ v hWitness).1).differentiableAt)
    ((action_identities_hold g v).2 γ (U.boundary_condition_of_approx γ hγ v hWitness)).1.differentiableAt,
    matrixDeriv_congr_eventually (Filter.mem_of_superset (U.isOpen.mem_nhds hWitness) h), matrixDeriv_const_mul _ fun i j => hF i j v hWitness]

theorem admissible_algebra_step_of_inputs : VectorFrameFromInputs := by
  intro _ _ action_identities_hold hGeometricInput g m _ U f 𝓜 hM v1 hv1 W ι n hn hW hι hd hDegBound hHeight
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let W' : Point3 g → CoordinateFamily g := fun v => (ι v * (W v).det ^ n) • (W v).adjugate
  have hW' : EntrywiseMem 𝓜 W' := (EntrywiseMem.adjoin_eq_ev hW).smul (𝓜.mul_mem hι (𝓜.pow_mem (EntrywiseMem.det hW) n))
  have hAdjMul : ∀ v, W' v * W v = (ι v * (W v).det ^ (n + 1)) • (1 : CoordinateFamily g) := fun v => by
    simp only [W', Matrix.smul_mul, adjugate_mul, smul_smul]
    rw [pow_succ, mul_assoc]
  let L : Point3 g → Point3 g →ₗ[ℂ] Point3 g := fun v =>
    unsymLinear ∘ₗ LinearMap.mulRight ℂ (W' v) ∘ₗ LinearMap.mulLeft ℂ (W' v)ᵀ ∘ₗ symLinear
  have hL : ∀ v z, sym (L v z) = (W' v)ᵀ * sym z * W' v := fun v z =>
    sym_unsym_of_transpose_eq (A := (W' v)ᵀ * sym z * W' v) (by simp only [transpose_mul, sym_transpose2, transpose_transpose, Matrix.mul_assoc])
  let X : archimedeanSum g → Point3 g → Point3 g := fun p v => L v (Pi.single p 1)
  have hX : ∀ p q, (fun v => X p v q) ∈ 𝓜 := fun p q =>
    ((hW'.translateWitt.mul (EntrywiseMem.const (sym (Pi.single p 1)))).mul hW') q.1.1 q.1.2
  have hsym : EntrywiseMem 𝓜 (sym (g := g)) := fun i j => by
    simp only [sym_apply_eq_coord]
    exact (hM.co _).1
  let stackedMat : Point3 g → Matrix (hNLeMul3 g) (Fin g) ℂ := fun v => fromRows (sym v * W v) (W v)
  have hFieldMem : EntrywiseMem 𝓜 stackedMat := by
    rintro (i | i) j
    exacts [hsym.mul hW i j, hW i j]
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (act5 γ) v (X p v) = X p (act5 γ v) := by
    intro γ hγ v hWitness p
    obtain ⟨ε, hε, hl⟩ := hHeight γ hγ
    obtain ⟨h1, h2⟩ := hl v hWitness
    have hj := U.boundary_condition_of_approx γ hγ v hWitness
    set j := den γ.1 (sym v) with hjBound2
    have h3 : W' (act5 γ v) * j = (ε ^ (g * n + (g - 1))) • W' v := by
      simp only [W']
      rw [h1, adjugate_smul, adjugate_mul_distrib, det_smul, det_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, smul_smul, ← h2,
        Fintype.card_fin]
      congr 1
      ring
    have h4 : jᵀ * sym (X p (act5 γ v)) * j = sym (X p v) := by
      rw [hL, hL]
      calc _ = (W' (act5 γ v) * j)ᵀ * sym (Pi.single p 1) * (W' (act5 γ v) * j) := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = _ := by
            rw [h3, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, ← sq,
              hε, one_pow, one_smul]
    have h5 := hGeometricInput g γ v (X p v) hj
    rw [← h4] at h5
    have hu : IsUnit j := (isUnit_iff_isUnit_det j).2 hj.isUnit
    have hu' : IsUnit jᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hj.isUnit)
    exact sym_injective (hu'.mul_left_cancel (hu.mul_right_cancel h5))
  have hφ : ι v1 * (W v1).det ^ (n + 1) ≠ 0 := mul_ne_zero hDegBound (pow_ne_zero _ hd)
  have hd' : (W' v1).det ≠ 0 := fun h0 => by
    have := congrArg det (hAdjMul v1)
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ hφ this.symm
  refine ⟨X, fun v => fromCols (of fun i a => hNoPrimeFactor ℂ stackedMat v (X ⟨(a, a), le_rfl⟩ v) i a) (stackedMat v), hX, ?_, hinv,
    fun γ hγ => ?_, fun v _ => rfl, ?_, ?_⟩
  · rintro i (a | a)
    exacts [hM.field (hX _) (hFieldMem i a), hFieldMem i a]
  · obtain ⟨ε, hε, hl⟩ := hHeight γ hγ
    have h1 : ∀ v ∈ U.Ω, stackedMat (act5 γ v) = (ε • repMatrix ℂ γ) * stackedMat v := fun v hWitness => by
      have h2 : ∀ y, stackedMat y = fromRows (sym y) (1 : CoordinateFamily g) * W y := fun y => by
        rw [fromRows_mul, Matrix.one_mul]
      rw [h2, h2, (hl v hWitness).1, Matrix.smul_mul, ← Matrix.mul_assoc (repMatrix ℂ γ),
        ((action_identities_hold g v).2 γ (U.boundary_condition_of_approx γ hγ v hWitness)).2.2.1, Matrix.mul_smul, Matrix.mul_assoc]
    have han : matrixAnalyticOn ℂ stackedMat U.Ω := fun i j => hM.hAnalytic2 _ (hFieldMem i j)
    refine ⟨ε, hε, fun v hWitness => ?_⟩
    rw [← Matrix.smul_mul, mul_fromCols, h1 v hWitness]
    congr 1
    ext i a
    rw [of_apply, ← hinv γ hγ v hWitness, deriv_equivariant_of_transform action_identities_hold han han hγ _ h1 hWitness]
    rfl
  · have hu : IsUnit (W' v1) := (isUnit_iff_isUnit_det _).2 hd'.isUnit
    have hu' : IsUnit (W' v1)ᵀ := (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact hd'.isUnit)
    have := (Pi.basisFun ℂ (archimedeanSum g)).linearIndependent.map' (L v1) (LinearMap.ker_eq_bot.2 fun z z' h => by
      have h2 := congrArg sym h
      rw [hL, hL] at h2
      exact sym_injective (hu'.mul_left_cancel (hu.mul_right_cancel h2)))
    simpa [Function.comp_def] using this
  · have hG : fromCols (of fun i a => hNoPrimeFactor ℂ stackedMat v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (stackedMat v1) =
        fromBlocks 1 (sym v1) 0 1 * fromBlocks ((ι v1 * (W v1).det ^ (n + 1)) • (W' v1)ᵀ) 0
          (of fun i a => hNoPrimeFactor ℂ W v1 (X ⟨(a, a), le_rfl⟩ v1) i a) (W v1) := by
      rw [fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.zero_mul, zero_add]
      ext (i | i) (a | a)
      · show hNoPrimeFactor ℂ (fun v => sym v * W v) v1 (X ⟨(a, a), le_rfl⟩ v1) i a = _
        rw [matrixDeriv_mul (f := sym) (analyticAt_sym_apply analyticAt_id) (fun i j => hM.hAnalytic2 _ (hW i j) v1 hv1)]
        have h1 := matrixDeriv_sym (g := g) (differentiableAt_id (x := v1)) (X ⟨(a, a), le_rfl⟩ v1)
        rw [fderiv_id] at h1
        rw [show hNoPrimeFactor ℂ sym v1 _ = sym (X ⟨(a, a), le_rfl⟩ v1) from h1, hL, sym_single_diag, Matrix.mul_assoc,
          hAdjMul, Matrix.mul_smul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, mul_single_apply_same,
          mul_one]
        rfl
      all_goals rfl
    rw [hG, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul, det_transpose, det_one]
    exact mul_ne_zero (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hφ) hd') hd)

theorem isAlgebraicOver.mono {E d : Type} {D D' : Set E} {a : E → d → ℂ} {φ : E → ℂ} (h : isAlgebraicOver D a φ) (hD : D' ⊆ D) :
    isAlgebraicOver D' a φ := h.imp fun _ hP => ⟨hP.1, fun w hw => hP.2 w (hD hw)⟩

theorem admissible_function_result_of_inputs : CanonicalFormFromInputs := by
  intro _ action_identities_hold n0 g m _ U f 𝓜 hM v1 hv1 hch X G hF
  let x : Point3 g → archimedeanSum g → ℂ := fun v p => U.x v (f p)
  have hx : ∀ v ∈ U.Ω, ∀ z k, fderiv ℂ x v z k = fderiv ℂ (fun y => U.x y (f k)) v z := fun v hWitness z k => by
    rw [(hasFDerivAt_pi'.1 (analyticAt_pi_iff.2 fun p => hM.hAnalytic2 _ (hM.co p).2 v hWitness :
      AnalyticAt ℂ x v).differentiableAt.hasFDerivAt k).fderiv]
    rfl
  let Ξ : Point3 g → Matrix (archimedeanSum g) (archimedeanSum g) ℂ := fun v => of fun p k => fderiv ℂ (fun y => U.x y (f k)) v (X p v)
  let N : Point3 g → MatrixFamily g ℂ := fun v => (G v)ᵀ * Matrix.J (Fin g) ℂ * G v
  let Y : archimedeanSum g → Point3 g → MatrixFamily g ℂ := fun p v => (G v)ᵀ * Matrix.J (Fin g) ℂ * hNoPrimeFactor ℂ G v (X p v)
  have hG : EntrywiseMem 𝓜 G := hF.hGMem9
  have hFieldXi : EntrywiseMem 𝓜 Ξ := fun p k => hM.field (hF.mulVec_mem_of_mem_product p) (hM.co k).2
  have hN : EntrywiseMem 𝓜 N := (hG.translateWitt.mul (EntrywiseMem.const _)).mul hG
  have hY : ∀ p, EntrywiseMem 𝓜 (Y p) := fun p =>
    (hG.translateWitt.mul (EntrywiseMem.const _)).mul fun i j => hM.field (hF.mulVec_mem_of_mem_product p) (hG i j)
  have han : matrixAnalyticOn ℂ G U.Ω := fun i j => hM.hAnalytic2 _ (hG i j)
  have hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, Ξ (act5 γ v) = Ξ v ∧ N (act5 γ v) = N v ∧ ∀ p, Y p (act5 γ v) = Y p v := by
    intro γ hγ v hWitness
    obtain ⟨ε, hε, hl⟩ := hF.stab γ hγ
    have h1 : ∀ A B : MatrixFamily g ℂ, (ε • (repMatrix ℂ γ * A))ᵀ * Matrix.J (Fin g) ℂ * (ε • (repMatrix ℂ γ * B)) =
        Aᵀ * Matrix.J (Fin g) ℂ * B := fun A B => by
      conv_rhs => rw [← symplectic_transpose_mul_J_mul ℂ γ]
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hε, one_smul, transpose_mul,
        Matrix.mul_assoc]
    refine ⟨?_, by simp only [N, hl v hWitness, h1], fun p => ?_⟩
    · ext p k
      have hk : matrixAnalyticOn ℂ (fun y => of fun (_ _ : Unit) => U.x y (f k)) U.Ω := fun _ _ => hM.hAnalytic2 _ (hM.co k).2
      have := deriv_equivariant_of_transform action_identities_hold hk hk hγ 1 (fun y hy => by rw [Matrix.one_mul, (U.exists_stabilize_of_monotone γ hγ y hy).2]) hWitness (X p v)
      rw [Matrix.one_mul, hF.vectorFieldEquivariant γ hγ v hWitness] at this
      exact congrFun (congrFun this ()) ()
    · simp only [Y]
      rw [← hF.vectorFieldEquivariant γ hγ v hWitness, deriv_equivariant_of_transform action_identities_hold han han hγ (ε • repMatrix ℂ γ)
        (fun y hy => by rw [hl y hy, Matrix.smul_mul]) hWitness, hl v hWitness, Matrix.smul_mul (a := ε) (repMatrix ℂ γ), h1]
  have hL : ∀ v ∈ U.Ω, ∀ t : archimedeanSum g → ℂ, fderiv ℂ x v (∑ p, t p • X p v) = t ᵥ* Ξ v := fun v hWitness t => by
    funext k
    rw [hx v hWitness]
    simp only [map_sum, map_smul, smul_eq_mul, vecMul, dotProduct, Ξ, of_apply]
  let W : Set (Point3 g) := {v | v ∈ U.Ω ∧ (Ξ v).det ≠ 0 ∧ (G v).det ≠ 0}
  have hWOpen : IsOpen W := isOpen_iff_mem_nhds.2 fun v hWitness =>
    Filter.Eventually.and (U.isOpen.mem_nhds hWitness.1)
      (((hM.hAnalytic2 _ hFieldXi.det v hWitness.1).continuousAt.eventually_ne hWitness.2.1).and
        ((hM.hAnalytic2 _ hG.det v hWitness.1).continuousAt.eventually_ne hWitness.2.2))
  have hsur : ∀ v ∈ W, ∀ y, fderiv ℂ x v (∑ p, (y ᵥ* (Ξ v)⁻¹) p • X p v) = y := fun v hWitness y => by
    rw [hL v hWitness.1, vecMul_vecMul, nonsing_inv_mul _ hWitness.2.1.isUnit, vecMul_one]
  have hinj : ∀ v ∈ W, Function.Injective (fderiv ℂ x v) := fun v hWitness =>
    (LinearMap.injective_iff_surjective (f := (fderiv ℂ x v).toLinearMap)).2 fun y => ⟨_, hsur v hWitness y⟩
  have hDetNeZero : ∀ v ∈ W, (N v).det ≠ 0 := fun v hWitness => by
    simp only [N, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hWitness.2.2 (isUnit_det_J (Fin g) ℂ).ne_zero) hWitness.2.2
  obtain ⟨-, hFirstAux, hSecondAux, hiv, -⟩ := n0 _ _ W x
  let 𝓐 : Subalgebra ℂ (Point3 g → ℂ) :=
    { carrier := {φ | AnalyticOnNhd ℂ φ W ∧ isAlgebraicOver W x φ}
      mul_mem' := fun h h' => ⟨h.1.mul h'.1, (hSecondAux _ _ h.2 h'.2).2⟩
      add_mem' := fun h h' => ⟨h.1.add h'.1, (hSecondAux _ _ h.2 h'.2).1⟩
      algebraMap_mem' := fun c => ⟨analyticOnNhd_const, by
        show isAlgebraicOver W x fun _ => c
        simpa using hFirstAux (MvPolynomial.C c)⟩ }
  have hA : ∀ {n : Type} {F : Point3 g → Matrix n n ℂ}, EntrywiseMem 𝓜 F →
      (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, F (act5 γ v) = F v) → EntrywiseMem 𝓐 F := fun h h' i j =>
    ⟨(hM.hAnalytic2 _ (h i j)).mono fun _ hWitness => hWitness.1,
      (hM.alg _ (h i j) fun γ hγ v hWitness => by simp only [h' γ hγ v hWitness]).mono fun _ hWitness => hWitness.1⟩
  have hI : ∀ φ ∈ 𝓐, (∀ v ∈ W, φ v ≠ 0) → (fun v => (φ v)⁻¹) ∈ 𝓐 := fun φ h h0 =>
    ⟨fun v hWitness => (h.1 v hWitness).inv (h0 v hWitness), hiv φ h.2 h0⟩
  have hAFirst := hA hFieldXi fun γ hγ v hWitness => (hinv γ hγ v hWitness).1
  have hASecond := hA hN fun γ hγ v hWitness => (hinv γ hγ v hWitness).2.1
  have hB : ∀ k, EntrywiseMem 𝓐 fun v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v) := fun k i j => by
    simp only [Matrix.sum_apply]
    exact finset_sum_mem _ fun p => ((hASecond.inv2 (hI _ hASecond.det hDetNeZero)).mul
      (hA (hY p) fun γ hγ v hWitness => (hinv γ hγ v hWitness).2.2 p)).smul
        (hAFirst.inv2 (hI _ hAFirst.det fun v hWitness => hWitness.2.1) k p) i j
  refine ⟨⟨G, 1, f, W, fun k v => ∑ p, (Ξ v)⁻¹ k p • ((N v)⁻¹ * Y p v), han, fun γ hγ v hWitness => ?_, hF.flag, hWOpen,
    ⟨hv1, fun h0 => ?_, hF.det⟩, fun _ hWitness => hWitness.1, hinj, analyticOnNhd_const,
    fun v hWitness => ⟨one_ne_zero, hWitness.2.2⟩, fun k i j => (hB k i j).1, fun v hWitness w => ?_,
    fun j => (hM.exists_poly_eval_ne_zero j).mono fun _ hWitness => hWitness.1, fun k i j => (hB k i j).2⟩, rfl, rfl, rfl⟩
  · obtain ⟨ε, hε, hl⟩ := hF.stab γ hγ
    exact ⟨ε, fun h => by simp [h] at hε, hl v hWitness⟩
  · obtain ⟨t, ht, h1⟩ := exists_vecMul_eq_zero_iff.2 h0
    rw [← hL v1 hv1, ← map_zero (fderiv ℂ x v1)] at h1
    exact ht (funext (Fintype.linearIndependent_iff.1 hF.ind t (hch h1)))
  · simp only [Pi.one_apply, inv_one, one_smul]
    have h1 : G v * ((N v)⁻¹ * ((G v)ᵀ * Matrix.J (Fin g) ℂ)) = 1 :=
      mul_eq_one_comm.1 (by rw [Matrix.mul_assoc]; exact nonsing_inv_mul _ (hDetNeZero v hWitness).isUnit)
    have h2 : ∀ p, G v * ((N v)⁻¹ * Y p v) = hNoPrimeFactor ℂ G v (X p v) := fun p => by
      simp only [Y]
      rw [← Matrix.mul_assoc (N v)⁻¹, ← Matrix.mul_assoc (G v), h1, Matrix.one_mul]
    conv_lhs => rw [← hinj v hWitness (hsur v hWitness (fderiv ℂ x v w)), matrixDeriv_sum_smul]
    simp only [Finset.mul_sum, Finset.smul_sum, Matrix.mul_smul, h2, smul_smul, ← hx v hWitness.1]
    rw [Finset.sum_comm]
    simp only [vecMul, dotProduct, Finset.sum_smul]

end Siegel2.AnalyticUniformization
