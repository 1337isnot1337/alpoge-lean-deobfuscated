/- Reading edition
Proves antisymmetry and casting of the Heisenberg form, vanishing of functionals on base
changed submodules, and Cauchy–Riemann lemmas, combining them to prove the Heisenberg
vanishing statement.
-/

import Mathlib
import P.MixedShimura.M.MonodromyInvariantPairingsAndRationalSpans
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
variable {G g r : ℕ}

def pairingBilin (R : Type) [Field R] : IsPowerProductForm g r R →ₗ[R] IsPowerProductForm g r R →ₗ[R] ReducedFourVertexData r R := LinearMap.mk₂ R scaledBoxBudget
  (fun a b c => by simp only [scaledBoxBudget, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [scaledBoxBudget, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [scaledBoxBudget, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [scaledBoxBudget, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem pairing_eq_bilin {R : Type} [Field R] (x y : IsPowerProductForm g r R) : scaledBoxBudget x y = pairingBilin R x y := rfl
theorem heisenbergForm_antisymm {R : Type} [Field R] (x y : IsPowerProductForm g r R) : scaledBoxBudget x y = -scaledBoxBudget y x := (neg_sub _ _).symm
theorem pairing_invariant {R : Type} [Field R] (γ : SubFamily g) (x y : IsPowerProductForm g r R) : scaledBoxBudget (repMatrix R γ * x) (repMatrix R γ * y) = scaledBoxBudget x y := by
  unfold scaledBoxBudget
  conv_rhs => rw [← symplectic_transpose_mul_J_mul R γ]
  simp only [transpose_mul, Matrix.mul_assoc]
theorem realMatrix_heisenbergForm (x y : IsPowerProductForm g r ℚ) : realMatrix (scaledBoxBudget x y) = scaledBoxBudget (realMatrix x) (realMatrix y) := by
  have hIndexJ : (Matrix.J (Fin g) ℚ).map (Rat.castHom ℝ) = Matrix.J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have h : ∀ x y : IsPowerProductForm g r ℚ, realMatrix (xᵀ * Matrix.J (Fin g) ℚ * y) = (realMatrix x)ᵀ * Matrix.J (Fin g) ℝ * realMatrix y := fun x y => by
    rw [← hIndexJ]
    exact (Matrix.map_mul (f := Rat.castHom ℝ)).trans (congrArg (· * realMatrix y) (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [scaledBoxBudget, real_matrix_sub, h, h, scaledBoxBudget]
def ratToRealLinear2 (m n : Type) : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ where
  toFun := realMatrix
  map_add' := real_matrix_add
  map_smul' := fun c x => by rw [cast_smul4, Rat.cast_smul_eq_qsmul]; rfl

section
variable {Γ : Type} [Group Γ] {π : Γ →* SubFamily g}
theorem mem_coordinateAlgebra (π : Γ →* SubFamily g) (ν : MatrixFamily g ℚ →ₗ[ℚ] ℚ) : (fun γ => ν (repMatrix ℚ (π γ))) ∈ coordinateAlgebra π := by
  have h : (fun γ => ν (repMatrix ℚ (π γ))) = ∑ i, ∑ j, ν (single i j 1) • fun γ => ((π γ).1 i j : ℚ) := by
    funext γ
    rw [matrix_eq_sum_single (repMatrix ℚ (π γ))]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    rfl
  rw [h]
  exact sum_mem fun i _ => sum_mem fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self ((i, j) : hNLeMul3 g × hNLeMul3 g))) _

theorem functional_vanishes_on_baseChange {b : Γ → IsPowerProductForm g r ℚ} {B : Submodule ℚ (IsPowerProductForm g r ℚ)} (hd : IsCocycleDetecting π b B) (θ : IsPowerProductForm g r ℝ →ₗ[ℝ] ℝ)
    (θ' : MatrixFamily g ℝ →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ γ, θ (realMatrix (b γ)) = c - θ' (repMatrix ℝ (π γ))) : ∀ x ∈ baseChangeSubmodule ℝ B, θ x = 0 :=
  map_mem_of_span ⊥ θ fun x hx => (Module.forall_dual_apply_eq_zero_iff ℚ (θ (realMatrix x))).1 fun l => by
    refine hd (l ∘ₗ θ.restrictScalars ℚ ∘ₗ ratToRealLinear2 _ _) ?_ x hx
    convert (coordinateAlgebra π).sub_mem ((coordinateAlgebra π).algebraMap_mem (l c)) (mem_coordinateAlgebra π (l ∘ₗ θ'.restrictScalars ℚ ∘ₗ ratToRealLinear2 _ _)) using 1
    funext γ
    have : realMatrix (repMatrix ℚ (π γ)) = repMatrix ℝ (π γ) := by
      ext i j
      simp [realMatrix, repMatrix]
    show l (θ (realMatrix (b γ))) = l c - l (θ' (realMatrix _))
    rw [h, map_sub, this]

theorem baseChange_stable {B : Submodule ℚ (IsPowerProductForm g r ℚ)} (h : Stab π B) (γ : Γ) : ∀ x ∈ baseChangeSubmodule ℝ B, repMatrix ℝ (π γ) * x ∈ baseChangeSubmodule ℝ B :=
  map_mem_of_span _ (mulLeftLinearMap _ ℝ (repMatrix ℝ (π γ))) fun x hx => by
    have := real_matrix_mem_rational_span (h γ x hx)
    rwa [real_matrix_cast_mul] at this
end

theorem laplacian_zero_of_conjugate (u1 : hNeg) {a b : ℂ → ℝ} {u : ℂ} (hb : AnalyticAt ℝ b u)
    (h : ∀ᶠ z in 𝓝 u, ∀ w, fderiv ℝ b z (I * w) = fderiv ℝ a z w) : laplacian2 a u = 0 := by
  have h1 : ∀ w, (fun z => fderiv ℝ a z w) =ᶠ[𝓝 u] fun z => fderiv ℝ b z (I * w) := fun w =>
    h.mono fun z hz => (hz w).symm
  rw [laplacian2, (h1 1).fderiv_eq, (h1 I).fderiv_eq]
  exact congrFun (congrFun (mixed_second_deriv_cancel u1 (f := fun z => of fun _ _ : Unit => b z) fun _ _ _ hx => hx ▸ hb) ()) ()

theorem differentiableAt_complex_of_cauchyRiemann {a b : ℂ → ℝ} {u : ℂ} (ha : DifferentiableAt ℝ a u) (hb : DifferentiableAt ℝ b u)
    (h : ∀ w, fderiv ℝ b u (I * w) = fderiv ℝ a u w) : DifferentiableAt ℂ (fun z => (a z : ℂ) + b z * I) u := by
  have h1 := (ofRealCLM.hasFDerivAt.comp u ha.hasFDerivAt).add
    ((ofRealCLM.hasFDerivAt.comp u hb.hasFDerivAt).mul_const I)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  have h2 := h 1
  have h3 := h I
  rw [I_mul_I, map_neg] at h3
  rw [mul_one] at h2
  rw [show fderiv ℝ (fun z => (a z : ℂ) + b z * I) u = _ from h1.fderiv]
  apply Complex.ext <;> simp [h2, ← h3]

theorem heisenberg_vanishing_proof : HeisenbergVanishingFromInputs := by
  intro u1 hFirstCond _ _ hLift analytic_curve_aux hDist hConnFamily norm_le_of_int_poly_annihilator G g r d e _ _ h S Γ hc hconn X B y W l χ hl hχ
  obtain ⟨p0, hp0⟩ := hconn.nonempty
  obtain ⟨witness, a1, a2⟩ := v_s_analytic_on X
  have hFamilyFst := (hConnFamily G d e h S Γ hc hconn g X.toPeriodicAnalyticData).1
  have hb := fun γ => real_matrix_mem_rational_span (W.mem γ)
  have hby : ∀ γ x, scaledBoxBudget (repMatrix ℝ (X.π γ) * x) y = scaledBoxBudget x y := fun γ x => by
    conv_lhs => rw [← W.inv γ, pairing_invariant]
  have hinv : ∀ γ, ∀ x ∈ baseChangeSubmodule ℝ B, χ (repMatrix ℝ (X.π γ) * x) = χ x := fun γ x hx => by
    refine sub_eq_zero.1 (functional_vanishes_on_baseChange W.subfamily_of_twisted_relation (χ ∘ₗ mulLeftLinearMap _ ℝ (repMatrix ℝ (X.π γ)) - χ) 0 0 (fun δ => ?_) x hx)
    have h1 := hχ (γ * δ)
    have h2 := hχ γ
    have h3 := hχ δ
    have h4 := hl _ (hb γ) _ (baseChange_stable W.diagonal_equalizer_stable γ _ (hb δ))
    have h5 := hby γ (realMatrix (X.b δ))
    rw [X.spliceComm.entriesBounded_mul, X.spliceComm.computable_nat_mul] at h1
    simp only [real_matrix_add, cast_smul4, realMatrix_heisenbergForm, real_matrix_cast_mul] at h1
    simp only [pairing_eq_bilin] at h1 h2 h3 h4 h5
    simp only [map_add, map_smul, LinearMap.add_apply, h4, h5, smul_zero] at h1 h2 h3
    show χ (repMatrix ℝ (X.π γ) * realMatrix (X.b δ)) - χ (realMatrix (X.b δ)) = 0 - 0
    linarith
  let lv : IsPowerProductForm g r ℝ →ₗ[ℝ] ℝ := (2 : ℝ)⁻¹ • l ∘ₗ (pairingBilin ℝ).flip y
  have hlv : ∀ x, lv x = 2⁻¹ * l (scaledBoxBudget x y) := fun _ => rfl
  have hLConst : ∀ z ∈ baseChangeSubmodule ℝ B, ∀ v, v - y ∈ baseChangeSubmodule ℝ B → l (scaledBoxBudget z v) = l (scaledBoxBudget z y) := fun z hz v hv => by
    have := hl z hz _ hv
    rwa [pairing_eq_bilin, map_sub, map_sub, sub_eq_zero] at this
  let F : (ParameterFiberPair G d e → ReducedFourVertexData r ℝ) → (IsPowerProductForm g r ℝ →ₗ[ℝ] ℝ) → ParameterFiberPair G d e → ℝ := fun s θ p => l (s p) + θ (X.v p.2.1)
  have hAnalyticF : ∀ s θ, matrixAnalyticOn ℝ s S → ∀ p ∈ S, AnalyticAt ℝ (F s θ) p := fun s θ hs p hp =>
    (analyticAt_linearFunctional_comp l fun i j => hs i j p hp).fun_add (analyticAt_linearFunctional_comp θ fun i j => witness i j p hp)
  have hAnalyticCurve : ∀ s θ, matrixAnalyticOn ℝ s S → ∀ {β : ℂ → ParameterFiberPair G d e} {u}, AnalyticAt ℂ β u → β u ∈ S →
      AnalyticAt ℝ (fun t => F s θ (β t)) u := fun s θ hs β u hβ hu =>
    AnalyticAt.comp (f := β) (hAnalyticF s θ hs _ hu) hβ.restrictScalars
  have hAnalyticComp : ∀ s θ, matrixAnalyticOn ℝ s S → ∀ {β : ℂ → ParameterFiberPair G d e} {u}, AnalyticAt ℂ β u → β u ∈ S → ∀ w,
      fderiv ℝ (fun t => F s θ (β t)) u w = l (hNoPrimeFactor ℝ (fun t => s (β t)) u w) + θ (hNoPrimeFactor ℝ (fun t => X.v (β t).2.1) u w) :=
    fun s θ hs β u hβ hu w => by
    have h1 := fun i j => analytic_comp_holomorphic hs hβ hu i j u rfl
    have h2 := fun i j => analytic_comp_holomorphic witness hβ hu i j u rfl
    rw [← fderiv_linearFunctional_comp l fun i j => (h1 i j).differentiableAt, ← fderiv_linearFunctional_comp θ fun i j => (h2 i j).differentiableAt]
    exact congrArg (fun L => L w) (fderiv_fun_add (analyticAt_linearFunctional_comp l h1).differentiableAt (analyticAt_linearFunctional_comp θ h2).differentiableAt)
  have cr : ∀ θ θ' : IsPowerProductForm g r ℝ →ₗ[ℝ] ℝ, (∀ p ∈ S, ∀ z ∈ baseChangeSubmodule ℝ B, lv z - θ' (imagPartMatrix (X.pr p.2.1) * z) = θ z) →
      ∀ {β : ℂ → ParameterFiberPair G d e} {u}, AnalyticAt ℂ β u → (∀ᶠ t in 𝓝 u, β t ∈ S) → ∀ w,
        fderiv ℝ (fun t => F (fun p => X.s₂ p.2.1) θ' (β t)) u (I * w) =
          fderiv ℝ (fun t => F (fun p => X.s₁ p.2.1) θ (β t)) u w := fun θ θ' hθ β u hβ hS w => by
    have hu := hS.self_of_nhds
    have hz := matrixDeriv_mem_of_eventually_sub_mem _ (fun i j => (analytic_comp_holomorphic witness hβ hu i j u rfl).differentiableAt) y
      (hS.mono fun t ht => (W.pt _ ht).1) w
    rw [hAnalyticComp _ _ a1 hβ hu, hAnalyticComp _ _ a2 hβ hu, (deriv_I_direction_relations X hβ hu w).1, (deriv_I_direction_relations X hβ hu w).2, ← hθ _ hu _ hz, hlv,
      map_neg, map_sub, map_smul, heisenbergForm_antisymm (X.v _), map_neg, hLConst _ hz _ (W.pt _ hu).1, smul_eq_mul]
    ring
  have hIndexJ : ∀ p ∈ S, imagPartMatrix (X.pr p.2.1) * imagPartMatrix (X.pr p.2.1) = -1 := fun p hp => (hFirstCond g _ (X.hAnalytic2 p hp).2).2.1.1
  have hpos : ∀ p ∈ S, (hodgeMatrix (X.pr p.2.1)).PosDef := fun p hp => (hFirstCond g _ (X.hAnalytic2 p hp).2).2.1.2.2
  let chiMul : IsPowerProductForm g r ℝ →ₗ[ℝ] ℝ := χ ∘ₗ mulLeftLinearMap _ ℝ (imagPartMatrix (X.pr p0.2.1))
  have hChiMul : ∀ p ∈ S, ∀ z ∈ baseChangeSubmodule ℝ B, chiMul (imagPartMatrix (X.pr p.2.1) * z) = -χ z := fun p hp z hz => by
    have := monodromy_span_kills_invariant (hFamilyFst p0 hp0 p hp) χ fun γ => hinv γ _ ((W.pt p hp).2 z hz)
    rw [Matrix.sub_mul, map_sub, sub_eq_zero, ← Matrix.mul_assoc (imagPartMatrix (X.pr p.2.1)), hIndexJ p hp, Matrix.neg_mul,
      Matrix.one_mul, map_neg] at this
    exact this
  have hCr := @cr (lv - χ) (-chiMul) fun p hp z hz => by
    rw [LinearMap.neg_apply, hChiMul p hp z hz, neg_neg, LinearMap.sub_apply]
  have hφ := hLift G d e h S Γ hc hconn.isPreconnected _ (hAnalyticF _ (lv - χ) a1) (fun γ hγ p hp => by
      obtain ⟨h1, -, h2⟩ := X.law ⟨γ, hγ⟩ p hp
      have h3 := hχ ⟨γ, hγ⟩
      have h4 := hinv ⟨γ, hγ⟩ _ (W.pt p hp).1
      have h5 := baseChange_stable W.diagonal_equalizer_stable ⟨γ, hγ⟩ _ (W.pt p hp).1
      rw [Matrix.mul_sub, W.inv] at h4 h5
      show l (X.s₁ (act5 γ p.2.1)) + (lv - χ) (X.v (act5 γ p.2.1)) = l _ + _
      rw [h1, h2]
      simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, hlv, hby, hLConst _ (hb _) _ h5, smul_eq_mul] at h3 h4 ⊢
      linarith)
    (fun β u hβ hS => (laplacian_zero_of_conjugate u1 (hAnalyticCurve _ _ a2 hβ hS.self_of_nhds)
      ((hβ.eventually_analyticAt.and hS.eventually_nhds).mono fun z hz => hCr hz.1 hz.2)).ge) fun β hβ => by
      obtain ⟨C, hC⟩ := X.tagCoordMap β hβ
      obtain ⟨C', hC'⟩ := norm_le_of_int_poly_annihilator G g r d e h S Γ hc hconn X B W.diagonal_equalizer_stable χ hinv
      have o : IsOpen upperHalf := isOpen_lt continuous_const continuous_im
      have l1 := analytic_curve_aux (fun u => (F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I)
        (fun u hu => (differentiableAt_complex_of_cauchyRiemann (hAnalyticCurve _ _ a1 (hβ.hAnalytic2 u hu) (hβ.mem u hu)).differentiableAt
          (hAnalyticCurve _ _ a2 (hβ.hAnalytic2 u hu) (hβ.mem u hu)).differentiableAt (cr lv 0 (fun _ _ _ _ => sub_zero _) (hβ.hAnalytic2 u hu)
            (Filter.mem_of_superset (o.mem_nhds hu) hβ.mem))).differentiableWithinAt)
        ⟨C * ∑ i, ∑ j, |l (single i j 1)|, fun u hu => by
          have : ((F (fun p => X.s₁ p.2.1) lv (β u) : ℂ) + F (fun p => X.s₂ p.2.1) 0 (β u) * I).im =
              l (X.s₂ (β u).2.1) := by simp [F]
          rw [this, linearFunctional_eq_sum_entries l, mul_right_comm, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hC u hu).2 i j) (abs_nonneg _)⟩
      have hNegChi : IsSublinearGrowth fun u => -χ (X.v (β u).2.1) := sublinear_of_sq_le_mul
        (C := 2 * χ y ^ 2 + 2 * (|C'| * (2 * C + 2 * hodgeTracePairing (hodgeMatrix (X.pr p0.2.1)) y y))) fun u hu => by
          have hm := hβ.mem u hu
          have h1 := hC' _ hm _ (W.pt _ hm).1
          have h2 := (trace_form_nonneg_definite (hpos _ hm) (X.v (β u).2.1 + y)).1
          have h3 := (trace_form_nonneg_definite (hpos _ hm) (X.v (β u).2.1 - y)).1
          have h4 := (trace_form_nonneg_definite (hpos _ hm) y).1
          have h5 := (hC u hu).1
          have hk := one_le_half_plane_factor hu
          rw [pairing_eq_of_monodromy_span (hFamilyFst p0 hp0 _ hm) W.inv]
          rw [← hodge_trace_pairing_eq_trace] at h3 h4
          have hQuadLe : hodgeTracePairing (hodgeMatrix (X.pr (β u).2.1)) (X.v (β u).2.1 - y) (X.v (β u).2.1 - y) ≤
              (2 * C + 2 * hodgeTracePairing (hodgeMatrix (X.pr (β u).2.1)) y y) * ackermannBound2 u := by
            have := le_mul_of_one_le_right h4 hk
            simp only [hodge_trace_pairing_eq_trace, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
              Matrix.mul_sub, trace_add, trace_sub] at h2 h5 this ⊢
            linarith
          have h7 := h1.trans (mul_le_mul (le_abs_self C') hQuadLe h3 (abs_nonneg _))
          rw [map_sub] at h7
          nlinarith [sq_nonneg (χ (X.v (β u).2.1) - 2 * χ y), le_mul_of_one_le_right (sq_nonneg (χ y)) hk]
      intro ε hε
      obtain ⟨firstThreshold, h1⟩ := l1 (ε / 2) (half_pos hε)
      obtain ⟨secondThreshold, h2⟩ := hNegChi (ε / 2) (half_pos hε)
      refine ⟨max firstThreshold secondThreshold, fun u hx hy => ?_⟩
      have h3 := (le_abs_self _).trans (h1 u hx ((le_max_left _ _).trans hy))
      have h4 := h2 u hx ((le_max_right _ _).trans hy)
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im] at h3
      simp only [F, LinearMap.sub_apply] at h3 ⊢
      linarith
  have hψ := hDist G d e h S Γ hc hconn.isPreconnected _ (hAnalyticF _ (-chiMul) a2) fun β hβ hS => by
    have h1 := hCr hβ hS (-I)
    rw [mul_neg, I_mul_I, neg_neg, Filter.EventuallyEq.fderiv_eq (f := fun _ => _)
      (hS.mono fun t ht => hφ _ ht p0 hp0)] at h1
    simpa using h1
  have hz := functional_vanishes_on_baseChange W.subfamily_of_twisted_relation chiMul (chiMul ∘ₗ mulRightLinearMap _ ℝ (X.v p0.2.1)) (chiMul (X.v p0.2.1)) fun γ => by
    obtain ⟨h1, h2, -⟩ := X.law γ p0 hp0
    have h3 : l (X.s₂ (act5 γ.1 p0.2.1)) + -chiMul (X.v (act5 γ.1 p0.2.1)) = l _ + -chiMul _ :=
      hψ _ (hc.exists_stabilize_of_monotone γ.1 γ.2 p0 hp0) p0 hp0
    rw [h1, h2, map_add] at h3
    show _ = _ - chiMul (repMatrix ℝ (X.π γ) * X.v p0.2.1)
    linarith
  have hz' : ∀ x ∈ baseChangeSubmodule ℝ B, χ x = 0 := fun x hx =>
    neg_eq_zero.1 ((hChiMul p0 hp0 x hx).symm.trans (hz _ ((W.pt p0 hp0).2 x hx)))
  refine ⟨hz', fun p hp q hq => ?_⟩
  have h1 := (baseChangeSubmodule ℝ B).sub_mem (W.pt p hp).1 (W.pt q hq).1
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := hz _ h1
  have h3 := hz' _ h1
  have h4 := hφ p hp q hq
  have h5 := hψ p hp q hq
  rw [map_add, map_smul, smul_eq_mul, ← hlv]
  simp only [F, LinearMap.sub_apply, LinearMap.neg_apply, map_sub] at h2 h3 h4 h5 ⊢
  constructor <;> linarith

end MixedShimura2.AnalyticUniformization
