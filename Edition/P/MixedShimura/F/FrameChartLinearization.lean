/- Reading edition
Studies blocks of an inverted frame applied to stacked matrices, proves linearity and
continuity, builds polynomial charts by adjugates, and produces polynomial equations whose
tangent conditions cut out an analytic family.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Set

namespace MixedShimura2.FrameChartLinearization

local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

variable {G : ℕ}

def inverseFrameLowerVariation (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (Frame2⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₂

theorem eq_zero_of_shiftOverlap_eq_zero (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (hDetNe32 : Frame2.det ≠ 0) (T₀ : Matrix (Fin G) (Fin G) ℂ)
    (hcol : ∀ a j, Frame2 a (Sum.inl j) = Matrix.fromRows T₀ 1 a j) (Δ : Matrix (Fin G) (Fin G) ℂ)
    (h : inverseFrameLowerVariation Frame2 Δ = 0) : Δ = 0 := by
  have hApplied4 : IsUnit Frame2.det := isUnit_iff_ne_zero.2 hDetNe32
  set Y := Frame2⁻¹ ⬝ₘ Matrix.fromRows Δ 0 with hY
  have hYFromRows : Y = Matrix.fromRows Y.toRows₁ 0 := by
    rw [← h, inverseFrameLowerVariation, ← hY, Matrix.fromRows_toRows]
  have e : Matrix.fromRows Δ 0 = Frame2 ⬝ₘ Y := by
    rw [hY, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hApplied4, Matrix.one_mul]
  rw [hYFromRows] at e
  have e2 : Frame2 ⬝ₘ Matrix.fromRows Y.toRows₁ (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows T₀ 1 ⬝ₘ Y.toRows₁ := by
    ext a j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hcol]
  rw [e2] at e
  have hRows2 := congrArg Matrix.toRows₂ e
  simp only [Matrix.toRows₂_fromRows, Matrix.fromRows_mul, Matrix.one_mul] at hRows2
  have hRows1 := congrArg Matrix.toRows₁ e
  simp only [Matrix.toRows₁_fromRows, Matrix.fromRows_mul] at hRows1
  rw [← hRows2, Matrix.mul_zero] at hRows1
  exact hRows1

def Ab (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (Frame2⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₁
def wittMat (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (Frame2⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₂

theorem change_support_weight_bound (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (hDetNe32 : Frame2.det ≠ 0) (A k M : Matrix (Fin G) (Fin G) ℂ)
    (e : Matrix.fromRows A 1 ⬝ₘ k = Frame2 ⬝ₘ Matrix.fromRows 1 M) : Ab Frame2 A * k = 1 ∧ wittMat Frame2 A * k = M := by
  have hApplied4 : IsUnit Frame2.det := isUnit_iff_ne_zero.2 hDetNe32
  have e2 : (Frame2⁻¹ ⬝ₘ Matrix.fromRows A 1) ⬝ₘ k = Matrix.fromRows 1 M := by
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hApplied4, Matrix.one_mul]
  rw [← Matrix.fromRows_toRows (Frame2⁻¹ ⬝ₘ Matrix.fromRows A 1), Matrix.fromRows_mul] at e2
  exact ⟨by simpa [Ab] using congrArg Matrix.toRows₁ e2, by simpa [wittMat] using congrArg Matrix.toRows₂ e2⟩

theorem lowerBlock_add_smul (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    wittMat Frame2 (T + t • Δ) = wittMat Frame2 T + t • inverseFrameLowerVariation Frame2 Δ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [wittMat, inverseFrameLowerVariation, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem upperBlock_add_smul (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    Ab Frame2 (T + t • Δ) = Ab Frame2 T + t • (Frame2⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₁ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [Ab, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem hasDerivAt_mul_self_zero {h : ℂ → ℂ} (hc : ContinuousAt h 0) : HasDerivAt (fun t => t * h t) (h 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have e : ∀ t ∈ ({0}ᶜ : Set ℂ), slope (fun t => t * h t) 0 t = h t := by
    intro t ht
    rw [slope_def_field]
    simp only [zero_mul, sub_zero]
    field_simp [show t ≠ 0 from ht]
  exact (tendsto_nhdsWithin_of_tendsto_nhds hc).congr' (eventually_nhdsWithin_of_forall fun t ht => (e t ht).symm)

open MvPolynomial in
def inverseFramePolynomialGraph (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) :
    Matrix (Fin G ⊕ Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (Frame2⁻¹.map C) ⬝ₘ Matrix.fromRows (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin G × Fin G) ℂ)) 1

def rationalChartPoly (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Matrix (Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (inverseFramePolynomialGraph Frame2).toRows₂ * ((inverseFramePolynomialGraph Frame2).toRows₁).adjugate

def matrixEval (T : Matrix (Fin G) (Fin G) ℂ) : MvPolynomial (Fin G × Fin G) ℂ →+* ℂ := MvPolynomial.eval fun p => T p.1 p.2

theorem liftPair_eval (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (inverseFramePolynomialGraph Frame2).map (matrixEval T) = Frame2⁻¹ ⬝ₘ Matrix.fromRows T 1 := by
  ext a j
  simp only [inverseFramePolynomialGraph, Matrix.map_apply, Matrix.mul_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  rcases k with k | k <;> simp [matrixEval, Matrix.one_apply, apply_ite]
  all_goals (split_ifs <;> simp_all)

theorem rationalChartPoly_eval (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (rationalChartPoly Frame2).map (matrixEval T) = wittMat Frame2 T * (Ab Frame2 T).adjugate := by
  have h1 : ((inverseFramePolynomialGraph Frame2).toRows₁).map (matrixEval T) = Ab Frame2 T := by
    rw [Ab, ← liftPair_eval]; rfl
  have h2 : ((inverseFramePolynomialGraph Frame2).toRows₂).map (matrixEval T) = wittMat Frame2 T := by
    rw [wittMat, ← liftPair_eval]; rfl
  rw [rationalChartPoly, Matrix.map_mul, ← h1, ← h2]
  congr 1
  exact (RingHom.map_adjugate (matrixEval T) _)

theorem linear_eq_sum_single (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) (M : Matrix (Fin G) (Fin G) ℂ) :
    φ M = ∑ i, ∑ j, M i j * φ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

def Place2 (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin G × Fin G) ℂ :=
  ∑ i, ∑ j, rationalChartPoly Frame2 i j * MvPolynomial.C (φ (Matrix.single i j 1))

theorem rankDistance_eval (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ)
    (T : Matrix (Fin G) (Fin G) ℂ) : matrixEval T (Place2 Frame2 φ) = φ (wittMat Frame2 T * (Ab Frame2 T).adjugate) := by
  rw [linear_eq_sum_single φ, ← rationalChartPoly_eval]
  simp only [Place2, map_sum, map_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [matrixEval]

theorem inverse_frame_lower_variation_sub (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ Δ' : Matrix (Fin G) (Fin G) ℂ) :
    inverseFrameLowerVariation Frame2 (Δ - Δ') = inverseFrameLowerVariation Frame2 Δ - inverseFrameLowerVariation Frame2 Δ' := by
  have e : Matrix.fromRows (Δ - Δ') (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows Δ 0 - Matrix.fromRows Δ' 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [inverseFrameLowerVariation, e, Matrix.mul_sub]
  ext i j
  simp

theorem shiftOverlap_apply (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (X : Matrix (Fin G) (Fin G) ℂ) (i j : Fin G) :
    inverseFrameLowerVariation Frame2 X i j = ∑ k, Frame2⁻¹ (Sum.inr i) (Sum.inl k) * X k j := by
  simp [inverseFrameLowerVariation, Matrix.mul_apply, Fintype.sum_sum_type]

theorem mul_eq_one_comm2 {A k : Matrix (Fin G) (Fin G) ℂ} (h : A * k = 1) : k * A = 1 := by
  have hu : IsUnit A.det := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one this)
  rw [← Matrix.inv_eq_right_inv h]
  exact Matrix.nonsing_inv_mul _ hu

theorem continuous_upperBlock (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Continuous fun X : Matrix (Fin G) (Fin G) ℂ => Ab Frame2 X := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Ab, Matrix.toRows₁, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr]
  fun_prop

theorem exists_polynomial_tangent_cut {m : ℕ} (Frame2 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (hDetNe32 : Frame2.det ≠ 0)
    (T₀ : Matrix (Fin G) (Fin G) ℂ) (hcol : ∀ a j, Frame2 a (Sum.inl j) = Matrix.fromRows T₀ 1 a j)
    {D' : Set (Fin m → ℂ)} (hD' : IsOpen D') (h0 : (0 : Fin m → ℂ) ∈ D')
    (Φ : (Fin m → ℂ) → Matrix (Fin G) (Fin G) ℂ) (Ξ : Fin m → Matrix (Fin G) (Fin G) ℂ)
    (hLinIndep14 : LinearIndependent ℂ Ξ) (han : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D') (hPhiZero9 : Φ 0 = T₀)
    (hExistsFactor : ∀ c ∈ D', ∃ k : Matrix (Fin G) (Fin G) ℂ, k.det ≠ 0 ∧
      Matrix.fromRows (Φ c) 1 ⬝ₘ k = Frame2 ⬝ₘ Matrix.fromRows 1 (∑ i, c i • Ξ i))
    (V : Set (Matrix (Fin G) (Fin G) ℂ))
    (hV : ∀ Δ, Δ ∈ V ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) :
    ∃ 𝒬 : Set (MvPolynomial (Fin G × Fin G) ℂ),
      (∀ P ∈ 𝒬, ∀ T ∈ Φ '' D', MvPolynomial.eval (fun p => T p.1 p.2) P = 0) ∧
      ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => MvPolynomial.eval (fun p => (T₀ + t • Δ) p.1 p.2) P) 0 = 0) → Δ ∈ V := by
  classical
  refine ⟨{P | ∃ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ, (∀ i, φ (Ξ i) = 0) ∧ P = Place2 Frame2 φ}, ?_, ?_⟩
  · rintro P ⟨φ, hφ, rfl⟩ T ⟨c, hc, rfl⟩
    change matrixEval (Φ c) (Place2 Frame2 φ) = 0
    rw [rankDistance_eval]
    obtain ⟨k, -, hk⟩ := hExistsFactor c hc
    obtain ⟨h1, h2⟩ := change_support_weight_bound Frame2 hDetNe32 (Φ c) k _ hk
    have h3 : k * Ab Frame2 (Φ c) = 1 := mul_eq_one_comm2 h1
    have e : wittMat Frame2 (Φ c) * (Ab Frame2 (Φ c)).adjugate = (Ab Frame2 (Φ c)).det • ∑ i, c i • Ξ i := by
      calc wittMat Frame2 (Φ c) * (Ab Frame2 (Φ c)).adjugate
          = wittMat Frame2 (Φ c) * (k * Ab Frame2 (Φ c)) * (Ab Frame2 (Φ c)).adjugate := by rw [h3, Matrix.mul_one]
        _ = (wittMat Frame2 (Φ c) * k) * (Ab Frame2 (Φ c) * (Ab Frame2 (Φ c)).adjugate) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [e, map_smul, map_sum]
    simp [hφ]
  · intro Δ hΔ
    obtain ⟨leftInv, -, hInvEq⟩ := hExistsFactor 0 h0
    rw [hPhiZero9] at hInvEq
    obtain ⟨rightInv, hB0⟩ := change_support_weight_bound Frame2 hDetNe32 T₀ leftInv _ hInvEq
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hB0
    have hMulAb : leftInv * Ab Frame2 T₀ = 1 := mul_eq_one_comm2 rightInv
    have hWittZero : wittMat Frame2 T₀ = 0 := by
      calc wittMat Frame2 T₀ = wittMat Frame2 T₀ * (leftInv * Ab Frame2 T₀) := by rw [hMulAb, Matrix.mul_one]
        _ = (wittMat Frame2 T₀ * leftInv) * Ab Frame2 T₀ := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hB0, Matrix.zero_mul]
    have hDetNe : (Ab Frame2 T₀).det ≠ 0 := by
      have := congrArg Matrix.det rightInv
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact left_ne_zero_of_mul_eq_one this
    have hAbContinuous : ∀ X : Matrix (Fin G) (Fin G) ℂ, Continuous fun t : ℂ => Ab Frame2 (T₀ + t • X) := by
      intro X
      simp only [upperBlock_add_smul]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hLinFunc : ∀ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ,
        deriv (fun t : ℂ => matrixEval (T₀ + t • Δ) (Place2 Frame2 φ)) 0 = φ (inverseFrameLowerVariation Frame2 Δ * (Ab Frame2 T₀).adjugate) := by
      intro φ
      have e : ∀ t : ℂ, matrixEval (T₀ + t • Δ) (Place2 Frame2 φ) = t * φ (inverseFrameLowerVariation Frame2 Δ * (Ab Frame2 (T₀ + t • Δ)).adjugate) := by
        intro t
        rw [rankDistance_eval, lowerBlock_add_smul, hWittZero, zero_add, Matrix.smul_mul, map_smul, smul_eq_mul]
      simp only [e]
      have hc : ContinuousAt (fun t : ℂ => φ (inverseFrameLowerVariation Frame2 Δ * (Ab Frame2 (T₀ + t • Δ)).adjugate)) 0 :=
        ((LinearMap.continuous_of_finiteDimensional φ).comp
          (continuous_const.matrix_mul (hAbContinuous Δ).matrix_adjugate)).continuousAt
      have k := hasDerivAt_mul_self_zero hc
      simp only [zero_smul, add_zero] at k
      exact k.deriv
    have htan : ∀ y : Fin m → ℂ, inverseFrameLowerVariation Frame2 (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) =
        (∑ i, y i • Ξ i) * Ab Frame2 T₀ := by
      intro y
      have hdiff : DifferentiableAt ℂ (fun w i j => Φ w i j) 0 :=
        differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => (han i j 0 h0).differentiableAt
      have hDerivLine : HasDerivAt (fun s : ℂ => fun i j => Φ (s • y) i j) (fderiv ℂ (fun w i j => Φ w i j) 0 y) 0 := by
        have hDeriv25 : HasDerivAt (fun s : ℂ => s • y) ((1 : ℂ) • y) 0 := (hasDerivAt_id (0 : ℂ)).smul_const y
        rw [one_smul] at hDeriv25
        have hFDeriv : HasFDerivAt (fun w i j => Φ w i j) (fderiv ℂ (fun w i j => Φ w i j) 0) ((0 : ℂ) • y) := by
          rw [zero_smul]
          exact hdiff.hasFDerivAt
        exact hFDeriv.comp_hasDerivAt (0 : ℂ) hDeriv25
      have hEventuallyMem : ∀ᶠ s in 𝓝 (0 : ℂ), s • y ∈ D' := by
        have : Continuous fun s : ℂ => s • y := continuous_id.smul continuous_const
        exact this.continuousAt.preimage_mem_nhds (by rw [zero_smul]; exact hD'.mem_nhds h0)
      ext i j
      have hL : HasDerivAt (fun s : ℂ => ∑ k, Frame2⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j))
          (inverseFrameLowerVariation Frame2 (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) i j) 0 := by
        rw [shiftOverlap_apply]
        refine HasDerivAt.fun_sum fun k _ => ?_
        have := ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 hDerivLine) k)) j).sub_const (T₀ k j)
        simpa using this.const_mul (Frame2⁻¹ (Sum.inr i) (Sum.inl k))
      have hContEntry : ContinuousAt (fun s : ℂ => ((∑ i, y i • Ξ i) * Ab Frame2 (Φ (s • y))) i j) 0 := by
        have hContPhi : ContinuousAt (fun s : ℂ => Φ (s • y)) 0 :=
          continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
            ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 hDerivLine) a)) b).continuousAt
        have h1 : ContinuousAt (fun s : ℂ => Ab Frame2 (Φ (s • y))) 0 :=
          (continuous_upperBlock Frame2).continuousAt.comp (f := fun s : ℂ => Φ (s • y)) hContPhi
        have h2 : Continuous fun M : Matrix (Fin G) (Fin G) ℂ => (∑ i, y i • Ξ i) * M :=
          continuous_const.matrix_mul continuous_id
        have : ContinuousAt (fun s : ℂ => (∑ i, y i • Ξ i) * Ab Frame2 (Φ (s • y))) 0 :=
          h2.continuousAt.comp (f := fun s : ℂ => Ab Frame2 (Φ (s • y))) h1
        exact (continuousAt_pi.1 (continuousAt_pi.1 this i)) j
      have hR := hasDerivAt_mul_self_zero hContEntry
      have hEventuallyEq : (fun s : ℂ => ∑ k, Frame2⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j)) =ᶠ[𝓝 0]
          fun s => s * ((∑ i, y i • Ξ i) * Ab Frame2 (Φ (s • y))) i j := by
        filter_upwards [hEventuallyMem] with s hs
        obtain ⟨k, -, hk⟩ := hExistsFactor (s • y) hs
        obtain ⟨h1, h2⟩ := change_support_weight_bound Frame2 hDetNe32 (Φ (s • y)) k _ hk
        have h3 : k * Ab Frame2 (Φ (s • y)) = 1 := mul_eq_one_comm2 h1
        have hB : wittMat Frame2 (Φ (s • y)) = s • ((∑ i, y i • Ξ i) * Ab Frame2 (Φ (s • y))) := by
          calc wittMat Frame2 (Φ (s • y)) = wittMat Frame2 (Φ (s • y)) * (k * Ab Frame2 (Φ (s • y))) := by rw [h3, Matrix.mul_one]
            _ = (wittMat Frame2 (Φ (s • y)) * k) * Ab Frame2 (Φ (s • y)) := by rw [Matrix.mul_assoc]
            _ = _ := by
              rw [h2]
              simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, Matrix.smul_mul]
        have hWittEq : wittMat Frame2 (Φ (s • y)) = inverseFrameLowerVariation Frame2 (Φ (s • y) - T₀) := by
          have := lowerBlock_add_smul Frame2 T₀ (Φ (s • y) - T₀) 1
          rw [one_smul, add_sub_cancel, hWittZero, zero_add, one_smul] at this
          exact this
        have := congrFun (congrFun (hWittEq.symm.trans hB) i) j
        rw [shiftOverlap_apply] at this
        simpa [Matrix.smul_apply, smul_eq_mul] using this
      have hDeriv25 := hL.congr_of_eventuallyEq hEventuallyEq.symm
      rw [hDeriv25.unique hR]
      simp [hPhiZero9]
    set S : Submodule ℂ (Matrix (Fin G) (Fin G) ℂ) := Submodule.span ℂ (Set.range Ξ) with hS
    set ψ : Matrix (Fin G) (Fin G) ℂ → Matrix (Fin G) (Fin G) ℂ := fun X => inverseFrameLowerVariation Frame2 X * (Ab Frame2 T₀).adjugate with hψ
    set L : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin G) (Fin G) ℂ := Fintype.linearCombination ℂ Ξ with hLocal
    have hL : ∀ c, L c = ∑ i, c i • Ξ i := fun c => Fintype.linearCombination_apply ℂ Ξ c
    have hKerBot : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      rw [hL] at hc
      funext i
      exact Fintype.linearIndependent_iff.1 hLinIndep14 c hc i
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective L hKerBot
    have hLeftInv : ∀ c, π (L c) = c := fun c => by simpa using LinearMap.congr_fun hπ c
    have hMemS : ψ Δ ∈ S := by
      by_contra hn
      have hDiffNe : ψ Δ - L (π (ψ Δ)) ≠ 0 := by
        intro e
        apply hn
        rw [sub_eq_zero] at e
        rw [e, hL]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨i, j, hij⟩ : ∃ i j, (ψ Δ - L (π (ψ Δ))) i j ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact hDiffNe (Matrix.ext hc)
      let φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ :=
        { toFun := fun M => (M - L (π M)) i j
          map_add' := by intro x y; simp only [map_add, Matrix.sub_apply, Matrix.add_apply]; ring
          map_smul' := by intro c x; simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
      have hPhiXi : ∀ k, φ (Ξ k) = 0 := by
        intro k
        have e : Ξ k = L (Pi.single k 1) := by
          rw [hL]
          simp [Pi.single_apply]
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [e, hLeftInv, sub_self, Matrix.zero_apply]
      have k := hΔ (Place2 Frame2 φ) ⟨φ, hPhiXi, rfl⟩
      change deriv (fun t : ℂ => matrixEval (T₀ + t • Δ) (Place2 Frame2 φ)) 0 = 0 at k
      rw [hLinFunc] at k
      exact hij k
    obtain ⟨y', hy'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hMemS
    set y : Fin m → ℂ := ((Ab Frame2 T₀).det)⁻¹ • y' with hy
    have hDerivEq : ψ (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) = ψ Δ := by
      have hSumEq : ∑ i, y' i • Ξ i = inverseFrameLowerVariation Frame2 Δ * (Ab Frame2 T₀).adjugate := hy'
      simp only [hψ]
      rw [htan, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, ← hSumEq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hy, Pi.smul_apply, smul_eq_mul, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ hDetNe, one_mul]
    have hinj : ∀ X X', ψ X = ψ X' → X = X' := by
      intro X X' h
      have hadj : IsUnit (Ab Frame2 T₀).adjugate.det := by
        rw [Matrix.det_adjugate]
        exact isUnit_iff_ne_zero.2 (pow_ne_zero _ hDetNe)
      have h2 : inverseFrameLowerVariation Frame2 X = inverseFrameLowerVariation Frame2 X' := by
        have k := congrArg (· * ((Ab Frame2 T₀).adjugate)⁻¹) h
        simpa [hψ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hadj] using k
      have h3 : inverseFrameLowerVariation Frame2 (X - X') = 0 := by rw [inverse_frame_lower_variation_sub, h2, sub_self]
      exact sub_eq_zero.1 (eq_zero_of_shiftOverlap_eq_zero Frame2 hDetNe32 T₀ hcol _ h3)
    rw [hV]
    exact ⟨y, (hinj _ _ hDerivEq).symm⟩


end MixedShimura2.FrameChartLinearization
