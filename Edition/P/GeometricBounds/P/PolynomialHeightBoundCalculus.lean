/- Reading edition
Develops closure properties of polynomially height-bounded functions and uses them to show
regular functions are stable under polynomial evaluation, assembling the common refinement
step.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} {n : ℕ}

private lemma one_le_one_add_normSq (v : ComplexVec n) : 1 ≤ 1 + normSq2 v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private lemma norm_apply_le_one_add_sum_norm_sq (v : ComplexVec n) (i : Fin n) : ‖v i‖ ≤ 1 + normSq2 v := by
  have h : ‖v i‖ ^ 2 ≤ normSq2 v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  nlinarith [sq_nonneg (‖v i‖ - 1), norm_nonneg (v i)]

private lemma exists_norm_eval_le_total_degree_bound (Q : MvPolynomial (Fin n) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ComplexVec n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + normSq2 ξ) ^ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ m i‖ ≤ ∏ i, (1 + normSq2 ξ) ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_one_add_sum_norm_sq ξ i) _
    _ = (1 + normSq2 ξ) ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + normSq2 ξ) ^ Q.totalDegree := by
        refine pow_le_pow_right₀ (one_le_one_add_normSq ξ) ?_
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private def HasPolynomialGrowthAfterScaling (W : BranchedDomain X n) (φ : X → ℝ) : Prop :=
  ∃ (a b : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ W.Ω,
    ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x ≤ C * (1 + normSq2 (W.p x)) ^ b

private lemma HasPolynomialGrowthAfterScaling.mono {W : BranchedDomain X n} {φ ψ : X → ℝ} (hφ : HasPolynomialGrowthAfterScaling W φ)
    (h : ∀ x ∈ W.Ω, ψ x ≤ φ x) : HasPolynomialGrowthAfterScaling W ψ := by
  obtain ⟨a, b, C, hCNonneg, hC⟩ := hφ
  exact ⟨a, b, C, hCNonneg, fun x hx =>
    (mul_le_mul_of_nonneg_left (h x hx) (pow_nonneg (norm_nonneg _) _)).trans (hC x hx)⟩

private lemma HasPolynomialGrowthAfterScaling.const (W : BranchedDomain X n) {c : ℝ} (hc : 0 ≤ c) :
    HasPolynomialGrowthAfterScaling W fun _ => c :=
  ⟨0, 0, c, hc, fun x _ => by simp⟩

private lemma HasPolynomialGrowthAfterScaling.mul {W : BranchedDomain X n} {φ ψ : X → ℝ} (hφ : HasPolynomialGrowthAfterScaling W φ)
    (hψ : HasPolynomialGrowthAfterScaling W ψ) (hPsiNonneg : ∀ x ∈ W.Ω, 0 ≤ ψ x) : HasPolynomialGrowthAfterScaling W fun x => φ x * ψ x := by
  obtain ⟨a, b, C, hCNonneg, hC⟩ := hφ
  obtain ⟨a', b', C', hCprimeNonneg, hC'⟩ := hψ
  refine ⟨a + a', b + b', C * C', mul_nonneg hCNonneg hCprimeNonneg, fun x hx => ?_⟩
  have hs := zero_le_one.trans (one_le_one_add_normSq (W.p x))
  calc ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ (a + a') * (φ x * ψ x)
        = (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x) * (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a' * ψ x) := by
          ring
    _ ≤ (C * (1 + normSq2 (W.p x)) ^ b) * (C' * (1 + normSq2 (W.p x)) ^ b') :=
        mul_le_mul (hC x hx) (hC' x hx) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hPsiNonneg x hx))
          (mul_nonneg hCNonneg (pow_nonneg hs _))
    _ = C * C' * (1 + normSq2 (W.p x)) ^ (b + b') := by ring

private lemma HasPolynomialGrowthAfterScaling.pow {W : BranchedDomain X n} {φ : X → ℝ} (hφ : HasPolynomialGrowthAfterScaling W φ)
    (hPhiNonneg : ∀ x ∈ W.Ω, 0 ≤ φ x) (k : ℕ) : HasPolynomialGrowthAfterScaling W fun x => φ x ^ k := by
  induction k with
  | zero => exact HasPolynomialGrowthAfterScaling.mono (HasPolynomialGrowthAfterScaling.const W zero_le_one) fun x _ => by simp
  | succ k ih =>
    exact HasPolynomialGrowthAfterScaling.mono (HasPolynomialGrowthAfterScaling.mul ih hφ hPhiNonneg) fun x _ => le_of_eq (pow_succ _ _)

private lemma HasPolynomialGrowthAfterScaling.add {W : BranchedDomain X n} {φ ψ : X → ℝ} (hφ : HasPolynomialGrowthAfterScaling W φ)
    (hψ : HasPolynomialGrowthAfterScaling W ψ) : HasPolynomialGrowthAfterScaling W fun x => φ x + ψ x := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_eval_le_total_degree_bound W.Δ
  obtain ⟨a, b, C, hCNonneg, hC⟩ := hφ
  obtain ⟨a', b', C', hCprimeNonneg, hC'⟩ := hψ
  refine ⟨a + a', W.Δ.totalDegree * (a + a') + b + b', K ^ a' * C + K ^ a * C', by positivity,
    fun x hx => ?_⟩
  have hs := one_le_one_add_normSq (W.p x)
  have hs0 : 0 ≤ 1 + normSq2 (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + normSq2 (W.p x)
  set d := W.Δ.totalDegree
  have e1 : D ^ a' * (D ^ a * φ x) ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
    calc D ^ a' * (D ^ a * φ x) ≤ D ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg hCNonneg (pow_nonneg hs0 _))
      _ = K ^ a' * C * s ^ (d * a' + b) := by ring
      _ ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) hCNonneg)
  have e2 : D ^ a * (D ^ a' * ψ x) ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
    calc D ^ a * (D ^ a' * ψ x) ≤ D ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_left (hC' x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg hCprimeNonneg (pow_nonneg hs0 _))
      _ = K ^ a * C' * s ^ (d * a + b') := by ring
      _ ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) hCprimeNonneg)
  calc D ^ (a + a') * (φ x + ψ x) = D ^ a' * (D ^ a * φ x) + D ^ a * (D ^ a' * ψ x) := by ring
    _ ≤ _ := by linarith

private lemma HasPolynomialGrowthAfterScaling.finset_sum10 {W : BranchedDomain X n} {ι : Type} (s : Finset ι) (φ : ι → X → ℝ)
    (h : ∀ i ∈ s, HasPolynomialGrowthAfterScaling W (φ i)) : HasPolynomialGrowthAfterScaling W fun x => ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact HasPolynomialGrowthAfterScaling.mono (HasPolynomialGrowthAfterScaling.const W le_rfl) fun x _ => by simp
  | insert i s hi ih =>
    refine HasPolynomialGrowthAfterScaling.mono (HasPolynomialGrowthAfterScaling.add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) fun x _ => le_of_eq ?_
    rw [Finset.sum_insert hi]

variable [TopologicalSpace X]

private lemma HasPolynomialGrowthAfterScaling.of_regularFunction {W : BranchedDomain X n} {g : X → ℂ} (hg : W.IsRegularFunction g) :
    HasPolynomialGrowthAfterScaling W fun x => ‖g x‖ := by
  obtain ⟨a, C, hC⟩ := hg.2
  refine ⟨a, a * (W.Δ.totalDegree + 1), max C 0, le_max_right _ _, fun x hx => (hC x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans (one_le_one_add_normSq _)) _)

private lemma HasPolynomialGrowthAfterScaling.regularFunction_of_bound {W : BranchedDomain X n} {f : X → ℂ} (hf : W.IsRegularAlong f)
    (hb : HasPolynomialGrowthAfterScaling W fun x => ‖f x‖) : W.IsRegularFunction f := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_eval_le_total_degree_bound W.Δ
  obtain ⟨a, b, C, hCNonneg, hC⟩ := hb
  refine ⟨hf, a + b, K ^ b * C, fun x hx => ?_⟩
  have hs := one_le_one_add_normSq (W.p x)
  have hs0 : 0 ≤ 1 + normSq2 (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + normSq2 (W.p x)
  set d := W.Δ.totalDegree
  calc D ^ (a + b) * ‖f x‖ = D ^ b * (D ^ a * ‖f x‖) := by ring
    _ ≤ D ^ b * (C * s ^ b) := mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
    _ ≤ (K * s ^ d) ^ b * (C * s ^ b) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg hCNonneg (pow_nonneg hs0 _))
    _ = K ^ b * C * s ^ (b * (d + 1)) := by ring
    _ ≤ K ^ b * C * s ^ ((a + b) * (d + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
          (mul_nonneg (pow_nonneg hK0 _) hCNonneg)

private lemma regular_eval_polynomial (additionLawsExistIff : BoxEstimates) {W : BranchedDomain X n} (hW : W.IsFiniteCover) {m : ℕ}
    (t : Fin m → X → ℂ) (ht : ∀ i, W.IsRegularFunction (t i)) (Q : MvPolynomial (Fin m) ℂ) :
    W.IsRegularFunction fun x => MvPolynomial.eval (fun i => t i x) Q := by
  have L := additionLawsExistIff.regularFunction_of_bound n X W hW
  induction Q using MvPolynomial.induction_on with
  | C c => exact L.2.2.1 _ _ (L.1 (MvPolynomial.C c)) fun x _ => by simp
  | add p q hp hq => exact L.2.2.1 _ _ (L.2.1 _ _ hp hq).1 fun x _ => by simp
  | mul_X p i hp => exact L.2.2.1 _ _ (L.2.1 _ _ hp (ht i)).2 fun x _ => by simp

private lemma leadingScaledAuto_inverse (additionLawsExistIff : BoxEstimates) {U V T : BranchedDomain X n} {J : X → ℂ}
    (hU : U.IsFiniteCover) (hV : U.IsLeadingScaledAuto V J) (hT : U.IsLeadingScaledAuto T 1) (hProjEq12 : T.p = U.p)
    (hSubset63 : T.Ω ⊆ V.Ω) : V.IsLeadingScaledAuto T fun x => (J x)⁻¹ := by
  have hVs : V.IsFiniteCover := hV.1
  have hTs : T.IsFiniteCover := hT.1
  obtain ⟨h, hh, hDenom12, hhProp⟩ := hV.2.2.1
  have hUV : ∀ f, U.IsRegularFunction f → V.IsRegularFunction f := hV.2.2.2.1
  have hJNe : ∀ x ∈ V.Ω, J x ≠ 0 := hV.2.2.2.2.2.1
  have hVProp := hV.2.2.2.2.2.2
  obtain ⟨g, hg, hRangeSubset, -⟩ := hT.2.2.1
  have hUT : ∀ f, U.IsRegularFunction f → T.IsRegularFunction f := hT.2.2.2.1
  have hOmegaSub : ∀ x ∈ V.Ω, x ∈ U.Ω ∧ h x ≠ 0 := fun x hx => by rw [hDenom12] at hx; exact hx
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => (hOmegaSub x (hSubset63 hx)).1
  have LU := additionLawsExistIff.regularFunction_of_bound n X U hU
  have LT := additionLawsExistIff.regularFunction_of_bound n X T hTs
  have uFacts := additionLawsExistIff.hAddition3 n X U hU
  have weightedDigitVector := additionLawsExistIff.hAddition3 n X V hVs
  have hpU : ∀ i, U.IsRegularFunction fun x => U.p x i := fun i =>
    LU.2.2.1 _ _ (LU.1 (MvPolynomial.X i)) fun x _ => by simp
  have hTransfer : ∀ (O : Set (ComplexVec n)) (ρ : ComplexVec n → X), U.IsLocalSection O ρ → ∀ η ∈ O, ρ η ∈ V.Ω →
      DifferentiableAt ℂ (V.p ∘ ρ) η := by
    intro O ρ hρ η hη hRhoMem
    have hONhds : O ∈ 𝓝 η := hρ.1.mem_nhds hη
    have hCompDiffAt : DifferentiableAt ℂ (h ∘ ρ) η := (hh.1 O ρ hρ).differentiableAt hONhds
    have hNonzero : ∀ᶠ ζ in 𝓝 η, ρ ζ ∈ V.Ω := by
      filter_upwards [hONhds, hCompDiffAt.continuousAt.eventually_ne (hOmegaSub _ hRhoMem).2] with ζ hζ hζ'
      rw [hDenom12]
      exact ⟨(hρ.2.2 ζ hζ).1, hζ'⟩
    refine differentiableAt_pi.2 fun i => ?_
    obtain ⟨localFun, hfi, hBoundsSpec⟩ := hhProp i
    have hFCompDiffAt : DifferentiableAt ℂ (localFun ∘ ρ) η := (hfi.1 O ρ hρ).differentiableAt hONhds
    refine (hFCompDiffAt.mul (hCompDiffAt.inv (hOmegaSub _ hRhoMem).2)).congr_of_eventuallyEq ?_
    filter_upwards [hNonzero] with ζ hζ
    show _ = localFun (ρ ζ) * (h (ρ ζ))⁻¹
    rw [← div_eq_mul_inv]
    exact eq_div_of_mul_eq (hOmegaSub _ hζ).2 (hBoundsSpec _ hζ)
  have hpT : ∀ i, T.IsRegularFunction fun x => V.p x i := by
    intro i
    obtain ⟨localFun, hfi, hBoundsSpec⟩ := hhProp i
    have hinv : T.IsRegularFunction h⁻¹ := LT.2.2.2.2.1 h (hUT h hh) fun x hx => (hOmegaSub x (hSubset63 hx)).2
    refine LT.2.2.1 _ _ (LT.2.1 _ _ (hUT localFun hfi) hinv).2 fun x hx => ?_
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← hBoundsSpec x (hSubset63 hx), mul_inv_cancel_right₀ (hOmegaSub x (hSubset63 hx)).2]
  have hRegularMono : ∀ f, V.IsRegularFunction f → T.IsRegularFunction f := by
    intro f hf
    have hRegularF : T.IsRegularAlong f := by
      intro O σ hσ ξ hξ
      have hChartU : U.IsLocalSection O σ := ⟨hσ.1, hσ.2.1, fun ζ hζ =>
        ⟨hTU _ (hσ.2.2 ζ hζ).1, by rw [← hProjEq12]; exact (hσ.2.2 ζ hζ).2⟩⟩
      have hx₀ : σ ξ ∈ V.Ω := hSubset63 (hσ.2.2 ξ hξ).1
      obtain ⟨O', τ, hτ, hSectionLocal, hMemOpen, hfτ⟩ := (weightedDigitVector.2.2.2.2.1 f).1 hf.1 (σ ξ) hx₀
      have hTendsto24 : Tendsto σ (𝓝 ξ) (𝓝[V.Ω] (σ ξ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
          eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => hSubset63 (hσ.2.2 ζ hζ).1⟩
      have hLocalInverse : ∀ᶠ ζ in 𝓝 ξ, τ (V.p (σ ζ)) = σ ζ := by
        have hl := weightedDigitVector.2.2.2.1 O' τ hτ (V.p (σ ξ)) hSectionLocal
        rw [hMemOpen] at hl
        exact hTendsto24.eventually hl
      have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ (V.p ∘ σ)) ξ :=
        (hfτ.differentiableAt (hτ.1.mem_nhds hSectionLocal)).comp ξ (hTransfer O σ hChartU ξ hξ hx₀)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hLocalInverse] with ζ hζ
      simp only [Function.comp_apply, hζ]
    refine HasPolynomialGrowthAfterScaling.regularFunction_of_bound hRegularF ?_
    obtain ⟨a, C, hC⟩ := hf.2
    have hDeltaNeZero : ∀ x ∈ T.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0 := fun x hx => hVs.2.1 x (hSubset63 hx)
    have hΔ : T.IsRegularFunction (fun x => MvPolynomial.eval (V.p x) V.Δ)⁻¹ :=
      LT.2.2.2.2.1 _ (regular_eval_polynomial additionLawsExistIff hTs (fun i x => V.p x i) hpT V.Δ) hDeltaNeZero
    have hs : HasPolynomialGrowthAfterScaling T fun x => 1 + normSq2 (V.p x) :=
      HasPolynomialGrowthAfterScaling.add (HasPolynomialGrowthAfterScaling.const T zero_le_one)
        (HasPolynomialGrowthAfterScaling.finset_sum10 Finset.univ (fun i x => ‖V.p x i‖ ^ 2) fun i _ =>
          HasPolynomialGrowthAfterScaling.pow (HasPolynomialGrowthAfterScaling.of_regularFunction (hpT i)) (fun _ _ => norm_nonneg _) 2)
    have hb := HasPolynomialGrowthAfterScaling.mul
      (HasPolynomialGrowthAfterScaling.pow (HasPolynomialGrowthAfterScaling.of_regularFunction hΔ) (fun _ _ => norm_nonneg _) a)
      (HasPolynomialGrowthAfterScaling.mul (HasPolynomialGrowthAfterScaling.const T (abs_nonneg C))
        (HasPolynomialGrowthAfterScaling.pow hs (fun x _ => zero_le_one.trans (one_le_one_add_normSq _))
          (a * (V.Δ.totalDegree + 1)))
        fun x _ => pow_nonneg (zero_le_one.trans (one_le_one_add_normSq _)) _)
      fun x _ => mul_nonneg (abs_nonneg C) (pow_nonneg (zero_le_one.trans (one_le_one_add_normSq _)) _)
    refine HasPolynomialGrowthAfterScaling.mono hb fun x hx => ?_
    have hD := hDeltaNeZero x hx
    have hx' := hC x (hSubset63 hx)
    set D := MvPolynomial.eval (V.p x) V.Δ
    simp only [Pi.inv_apply]
    calc ‖f x‖ = ‖D⁻¹‖ ^ a * (‖D‖ ^ a * ‖f x‖) := by
          rw [← mul_assoc, ← mul_pow, ← norm_mul, inv_mul_cancel₀ hD, norm_one, one_pow, one_mul]
      _ ≤ ‖D⁻¹‖ ^ a * (|C| * (1 + normSq2 (V.p x)) ^ (a * (V.Δ.totalDegree + 1))) :=
          mul_le_mul_of_nonneg_left (hx'.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (pow_nonneg (zero_le_one.trans (one_le_one_add_normSq _)) _))) (pow_nonneg (norm_nonneg _) _)
  refine ⟨hTs, hT.2.1, ⟨g, hUV g hg, ?_, fun i => ⟨fun x => U.p x i * g x,
    hUV _ (LU.2.1 _ _ (hpU i) hg).2, fun x _ => by rw [hProjEq12]⟩⟩, hRegularMono,
    LT.2.2.2.2.1 J (hRegularMono J hV.2.2.2.2.1) (fun x hx => hJNe x (hSubset63 hx)),
    fun x hx => inv_ne_zero (hJNe x (hSubset63 hx)), ?_⟩
  · ext x
    refine ⟨fun hx => ⟨hSubset63 hx, ?_⟩, fun hx => ?_⟩
    · rw [hRangeSubset] at hx
      exact hx.2
    · rw [hRangeSubset]
      exact ⟨(hOmegaSub x hx.1).1, hx.2⟩
  · intro O σ hσ ξ hξ hxU
    have hxV : σ ξ ∈ V.Ω := hSubset63 hxU
    obtain ⟨O', ρ, hρ, hSectionLocal, hMemOpen2, -⟩ :=
      (uFacts.2.2.2.2.1 0).1 (fun _ _ _ => differentiableOn_const 0) (σ ξ) (hOmegaSub _ hxV).1
    have hRhoMemV : ρ (U.p (σ ξ)) ∈ V.Ω := by rw [hMemOpen2]; exact hxV
    have hVpCompDiff : DifferentiableAt ℂ (V.p ∘ ρ) (U.p (σ ξ)) := hTransfer O' ρ hρ _ hSectionLocal hRhoMemV
    have hJacobianDet : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det = J (σ ξ) := by
      have hj := hVProp O' ρ hρ _ hSectionLocal hRhoMemV
      rwa [hMemOpen2] at hj
    have hUpCompDiff : DifferentiableAt ℂ (U.p ∘ σ) ξ := differentiableAt_pi.2 fun i =>
      ((hUV _ (hpU i)).1 O σ hσ).differentiableAt (hσ.1.mem_nhds hξ)
    have hTendsto24 : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
        eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => (hOmegaSub _ (hσ.2.2 ζ hζ).1).1⟩
    have hLocalInverse : (V.p ∘ ρ) ∘ (U.p ∘ σ) =ᶠ[𝓝 ξ] id := by
      have hl := uFacts.2.2.2.1 O' ρ hρ (U.p (σ ξ)) hSectionLocal
      rw [hMemOpen2] at hl
      filter_upwards [hTendsto24.eventually hl, hσ.1.mem_nhds hξ] with ζ hζ hPointMem7
      simp only [Function.comp_apply, hζ, id_eq]
      exact (hσ.2.2 ζ hPointMem7).2
    have hDerivUnique := ((hVpCompDiff.hasFDerivAt.comp ξ hUpCompDiff.hasFDerivAt).congr_of_eventuallyEq hLocalInverse.symm).unique
      (hasFDerivAt_id ξ)
    have h1 : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det * (fderiv ℂ (U.p ∘ σ) ξ).det = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
        ← ContinuousLinearMap.toLinearMap_comp, hDerivUnique, ContinuousLinearMap.coe_id, LinearMap.det_id]
    rw [hProjEq12]
    show _ = (J (σ ξ))⁻¹
    rw [← hJacobianDet]
    exact eq_inv_of_mul_eq_one_right h1

theorem common_refinement_step : CommonRefinementStep := by
  intro additionLawsExistIff n X _ U V V' J J' hU hV hV'
  obtain ⟨h, hh, hDenom12, -⟩ := hV.2.2.1
  obtain ⟨h', hh', hHProp, -⟩ := hV'.2.2.1
  have LU := additionLawsExistIff.regularFunction_of_bound n X U hU.1
  have uFacts := additionLawsExistIff.hAddition3 n X U hU.1
  have hNonzero : ∃ x ∈ U.Ω, (h * h') x ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hV.2.1
    obtain ⟨x', hx'⟩ := hV'.2.1
    rw [hDenom12] at hx₀
    rw [hHProp] at hx'
    have hPreconnSpec := (uFacts.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
    have hnb := mem_closure_iff_nhdsWithin_neBot.1 (hPreconnSpec hx'.1)
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x', h' y ≠ 0 :=
      (uFacts.2.2.2.2.2.1 h' hh'.1 x' hx'.1).eventually_ne hx'.2
    have h2 := nhdsWithin_mono x' (fun y (hy : y ∈ {x ∈ U.Ω | h x ≠ 0}) => hy.1) h1
    have h3 : ∀ᶠ y in 𝓝[{x ∈ U.Ω | h x ≠ 0}] x', y ∈ {x ∈ U.Ω | h x ≠ 0} := self_mem_nhdsWithin
    obtain ⟨y, hy1, hy2⟩ := (h3.and h2).exists
    exact ⟨y, hy1.1, mul_ne_zero hy1.2 hy2⟩
  obtain ⟨⟨T, hT, hProjEq12, hTProp⟩, -⟩ := additionLawsExistIff.extensionBound2 n X U (h * h') hU (LU.2.1 h h' hh hh').2 hNonzero
  obtain ⟨g, -, hRangeSubset, -⟩ := hT.2.2.1
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => by rw [hRangeSubset] at hx; exact hx.1
  refine ⟨T, fun x => (J x)⁻¹, fun x => (J' x)⁻¹, hProjEq12,
    leadingScaledAuto_inverse additionLawsExistIff hU.1 hV hT hProjEq12 fun x hx => ?_,
    leadingScaledAuto_inverse additionLawsExistIff hU.1 hV' hT hProjEq12 fun x hx => ?_⟩
  · rw [hDenom12]; exact ⟨hTU x hx, left_ne_zero_of_mul (hTProp x hx)⟩
  · rw [hHProp]; exact ⟨hTU x hx, right_ne_zero_of_mul (hTProp x hx)⟩

end ArithmeticCore.MilnorWood2.Normalization2
