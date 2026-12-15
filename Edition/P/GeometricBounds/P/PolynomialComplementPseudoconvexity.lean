/- Reading edition
Shows sublevel sets cut out by a nonvanishing analytic function admit smooth
plurisubharmonic exhaustions with compact closures, assembling pseudoconvexity of
polynomial nonvanishing loci.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace polynomial_complement_exhaustion

open Hyperbolic2 (ComplexVec normSq2 leviForm2 exists_conjugating isPseudoconvexDomain)
open Filter Topology Metric
open scoped ContDiff

theorem cont_diff_sum_norm_sq2 {ι : Type} [Fintype ι] {r : ℕ∞ω} : ContDiff ℝ r (normSq2 : (ι → ℂ) → ℝ) := by
  show ContDiff ℝ r (fun v : ι → ℂ => ∑ i, ‖v i‖ ^ 2)
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ ℂ i)

theorem sum_norm_sq_nonneg14 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem levi_form_add2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    leviForm2 (f + g) y v = leviForm2 f y v + leviForm2 g y v := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDerivEq23 : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hzF hz2
    exact fderiv_add (hzF.differentiableAt (by norm_num)) (hz2.differentiableAt (by norm_num))
  have h2 : fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
    rw [hDerivEq23.fderiv_eq]; exact fderiv_add hf1 hg1
  unfold leviForm2
  rw [h2]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

theorem levi_form_sum_norm_sq_comp_analytic (hL : leviFormCalculus) {m j : ℕ} {H : ComplexVec m → ComplexVec j} {q : ComplexVec m}
    (hH : AnalyticAt ℂ H q)
    (v : ComplexVec m) : leviForm2 (normSq2 ∘ H) q v = normSq2 (fderiv ℂ H q v) := by
  rw [hL.2.1 (ComplexVec m) (ComplexVec j) normSq2 H q v cont_diff_sum_norm_sq2.contDiffAt hH]
  exact (hL.2.2.2 j (H q) (fderiv ℂ H q v)).1

theorem deriv_inv_one_sub {y : ℝ} (hy : y < 1) :
    deriv (fun x : ℝ => (1 - x)⁻¹) y = ((1 - y) ^ 2)⁻¹ := by
  have hNonzero : (1 : ℝ) - y ≠ 0 := by linarith
  have h := ((hasDerivAt_id y).const_sub 1).inv hNonzero
  rw [show (fun x : ℝ => (1 - x)⁻¹) = (fun x => 1 - id x)⁻¹ from rfl, h.deriv]
  simp

theorem second_deriv_inv_one_sub_nonneg {y : ℝ} (hy : y < 1) :
    0 ≤ deriv (deriv fun x : ℝ => (1 - x)⁻¹) y := by
  have hDerivEq23 : deriv (fun x : ℝ => (1 - x)⁻¹) =ᶠ[𝓝 y] fun x => ((1 - x) ^ 2)⁻¹ := by
    filter_upwards [Iio_mem_nhds hy] with x hx using deriv_inv_one_sub hx
  have hNonzero : ((1 : ℝ) - y) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith)
  have h := (((hasDerivAt_id y).const_sub 1).pow 2).inv hNonzero
  rw [hDerivEq23.deriv_eq, show (fun x : ℝ => ((1 - x) ^ 2)⁻¹) = ((fun x => 1 - id x) ^ 2)⁻¹ from rfl,
    h.deriv]
  have hpos : 0 < 1 - y := by linarith
  simp only [id]
  apply div_nonneg _ (by positivity)
  norm_num
  nlinarith [hpos]

theorem pseudoconvex_nonzero_inter_ball_preimage (hL : leviFormCalculus) {m k : ℕ} {g : ComplexVec m → ℂ}
    {F : ComplexVec m → ComplexVec k}
    (hg : Continuous g) (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q)
    (hAnalyticF3 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q) :
    isPseudoconvexDomain {q | g q ≠ 0 ∧ normSq2 (F q) < 1} := by
  set Ω := {q | g q ≠ 0 ∧ normSq2 (F q) < 1} with hOmegaPos
  set G : ComplexVec m → ComplexVec (m + 1) := fun q => Fin.cons (g q)⁻¹ q with hG
  set χ : ℝ → ℝ := fun x => (1 - x)⁻¹ with hχ
  have hGAnalytic : ∀ q, g q ≠ 0 → AnalyticAt ℂ G q := by
    intro q hq
    refine analyticAt_pi_iff.mpr fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact (hgA q hq).inv hq
    · simp only [Fin.cons_succ]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
  have hChiSmooth : ∀ x : ℝ, x < 1 → ContDiffAt ℝ ∞ χ x := fun x hx =>
    (contDiffAt_const.sub contDiffAt_id).inv (by simp only [id]; linarith)
  have hNormSqGSmooth : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (normSq2 ∘ G) q := fun q hq =>
    cont_diff_sum_norm_sq2.contDiffAt.comp q (((hGAnalytic q hq).contDiffAt).restrict_scalars ℝ)
  have hNormSqFSmooth : ∀ q, g q ≠ 0 → ContDiffAt ℝ ∞ (normSq2 ∘ F) q := fun q hq =>
    cont_diff_sum_norm_sq2.contDiffAt.comp q (((hAnalyticF3 q hq).contDiffAt).restrict_scalars ℝ)
  have hρ : ∀ q ∈ Ω, ContDiffAt ℝ ∞ (normSq2 ∘ G + χ ∘ (normSq2 ∘ F)) q := fun q hq =>
    (hNormSqGSmooth q hq.1).add ((hChiSmooth _ hq.2).comp q (hNormSqFSmooth q hq.1))
  have hChiPos : ∀ x : ℝ, x < 1 → 0 < χ x := fun x hx => inv_pos.mpr (by linarith)
  have hNormSqG : ∀ q, normSq2 (G q) = ‖(g q)⁻¹‖ ^ 2 + normSq2 q := fun q => by
    simp only [hG, normSq2, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hFc : ∀ q, g q ≠ 0 → ContinuousAt (fun z => normSq2 (F z)) q := fun q hq =>
    (cont_diff_sum_norm_sq2 (r := 0)).continuous.continuousAt.comp (hAnalyticF3 q hq).continuousAt
  have hopen : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    have h1 : ∀ᶠ z in 𝓝 q, g z ≠ 0 := hg.continuousAt.eventually_ne hq.1
    have h2 : ∀ᶠ z in 𝓝 q, normSq2 (F z) < 1 := (hFc q hq.1).eventually_lt continuousAt_const hq.2
    filter_upwards [h1, h2] with z hzF hz2
    exact ⟨hzF, hz2⟩
  refine ⟨hopen, normSq2 ∘ G + χ ∘ (normSq2 ∘ F), fun q hq => (hρ q hq).contDiffWithinAt, ?_, ?_⟩
  · intro q hq v
    have hTwoLeTop : (2 : ℕ∞ω) ≤ ∞ := by
      simp
    have hContDiff7 : ContDiffAt ℝ 2 (χ ∘ (normSq2 ∘ F)) q :=
      ((hChiSmooth _ hq.2).comp q (hNormSqFSmooth q hq.1)).of_le hTwoLeTop
    rw [levi_form_add2 ((hNormSqGSmooth q hq.1).of_le hTwoLeTop) hContDiff7,
      levi_form_sum_norm_sq_comp_analytic hL (hGAnalytic q hq.1),
      hL.2.2.1 (ComplexVec m) χ (normSq2 ∘ F) q v ((hNormSqFSmooth q hq.1).of_le hTwoLeTop)
        ((hChiSmooth _ hq.2).of_le hTwoLeTop),
      levi_form_sum_norm_sq_comp_analytic hL (hAnalyticF3 q hq.1)]
    have hDerivNonneg : 0 ≤ deriv χ ((normSq2 ∘ F) q) := by
      rw [Function.comp_apply, hχ, deriv_inv_one_sub hq.2]; positivity
    have hFProp := second_deriv_inv_one_sub_nonneg hq.2
    have := sum_norm_sq_nonneg14 (fderiv ℂ G q v)
    have := sum_norm_sq_nonneg14 (fderiv ℂ F q v)
    have : 0 ≤ deriv χ ((normSq2 ∘ F) q) * normSq2 (fderiv ℂ F q v) := mul_nonneg hDerivNonneg (sum_norm_sq_nonneg14 _)
    have hSecondDerivNonneg : 0 ≤ deriv (deriv χ) ((normSq2 ∘ F) q) := by
      rw [Function.comp_apply, hχ]; exact hFProp
    exact add_nonneg (sum_norm_sq_nonneg14 _)
      (add_nonneg (mul_nonneg hDerivNonneg (sum_norm_sq_nonneg14 _)) (mul_nonneg hSecondDerivNonneg (sq_nonneg _)))
  · intro c
    have hSublevel : ∀ y ∈ Ω, (normSq2 ∘ G + χ ∘ (normSq2 ∘ F)) y ≤ c →
        normSq2 y ≤ c ∧ 1 ≤ c * ‖g y‖ ^ 2 ∧ c * normSq2 (F y) ≤ c - 1 := by
      intro y hy hyProp5
      simp only [Pi.add_apply, Function.comp_apply, hNormSqG] at hyProp5
      have hx0 := sum_norm_sq_nonneg14 (F y)
      have h1x : 0 < 1 - normSq2 (F y) := by linarith [hy.2]
      have hChiMul : χ (normSq2 (F y)) * (1 - normSq2 (F y)) = 1 := by
        simp only [hχ]; exact inv_mul_cancel₀ h1x.ne'
      have hFy := hChiPos _ hy.2
      have hNormSqPos4 : 0 < ‖g y‖ ^ 2 := by have := norm_pos_iff.mpr hy.1; positivity
      have hInv2 : ‖(g y)⁻¹‖ ^ 2 * ‖g y‖ ^ 2 = 1 := by
        rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ hNormSqPos4.ne'
      have hInvNormSqNonneg : 0 ≤ ‖(g y)⁻¹‖ ^ 2 := by positivity
      have hy0 := sum_norm_sq_nonneg14 y
      refine ⟨by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    by_cases hc : c < 1
    · convert isCompact_empty
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hy
      by_contra hle
      push Not at hle
      obtain ⟨h1, h2, h3⟩ := hSublevel y hy hle
      nlinarith [sum_norm_sq_nonneg14 (F y), sum_norm_sq_nonneg14 y, sq_nonneg ‖g y‖]
    push Not at hc
    set K0 := {q : ComplexVec m | normSq2 q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with hK0Def
    have hK0 : IsClosed K0 :=
      (isClosed_le (cont_diff_sum_norm_sq2 (r := 0)).continuous continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
    have hGNeZero : ∀ q ∈ K0, g q ≠ 0 := fun q hq h => by
      have := hq.2
      rw [h, norm_zero] at this
      norm_num at this
    set K := K0 ∩ (fun z => normSq2 (F z)) ⁻¹' {x | c * x ≤ c - 1} with hKDef
    have hK : IsClosed K := ContinuousOn.preimage_isClosed_of_isClosed
      (fun q hq => (hFc q (hGNeZero q hq)).continuousWithinAt) hK0
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)
    have hKSub : K ⊆ Ω := fun q hq => ⟨hGNeZero q hq.1, by
      have h := hq.2
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at h
      nlinarith⟩
    have hS : {y ∈ Ω | (normSq2 ∘ G + χ ∘ (normSq2 ∘ F)) y ≤ c} =
        K ∩ (normSq2 ∘ G + χ ∘ (normSq2 ∘ F)) ⁻¹' Set.Iic c := by
      ext y
      constructor
      · rintro ⟨hy, hyProp5⟩
        obtain ⟨h1, h2, h3⟩ := hSublevel y hy hyProp5
        exact ⟨⟨⟨h1, h2⟩, h3⟩, hyProp5⟩
      · rintro ⟨hy, hyProp5⟩
        exact ⟨hKSub hy, hyProp5⟩
    rw [hS]
    have hClosed4 : IsClosed (K ∩ (normSq2 ∘ G + χ ∘ (normSq2 ∘ F)) ⁻¹' Set.Iic c) :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun q hq => (hρ q (hKSub hq)).continuousAt.continuousWithinAt) hK isClosed_Iic
    refine (isCompact_closedBall (0 : ComplexVec m) (c + 1)).of_isClosed_subset hClosed4 fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1.1.1
    have hi : ‖y i‖ ^ 2 ≤ normSq2 y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]


theorem sum_norm_sq_smul {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) : normSq2 (c • v) = ‖c‖ ^ 2 * normSq2 v := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem normSq_cons {m : ℕ} (a : ℂ) (q : ComplexVec m) :
    normSq2 (Fin.cons a q : ComplexVec (m + 1)) = ‖a‖ ^ 2 + normSq2 q := by
  simp only [normSq2, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

def B {m : ℕ} (g : ComplexVec m → ℂ) (k : ℕ) : Set (ComplexVec m) :=
  {q | g q ≠ 0 ∧ normSq2 q + ‖(g q)⁻¹‖ ^ 2 < k + 1}

theorem pseudoconvex_sublevel (hL : Hyperbolic2.leviFormCalculus) {m : ℕ} {g : ComplexVec m → ℂ} (hg : Continuous g)
    (hgA : ∀ q, g q ≠ 0 → AnalyticAt ℂ g q) (k : ℕ) : isPseudoconvexDomain (B g k) := by
  set c : ℂ := Complex.ofReal (Real.sqrt ((k : ℝ) + 1))⁻¹ with hc
  set F : ComplexVec m → ComplexVec (m + 1) := fun q => c • (Fin.cons (g q)⁻¹ q : ComplexVec (m + 1)) with hF
  have hAnalyticF3 : ∀ q, g q ≠ 0 → AnalyticAt ℂ F q := by
    intro q hq
    have hG : AnalyticAt ℂ (fun q => (Fin.cons (g q)⁻¹ q : ComplexVec (m + 1))) q := by
      refine analyticAt_pi_iff.mpr fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact (hgA q hq).inv hq
      · simp only [Fin.cons_succ]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt q
    exact hG.const_smul (c := c)
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hContDiff7 : ‖c‖ ^ 2 = ((k : ℝ) + 1)⁻¹ := by
    rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hk.le]
  have hBEq : B g k = {q | g q ≠ 0 ∧ normSq2 (F q) < 1} := by
    ext q
    simp only [B, Set.mem_ofPred_eq, hF, sum_norm_sq_smul, normSq_cons, hContDiff7]
    refine and_congr_right fun _ => ?_
    rw [inv_mul_lt_iff₀ hk, mul_one, add_comm (normSq2 q)]
  rw [hBEq]
  exact pseudoconvex_nonzero_inter_ball_preimage hL hg hgA hAnalyticF3

theorem closure_compact_subset_nonvanishing {m : ℕ} {g : ComplexVec m → ℂ} (hg : Continuous g) (k : ℕ) :
    IsCompact (closure (B g k)) ∧ closure (B g k) ⊆ {q | g q ≠ 0} := by
  set c : ℝ := (k : ℝ) + 1 with hc
  have hk : (0 : ℝ) < c := by positivity
  set K := {q : ComplexVec m | normSq2 q ≤ c ∧ 1 ≤ c * ‖g q‖ ^ 2} with hKDef
  have hK : IsClosed K :=
    (isClosed_le (cont_diff_sum_norm_sq2 (r := 0)).continuous continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul (hg.norm.pow 2)))
  have hBK : B g k ⊆ K := by
    intro q hq
    obtain ⟨h1, h2⟩ := hq
    have hNormSqPos4 : 0 < ‖g q‖ ^ 2 := by have := norm_pos_iff.mpr h1; positivity
    have hInv2 : ‖(g q)⁻¹‖ ^ 2 * ‖g q‖ ^ 2 = 1 := by
      rw [norm_inv, inv_pow]; exact inv_mul_cancel₀ hNormSqPos4.ne'
    have hInvNormSqNonneg : 0 ≤ ‖(g q)⁻¹‖ ^ 2 := by positivity
    have hQ := sum_norm_sq_nonneg14 q
    refine ⟨by linarith, ?_⟩
    nlinarith
  have hClosed4 : closure (B g k) ⊆ K := closure_minimal hBK hK
  refine ⟨(isCompact_closedBall (0 : ComplexVec m) (c + 1)).of_isClosed_subset isClosed_closure
    (hClosed4.trans fun y hy => ?_), hClosed4.trans fun q hq h => ?_⟩
  · rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
    have hyc := hy.1
    have hi : ‖y i‖ ^ 2 ≤ normSq2 y :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg ‖y j‖)
        (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖y i‖ - 1), norm_nonneg (y i)]
  · have := hq.2
    rw [h, norm_zero] at this
    norm_num at this

end polynomial_complement_exhaustion

theorem polynomial_complement_exhaustion : DerivePolynomialExhaustion := by
  intro hModel n Δ
  have hg : Continuous fun ξ : Hyperbolic2.ComplexVec n => MvPolynomial.eval ξ Δ :=
    MvPolynomial.continuous_eval Δ
  have hgA : ∀ q : Hyperbolic2.ComplexVec n, MvPolynomial.eval q Δ ≠ 0 →
      AnalyticAt ℂ (fun ξ : Hyperbolic2.ComplexVec n => MvPolynomial.eval ξ Δ) q :=
    fun q _ => AnalyticOnNhd.eval_mvPolynomial Δ q (Set.mem_univ q)
  refine ⟨polynomial_complement_exhaustion.B (fun ξ => MvPolynomial.eval ξ Δ), ?_, ?_, fun k =>
    ⟨polynomial_complement_exhaustion.pseudoconvex_sublevel hModel.leviForm2 hg hgA k, polynomial_complement_exhaustion.closure_compact_subset_nonvanishing hg k⟩⟩
  · intro a b hab q hq
    refine ⟨hq.1, lt_of_lt_of_le hq.2 ?_⟩
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  · ext ξ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      exact hk.1
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_gt (Hyperbolic2.normSq2 ξ + ‖(MvPolynomial.eval ξ Δ)⁻¹‖ ^ 2)
      exact ⟨k, h, by linarith [polynomial_complement_exhaustion.sum_norm_sq_nonneg14 ξ]⟩

end ArithmeticCore.MilnorWood2.TensorValuationExtension
