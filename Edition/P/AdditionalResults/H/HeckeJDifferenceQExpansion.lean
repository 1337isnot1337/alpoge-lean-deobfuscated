/- Reading edition
Shows that for nonsquare m the product of differences j(τ) − j(x·τ) over Hecke
representatives has a q-expansion with unit-norm leading coefficient, using holomorphic
auxiliary functions in the disc variable.
-/

module

public import P.AdditionalResults.H.HeckeRepresentativeMembership
public import P.AdditionalResults.I.IntegralJInvariantQExpansion
public import P.AdditionalResults.M.ModularPolynomialBasicProperties
public import P.AdditionalResults.B.BoundedPoleQExpansionPredicates
public import P.AdditionalResults.T.TranslationInvariantQExpansionDescent
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Function.Periodic Metric

open scoped MatrixGroups Real Nat

noncomputable section

namespace ModularInvariant

private lemma exists_q_mul_j_holomorphic : ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball 0 1) ∧ J 0 = 1 ∧
    ∀ τ : ℍ, qParam 1 τ * jInvariant τ = J (qParam 1 τ) := by
  obtain ⟨c, hc0, -, hc⟩ := exists_integral_q_times_j_expansion
  set p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (c n : ℂ) with hp
  have hr : 1 ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hrPos : (0 : ℝ) < r := by positivity
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = -Real.log r / (2 * π) := ⟨_, rfl⟩
    have hy0 : 0 < y := hy ▸ div_pos (neg_pos.2 (Real.log_neg hrPos hr1)) (by positivity)
    let τ : ℍ := ⟨(y : ℂ) * Complex.I, by rw [Complex.mul_I_im, Complex.ofReal_re]; exact hy0⟩
    have hq : ‖qParam 1 (τ : ℂ)‖ = r := by
      have hTauIm : (τ : ℂ).im = y := by
        change ((y : ℂ) * Complex.I).im = y
        rw [Complex.mul_I_im, Complex.ofReal_re]
      rw [norm_qParam, hTauIm, hy]
      have : -2 * π * (-Real.log r / (2 * π)) / 1 = Real.log r := by
        field_simp
      rw [this, Real.exp_log hrPos]
    refine p.le_radius_of_tendsto (l := 0) ?_
    simpa [p, norm_mul, norm_pow, hq] using (hc τ).summable.tendsto_atTop_zero.norm
  have hsum : ∀ z, p.sum z = ∑' n, (c n : ℂ) * z ^ n := fun z ↦ by
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  refine ⟨p.sum, ?_, ?_, fun τ ↦ ?_⟩
  · have hball : ball (0 : ℂ) 1 = eball 0 1 := by
      simpa using (Metric.eball_coe (x := (0 : ℂ)) (ε := 1)).symm
    rw [hball]
    exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).differentiableOn.mono
      (eball_subset_eball hr)
  · change FormalMultilinearSeries.ofScalarsSum _ 0 = 1
    simp [hc0]
  · rw [hsum, (hc τ).tsum_eq]

private def rootOfUnityFactor (x : ℕ × ℕ × ℕ) : ℂ :=
  Complex.exp (((2 * π * x.2.1 / x.2.2 : ℝ) : ℂ) * Complex.I)

private lemma norm_rootOfUnityFactor (x : ℕ × ℕ × ℕ) : ‖rootOfUnityFactor x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private def maxDegree (m : ℕ) (x : ℕ × ℕ × ℕ) : ℕ := max m (x.1 ^ 2)

private def auxDifference (J : ℂ → ℂ) (m : ℕ) (x : ℕ × ℕ × ℕ) (t : ℂ) : ℂ :=
  t ^ (maxDegree m x - m) * J (t ^ m) -
    (rootOfUnityFactor x)⁻¹ * t ^ (maxDegree m x - x.1 ^ 2) * J (rootOfUnityFactor x * t ^ (x.1 ^ 2))

private lemma qParam_one_eq_pow {m : ℕ} (hm : 0 < m) (τ : ℍ) :
    qParam 1 (τ : ℂ) = qParam m τ ^ m := by
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

private lemma qParam_heckeAct_eq {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ heckeReps m) (τ : ℍ) :
    qParam 1 (heckeAct x τ : ℂ) = rootOfUnityFactor x * qParam m τ ^ (x.1 ^ 2) := by
  obtain ⟨hDet34, hm0, -⟩ := mem_heckeReps_iff.1 hx
  have ha : (x.1 : ℂ) ≠ 0 := by
    rintro h
    exact hm0 (by rw [← hDet34, Nat.cast_eq_zero.1 h, zero_mul])
  have hd : (x.2.2 : ℂ) ≠ 0 := by
    rintro h
    exact hm0 (by rw [← hDet34, Nat.cast_eq_zero.1 h, mul_zero])
  rw [coe_heckeAct hx, rootOfUnityFactor, qParam, qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [← hDet34]
  push_cast
  field_simp
  ring

private lemma auxDiff_qParam_eq {J : ℂ → ℂ} (hIndexJ : ∀ τ : ℍ, qParam 1 τ * jInvariant τ = J (qParam 1 τ))
    {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ × ℕ} (hx : x ∈ heckeReps m) (τ : ℍ) :
    auxDifference J m x (qParam m τ) =
      qParam m τ ^ maxDegree m x * (jInvariant τ - jInvariant (heckeAct x τ)) := by
  have hw : rootOfUnityFactor x ≠ 0 := Complex.exp_ne_zero _
  have h1 : qParam m τ ^ (maxDegree m x - m) * qParam m τ ^ m = qParam m τ ^ maxDegree m x :=
    pow_sub_mul_pow _ (le_max_left _ _)
  have h2 : qParam m τ ^ (maxDegree m x - x.1 ^ 2) * qParam m τ ^ (x.1 ^ 2) =
      qParam m τ ^ maxDegree m x :=
    pow_sub_mul_pow _ (le_max_right _ _)
  rw [auxDifference, ← qParam_one_eq_pow hm τ, ← qParam_heckeAct_eq hx τ, ← hIndexJ τ,
    ← hIndexJ (heckeAct x τ), qParam_one_eq_pow hm τ, qParam_heckeAct_eq hx τ]
  calc _ = (qParam m τ ^ (maxDegree m x - m) * qParam m τ ^ m) * jInvariant τ -
        ((rootOfUnityFactor x)⁻¹ * rootOfUnityFactor x) *
          (qParam m τ ^ (maxDegree m x - x.1 ^ 2) * qParam m τ ^ (x.1 ^ 2)) *
            jInvariant (heckeAct x τ) := by ring
    _ = _ := by rw [h1, h2, inv_mul_cancel₀ hw]; ring

private lemma auxDiff_differentiableOn {J : ℂ → ℂ} (hIndexJ : DifferentiableOn ℂ J (ball 0 1))
    {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ × ℕ} (hx : x ∈ heckeReps m) :
    DifferentiableOn ℂ (auxDifference J m x) (ball 0 1) := by
  obtain ⟨hDet34, hm0, -⟩ := mem_heckeReps_iff.1 hx
  have ha : x.1 ^ 2 ≠ 0 := pow_ne_zero _ fun h ↦ hm0 (by rw [← hDet34, h, zero_mul])
  have h1 : Set.MapsTo (fun t : ℂ ↦ t ^ m) (ball 0 1) (ball 0 1) := fun t ht ↦ by
    simp only [mem_ball, dist_zero_right, norm_pow] at ht ⊢
    exact pow_lt_one₀ (norm_nonneg _) ht hm.ne'
  have h2 : Set.MapsTo (fun t : ℂ ↦ rootOfUnityFactor x * t ^ (x.1 ^ 2)) (ball 0 1) (ball 0 1) :=
    fun t ht ↦ by
      simp only [mem_ball, dist_zero_right, norm_mul, norm_pow, norm_rootOfUnityFactor, one_mul] at ht ⊢
      exact pow_lt_one₀ (norm_nonneg _) ht ha
  have hp : ∀ n : ℕ, DifferentiableOn ℂ (fun t : ℂ ↦ t ^ n) (ball 0 1) := fun n ↦
    (differentiable_pow n).differentiableOn
  exact ((hp _).mul (hIndexJ.comp (hp m) h1)).sub
    (((differentiableOn_const _).mul (hp _)).mul
      (hIndexJ.comp ((differentiableOn_const _).mul (hp _)) h2))

private lemma norm_auxDiff_zero_of_not_square {J : ℂ → ℂ} (hJZero4 : J 0 = 1) {m : ℕ} (hsq : ¬IsSquare m)
    {x : ℕ × ℕ × ℕ} (hx : x ∈ heckeReps m) : ‖auxDifference J m x 0‖ = 1 := by
  obtain ⟨hDet34, hm0, -⟩ := mem_heckeReps_iff.1 hx
  have ha : x.1 ^ 2 ≠ 0 := pow_ne_zero _ fun h ↦ hm0 (by rw [← hDet34, h, zero_mul])
  have hNonzero : x.1 ^ 2 ≠ m := fun h ↦ hsq ⟨x.1, by rw [← h, sq]⟩
  rcases lt_or_gt_of_ne hNonzero with h | h
  · have he : maxDegree m x = m := max_eq_left h.le
    simp [auxDifference, he, hJZero4, zero_pow (Nat.sub_ne_zero_of_lt h), zero_pow ha, zero_pow hm0]
  · have he : maxDegree m x = x.1 ^ 2 := max_eq_right h.le
    simp [auxDifference, he, hJZero4, zero_pow (Nat.sub_ne_zero_of_lt h), zero_pow ha, zero_pow hm0,
      norm_rootOfUnityFactor]

private lemma dvd_sum_maxExponent (m : ℕ) : m ∣ ∑ x ∈ heckeReps m, maxDegree m x := by
  have hdisj : (m.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint
      fun ad ↦ (Finset.range ad.2).image fun b ↦ (ad.1, b, ad.2) := by
    intro ad _ hIndexMem _ hNonzero
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b', -, h⟩ := Finset.mem_image.1 hx'
    simp only [Prod.mk.injEq] at h
    exact hNonzero (Prod.ext h.1 h.2.2).symm
  rw [heckeReps, Finset.sum_biUnion hdisj]
  refine Finset.dvd_sum fun ad hDet34 ↦ ?_
  rw [Finset.sum_image fun b _ c _ h ↦ by simpa using h]
  simp only [maxDegree, Finset.sum_const, Finset.card_range, smul_eq_mul]
  obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 hDet34
  rcases le_total m (ad.1 ^ 2) with h | h
  · rw [max_eq_right h]
    exact ⟨ad.1, by rw [← hmul]; ring⟩
  · rw [max_eq_left h]
    exact dvd_mul_left _ _

theorem exists_qExpansion_prod_j_diff {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    ∃ a : ℕ, ∃ c : ℕ → ℂ, ‖c 0‖ = 1 ∧ HasQExpansionWithPole 1 a c
      fun τ ↦ ∏ x ∈ heckeReps m, (jInvariant τ - jInvariant (heckeAct x τ)) := by
  obtain ⟨J, hJDiff, hJZero4, hIndexJ⟩ := exists_q_mul_j_holomorphic
  have : NeZero m := ⟨hm.ne'⟩
  set f : ℍ → ℂ := fun τ ↦ ∏ x ∈ heckeReps m, (jInvariant τ - jInvariant (heckeAct x τ))
    with hf
  let G : ℂ → ℂ := fun t ↦ ∏ x ∈ heckeReps m, auxDifference J m x t
  let E := ∑ x ∈ heckeReps m, maxDegree m x
  have hGDiff : DifferentiableOn ℂ G (ball 0 1) :=
    DifferentiableOn.fun_finsetProd fun x hx ↦ auxDiff_differentiableOn hJDiff hm hx
  have hGf : ∀ τ : ℍ, G (qParam m τ) = qParam m τ ^ E * f τ := by
    intro τ
    simp only [G, f, E, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x hx ↦ auxDiff_qParam_eq hIndexJ hm hx τ
  let e : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n G 0
  have hEtaProp : HasQExpansionWithPole m E e f := by
    intro τ
    have hT : qParam m τ ∈ ball (0 : ℂ) 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one m τ
    rw [← hGf]
    convert Complex.hasSum_taylorSeries_on_ball hGDiff hT using 1
    ext n
    simp only [e, sub_zero, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hper : ∀ τ, f (ModularGroup.T • τ) = f τ := by
    have h : ∀ σ, f σ = (modularPoly m σ).eval (jInvariant σ) := fun σ ↦ by
      simp [f, modularPoly, Polynomial.eval_prod]
    intro τ
    rw [h, h, modularPoly_smul_invariant, jInvariant_smul]
  have hE : E % m = 0 := Nat.mod_eq_zero_of_dvd (dvd_sum_maxExponent m)
  refine ⟨E / m, fun n ↦ e (m * n + E % m), ?_, hEtaProp.level_one_of_translation_invariant2 hm hper⟩
  simp only [hE, mul_zero, add_zero, e, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_zero, G, norm_prod]
  exact Finset.prod_eq_one fun x hx ↦ norm_auxDiff_zero_of_not_square hJZero4 hsq hx

end ModularInvariant
