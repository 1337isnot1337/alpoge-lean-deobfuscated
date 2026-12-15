/- Reading edition
Combines sequential continuity and vanishing of the projective form on proportional
vectors with disjoint expanding discs to establish a cone derivative bound.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.H.HolomorphicSubsequenceCompactnessPart2
import P.Hyperbolicity.H.HolomorphicDiscExponentialNormalization
import P.Hyperbolicity.R.RescaledDiscNormalization
import P.Hyperbolicity.E.EntireCurveExhaustion

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2

private lemma projective_form_smul_add_radial (hG : GramExistenceAndDeterminantChange) {N : ℕ} {y : ComplexVec N} (hy : y ≠ 0) (V : ComplexVec N) {c : ℂ}
    (hc : c ≠ 0) (a : ℂ) : projectiveMetricSq (c • y) (c • V + a • y) = projectiveMetricSq y V :=
  (((hG N 0).2 y hy).2 V).2.2.2 c a hc

private lemma coord_norm_sq_le_sq_norm2 {N : ℕ} (v : ComplexVec N) (i : Fin N) : ‖v i‖ ^ 2 ≤ normSq2 v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private lemma norm_le_sqrt_of_sq_norm_le {N : ℕ} {v : ComplexVec N} {b : ℝ} (h : normSq2 v ≤ b) : ‖v‖ ≤ Real.sqrt b :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt ((coord_norm_sq_le_sq_norm2 v i).trans h))

private lemma sq_norm_smul {N : ℕ} (c : ℂ) (v : ComplexVec N) : normSq2 (c • v) = ‖c‖ ^ 2 * normSq2 v := by
  simp [normSq2, Finset.mul_sum, mul_pow]

private lemma continuous_sq_norm {N : ℕ} : Continuous (normSq2 : ComplexVec N → ℝ) := by
  unfold normSq2; fun_prop

private lemma sq_norm_zero2 {N : ℕ} : normSq2 (0 : ComplexVec N) = 0 := by simp [normSq2]

private lemma sq_norm_pos_of_ne_zero {N : ℕ} {v : ComplexVec N} (hWitness : v ≠ 0) : 0 < normSq2 v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hWitness (funext h)
  exact (by positivity : 0 < ‖v i‖ ^ 2).trans_le (coord_norm_sq_le_sq_norm2 v i)

private lemma tendsto_projective_form {N : ℕ} {y V : ComplexVec N} (hy : y ≠ 0) {ySeq vSeq : ℕ → ComplexVec N}
    (h1 : Tendsto ySeq atTop (𝓝 y)) (h2 : Tendsto vSeq atTop (𝓝 V)) :
    Tendsto (fun k => projectiveMetricSq (ySeq k) (vSeq k)) atTop (𝓝 (projectiveMetricSq y V)) := by
  have hNormSqPowNe : normSq2 y ^ 2 ≠ 0 := (pow_pos (sq_norm_pos_of_ne_zero hy) 2).ne'
  have hn : Continuous (normSq2 : ComplexVec N → ℝ) := continuous_sq_norm
  have hPairingCont : Continuous (fun p : ComplexVec N × ComplexVec N => star p.1 ⬝ᵥ p.2) :=
    (continuous_fst.star).dotProduct continuous_snd
  have hnum : Continuous (fun p : ComplexVec N × ComplexVec N => normSq2 p.1 * normSq2 p.2 - ‖star p.1 ⬝ᵥ p.2‖ ^ 2) :=
    ((hn.comp continuous_fst).mul (hn.comp continuous_snd)).sub ((continuous_norm.comp hPairingCont).pow 2)
  have hden : Continuous (fun p : ComplexVec N × ComplexVec N => normSq2 p.1 ^ 2) := (hn.comp continuous_fst).pow 2
  have hd : ContinuousAt (fun p : ComplexVec N × ComplexVec N => projectiveMetricSq p.1 p.2) (y, V) :=
    hnum.continuousAt.div hden.continuousAt hNormSqPowNe
  have h3 : Tendsto (fun k => (ySeq k, vSeq k)) atTop (𝓝 (y, V)) := Filter.Tendsto.prodMk_nhds h1 h2
  have h4 := Filter.Tendsto.comp (ContinuousAt.tendsto hd) h3
  exact h4

private lemma projective_form_eq_zero_of_cross_mul {N : ℕ} (hG : GramExistenceAndDeterminantChange) {y V : ComplexVec N} (hy : y ≠ 0)
    (h : ∀ i j, V i * y j = V j * y i) : projectiveMetricSq y V = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h'; push Not at h'; exact hy (funext h')
  have hV : V = (V i / y i) • y := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h j i
  have h1 := projective_form_smul_add_radial hG hy 0 one_ne_zero (V i / y i)
  simp only [one_smul, smul_zero, zero_add] at h1
  rw [hV, h1]
  simp [projectiveMetricSq, dotProduct, normSq2]

private lemma exists_disjoint_expanding_balls : ∃ center4 : ℕ → ℂ, ∀ m m' : ℕ, ∀ z,
    z ∈ ball (center4 m) ((m : ℝ) + 1) → z ∈ ball (center4 m') ((m' : ℝ) + 1) → m = m' := by
  refine ⟨fun m => ((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ), ?_⟩
  have key : ∀ m m' : ℕ, m < m' → ∀ z, z ∈ ball (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m : ℝ) + 1) →
      z ∉ ball (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) ((m' : ℝ) + 1) := by
    intro m m' hmm z h1 h2
    rw [mem_ball] at h1 h2
    have h3 := dist_triangle_left (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)) (((4 * ((m' : ℝ) + 1) ^ 2 : ℝ) : ℂ)) z
    rw [dist_eq_norm (((4 * ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ)), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h3
    have hm : ((m : ℝ) + 1) ≤ (m' : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hmm
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_of_nonpos (by nlinarith)] at h3
    nlinarith
  intro m m' z h1 h2
  rcases lt_trichotomy m m' with h | h | h
  · exact absurd h2 (key m m' h z h1)
  · exact h
  · exact absurd h1 (key m' m h z h2)

theorem punctured_cone_derivative_bound : BrodyStep := by
  intro hL hH hG hBallMem5 N S hS hCond
  obtain ⟨hS0, hSc, hInvNonneg⟩ := hS
  by_contra hcon
  push Not at hcon
  have hExistsG : ∀ k : ℕ, ∃ g : ℂ → ComplexVec N, DifferentiableOn ℂ g (ball 0 ((k : ℝ) + 1)) ∧
      (∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), g z ∈ S) ∧ projectiveMetricSq (g 0) (deriv g 0) = 1 ∧
      ∀ z ∈ ball (0 : ℂ) ((k : ℝ) + 1), projectiveMetricSq (g z) (deriv g z) ≤ 16 := by
    intro k
    obtain ⟨X, hX, hXBound, hXDeriv⟩ := hcon (64 * ((k : ℝ) + 1) ^ 2)
    exact RescaledDiscNormalization.exists_normalized_rescaled_disc hS0 hX hXBound (by positivity) hXDeriv.le
  choose g hgd hMapsTo20 hg0 hGCondition using hExistsG
  have hN : (1 : ℝ) ≤ N := by
    have h0 : g 0 0 ≠ 0 := fun h => hS0 (h ▸ hMapsTo20 0 0 (mem_ball_self (by positivity)))
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN; exact absurd (Subsingleton.elim _ _) h0
    · exact_mod_cast hN
  have hlift : ∀ m k : ℕ, m < k → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 ((m : ℝ) + 1)) ∧
      (h 0).im = 0 ∧ ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
        Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ normSq2 (exp (h z) • g k z) ∧
        normSq2 (exp (h z) • g k z) ≤ N := by
    intro m k hmLtK
    have : (m : ℝ) + 1 < (k : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hmLtK
    exact HolomorphicDiscNormalization.exists_holomorphic_exp_rescaling hL hG hBallMem5 hS0 (by positivity) this (by norm_num)
      (hgd k) (hMapsTo20 k) (hGCondition k)
  choose! h hDiff25 hImZero3 hBounds28 using hlift
  set G : ℕ → ℕ → ℂ → ComplexVec N := fun m k z => exp (h m k z) • g k z with hGEq2
  set ψ : ℕ → ℕ → ℂ → ℂ := fun m k z => h (m + 1) k z - h m k z with hPsiEq
  have hGSucc : ∀ m k z, G (m + 1) k z = exp (ψ m k z) • G m k z := by
    intro m k z
    simp only [hGEq2, hPsiEq, smul_smul, ← Complex.exp_add, sub_add_cancel]
  have hGDiff : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (G m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k hmLtK
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ hmLtK.le))
    exact (hDiff25 m k hmLtK).cexp.smul ((hgd k).mono hsub)
  have hGMapsS : ∀ m k : ℕ, m < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), G m k z ∈ S := by
    intro m k hmLtK z hz
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 ((k : ℝ) + 1) :=
      ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ hmLtK.le))
    exact hInvNonneg _ (hMapsTo20 k z (hsub hz)) _ (Complex.exp_ne_zero _)
  have hPsiDiff : ∀ m k : ℕ, m + 1 < k → DifferentiableOn ℂ (ψ m k) (ball 0 ((m : ℝ) + 1)) := by
    intro m k hmLtK
    have hsub : ball (0 : ℂ) ((m : ℝ) + 1) ⊆ ball 0 (((m + 1 : ℕ) : ℝ) + 1) :=
      ball_subset_ball (by push_cast; linarith)
    exact ((hDiff25 (m + 1) k hmLtK).mono hsub).sub (hDiff25 m k (by omega))
  set A : ℕ → ℝ := fun m => Real.log N + 17 * ((m : ℝ) + 2) ^ 2 + 1 with hADef
  have hLogNNonneg : 0 ≤ Real.log N := Real.log_nonneg hN
  have hAPos : ∀ m, 0 < A m := fun m => by simp only [hADef]; positivity
  have hRePsiBound : ∀ m k : ℕ, m + 1 < k → ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), |(ψ m k z).re| ≤ A m := by
    intro m k hmLtK z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    obtain ⟨l1, u1⟩ := hBounds28 m k (by omega) z hz
    obtain ⟨hBoundLeft, hBoundRight⟩ := hBounds28 (m + 1) k hmLtK z hz'
    change _ ≤ normSq2 (G m k z) at l1
    change normSq2 (G m k z) ≤ _ at u1
    change _ ≤ normSq2 (G (m + 1) k z) at hBoundLeft
    change normSq2 (G (m + 1) k z) ≤ _ at hBoundRight
    set x := (ψ m k z).re
    have hrel : normSq2 (G (m + 1) k z) = Real.exp (2 * x) * normSq2 (G m k z) := by
      rw [hGSucc, sq_norm_smul, Complex.norm_exp, sq, ← Real.exp_add, two_mul]
    set a := normSq2 (G m k z)
    have hNPos : (0 : ℝ) < N := by linarith
    have hN' : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log hNPos).symm
    push_cast at hBoundLeft
    have up : Real.exp (2 * x + (-(16 + 1) * ((m : ℝ) + 1) ^ 2)) ≤ Real.exp (Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (2 * x) * Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ Real.exp (2 * x) * a :=
            mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le
        _ ≤ N := hrel ▸ hBoundRight
    have lo : Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x + Real.log N) := by
      rw [Real.exp_add, ← hN']
      calc Real.exp (-(16 + 1) * ((m : ℝ) + 1 + 1) ^ 2) ≤ Real.exp (2 * x) * a := hrel ▸ hBoundLeft
        _ ≤ Real.exp (2 * x) * N := mul_le_mul_of_nonneg_left u1 (Real.exp_pos _).le
    rw [Real.exp_le_exp] at up lo
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [abs_le]; simp only [hADef]; constructor <;> nlinarith
  obtain ⟨center4, hdisj⟩ := exists_disjoint_expanding_balls
  obtain ⟨idx, hidx⟩ : ∃ idx : ℂ → ℕ, ∀ m : ℕ, ∀ z ∈ ball (center4 m) ((m : ℝ) + 1), idx z = m := by
    classical
    refine ⟨fun z => if hz : ∃ m : ℕ, z ∈ ball (center4 m) ((m : ℝ) + 1) then hz.choose else 0, ?_⟩
    intro m z hz
    have hex : ∃ m : ℕ, z ∈ ball (center4 m) ((m : ℝ) + 1) := ⟨m, hz⟩
    simp only [hex, dite_true]
    exact hdisj _ _ _ hex.choose_spec hz
  set Ω : Set ℂ := ⋃ m : ℕ, ball (center4 m) ((m : ℝ) + 1) with hOmegaDef
  have hOmegaOpen : IsOpen Ω := isOpen_iUnion fun _ => isOpen_ball
  have hTranslateMem : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), z + center4 m ∈ ball (center4 m) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]; rwa [mem_ball_zero_iff] at hz
  have hshift : ∀ m : ℕ, ∀ z ∈ ball (center4 m) ((m : ℝ) + 1), z - center4 m ∈ ball (0 : ℂ) ((m : ℝ) + 1) := by
    intro m z hz
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact hz
  set H : ℕ → ℂ → ComplexVec N := fun k z => G (idx z) k (z - center4 (idx z)) with hHDef
  have hHEqG : ∀ m k, ∀ z ∈ ball (center4 m) ((m : ℝ) + 1), H k z = G m k (z - center4 m) := by
    intro m k z hz; simp only [hHDef, hidx m z hz]
  have hLocalCover : ∀ y ∈ Ω, ∃ m : ℕ, ∃ s > 0, ∃ r < (m : ℝ) + 1, ball y s ⊆ ball (center4 m) ((m : ℝ) + 1) ∧
      ∀ z ∈ ball y s, ‖z - center4 m‖ ≤ r := by
    intro y hy
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    have hd := mem_ball.1 hm
    refine ⟨m, ((m : ℝ) + 1 - dist y (center4 m)) / 2, by linarith, dist y (center4 m) + ((m : ℝ) + 1 - dist y (center4 m)) / 2,
      by linarith, ball_subset_ball' (by linarith), fun z hz => ?_⟩
    rw [← dist_eq_norm]
    linarith [dist_triangle z y (center4 m), mem_ball.1 hz]
  have hHDiff : ∀ m k : ℕ, m < k → DifferentiableOn ℂ (H k) (ball (center4 m) ((m : ℝ) + 1)) := by
    intro m k hmLtK
    refine DifferentiableOn.congr ?_ (fun z hz => hHEqG m k z hz)
    exact (hGDiff m k hmLtK).comp (differentiableOn_id.sub_const _) (fun z hz => hshift m z hz)
  obtain ⟨limitFun, σ1, hσ1, hLimitH, hTendsto⟩ := HolomorphicSubsequenceCompactness2.exists_holomorphic_subseq_vector hH hOmegaOpen H (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, -⟩ := hLocalCover y hy
    refine ⟨s, hs, Real.sqrt N, ?_⟩
    filter_upwards [eventually_gt_atTop m] with k hk
    refine ⟨(hHDiff m k hk).mono hsub, fun z hz => ?_⟩
    rw [hHEqG m k z (hsub hz)]
    exact norm_le_sqrt_of_sq_norm_le (hBounds28 m k hk _ (hshift m z (hsub hz))).2)
  set Ψ : ℕ → ℂ → ℂ := fun k z => ψ (idx z) (σ1 k) (z - center4 (idx z)) with hPsiDef2
  have hPsiEq2 : ∀ m k, ∀ z ∈ ball (center4 m) ((m : ℝ) + 1), Ψ k z = ψ m (σ1 k) (z - center4 m) := by
    intro m k z hz; simp only [hPsiDef2, hidx m z hz]
  obtain ⟨psiLimit, σ2, hσ2, hLimitPsi, hPsiConvergence⟩ := HolomorphicSubsequenceCompactness2.exists_holomorphic_subseq_scalar hH hOmegaOpen Ψ (by
    intro y hy
    obtain ⟨m, s, hs, r, hr, hsub, hnorm⟩ := hLocalCover y hy
    have hR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hrR : 0 < (m : ℝ) + 1 - r := by linarith
    refine ⟨s, hs, 2 * A m * ((m : ℝ) + 1) / ((m : ℝ) + 1 - r) + A m * (2 * ((m : ℝ) + 1)) / ((m : ℝ) + 1 - r),
      ?_⟩
    filter_upwards [(hσ1.tendsto_atTop).eventually (eventually_gt_atTop (m + 1))] with k hk
    have hdm : DifferentiableOn ℂ (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) := hPsiDiff m (σ1 k) hk
    refine ⟨DifferentiableOn.congr (hdm.comp (differentiableOn_id.sub_const _)
      (fun z hz => hshift m z (hsub hz))) (fun z hz => hPsiEq2 m k z (hsub hz)), fun z hz => ?_⟩
    rw [hPsiEq2 m k z (hsub hz)]
    set w := z - center4 m
    have hw : w ∈ ball (0 : ℂ) ((m : ℝ) + 1) := hshift m z (hsub hz)
    have hwr : ‖w‖ ≤ r := hnorm z hz
    have hmaps : MapsTo (ψ m (σ1 k)) (ball 0 ((m : ℝ) + 1)) {z | z.re ≤ A m} :=
      fun x hx => (abs_le.1 (hRePsiBound m (σ1 k) hk x hx)).2
    have hBC := Complex.borelCaratheodory (hAPos m) hdm hmaps hR hw
    have hPsiZeroLe : ‖ψ m (σ1 k) 0‖ ≤ A m := by
      have hPsiZeroIm : (ψ m (σ1 k) 0).im = 0 := by
        simp only [hPsiEq, Complex.sub_im, hImZero3 (m + 1) (σ1 k) hk, hImZero3 m (σ1 k) (by omega), sub_zero]
      rw [← Complex.re_add_im (ψ m (σ1 k) 0), hPsiZeroIm]
      simpa using hRePsiBound m (σ1 k) hk 0 (mem_ball_self hR)
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
    have hAmPos := hAPos m
    calc ‖ψ m (σ1 k) w‖ ≤ 2 * A m * ‖w‖ / ((m : ℝ) + 1 - ‖w‖) + ‖ψ m (σ1 k) 0‖ * ((m : ℝ) + 1 + ‖w‖) /
          ((m : ℝ) + 1 - ‖w‖) := hBC
      _ ≤ _ := by gcongr <;> linarith)
  set σ : ℕ → ℕ := fun k => σ1 (σ2 k) with hSigmaDef
  have hσ : StrictMono σ := hσ1.comp hσ2
  have hHLocallyUniform : TendstoLocallyUniformlyOn (fun k => H (σ k)) limitFun atTop Ω := fun u hu x hx => by
    obtain ⟨t, ht, hEventuallyEq12⟩ := hTendsto u hu x hx
    exact ⟨t, ht, hσ2.tendsto_atTop.eventually hEventuallyEq12⟩
  set L : ℕ → ℂ → ComplexVec N := fun m z => limitFun (z + center4 m) with hLDef
  set Φ : ℕ → ℂ → ℂ := fun m z => psiLimit (z + center4 m) with hPhiDef
  have hOnBall : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => G m (σ k) z) atTop (𝓝 (L m z)) := by
    intro m z hz
    have := hHLocallyUniform.tendsto_at (mem_iUnion.2 ⟨m, hTranslateMem m z hz⟩)
    refine this.congr fun k => ?_
    rw [hHEqG m _ _ (hTranslateMem m z hz), add_sub_cancel_right]
  have hOnBall2 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1),
      Tendsto (fun k => ψ m (σ k) z) atTop (𝓝 (Φ m z)) := by
    intro m z hz
    have := hPsiConvergence.tendsto_at (mem_iUnion.2 ⟨m, hTranslateMem m z hz⟩)
    refine this.congr fun k => ?_
    rw [hPsiEq2 m _ _ (hTranslateMem m z hz), add_sub_cancel_right]
  have hLDiff : ∀ m : ℕ, DifferentiableOn ℂ (L m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    hLimitH.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, hTranslateMem m z hz⟩)
  have hPhiDiff : ∀ m : ℕ, DifferentiableOn ℂ (Φ m) (ball 0 ((m : ℝ) + 1)) := fun m =>
    hLimitPsi.comp (differentiableOn_id.add_const _) (fun z hz => mem_iUnion.2 ⟨m, hTranslateMem m z hz⟩)
  have hLNeZero : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ≠ 0 := by
    intro m z hz h0
    have hlim := (continuous_sq_norm.tendsto _).comp (hOnBall m z hz)
    have hExpLeNormSq : Real.exp (-(16 + 1) * ((m : ℝ) + 1) ^ 2) ≤ normSq2 (L m z) :=
      ge_of_tendsto hlim ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => (hBounds28 m (σ k) hk z hz).1)
    rw [h0, sq_norm_zero2] at hExpLeNormSq
    exact absurd hExpLeNormSq (not_le.2 (Real.exp_pos _))
  have hBallMem5 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L m z ∈ S := by
    intro m z hz
    have hmem : L m z ∈ insert 0 S := hSc.mem_of_tendsto (hOnBall m z hz)
      ((hσ.tendsto_atTop.eventually (eventually_gt_atTop m)).mono
        fun k hk => Set.mem_insert_of_mem _ (hGMapsS m (σ k) hk z hz))
    exact (Set.mem_insert_iff.1 hmem).resolve_left (hLNeZero m z hz)
  have hrel : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) ((m : ℝ) + 1), L (m + 1) z = exp (Φ m z) • L m z := by
    intro m z hz
    have hz' : z ∈ ball (0 : ℂ) (((m + 1 : ℕ) : ℝ) + 1) := ball_subset_ball (by push_cast; linarith) hz
    refine tendsto_nhds_unique (hOnBall (m + 1) z hz') ?_
    simp only [hGSucc]
    exact ((Complex.continuous_exp.tendsto _).comp (hOnBall2 m z hz)).smul (hOnBall m z hz)
  obtain ⟨f, hfd, hfBound, c, a, hc, hfEq, hfd0⟩ :=
    EntireCurveExhaustion.exists_entire_curve_in_cone (fun y hy c hc => hInvNonneg y hy c hc) L Φ hLDiff hBallMem5 hPhiDiff hrel
  have hZeroMem : (0 : ℂ) ∈ ball (0 : ℂ) (((0 : ℕ) : ℝ) + 1) := mem_ball_self (by norm_num)
  have hAtZero := hLNeZero 0 0 hZeroMem
  have hNormalized : projectiveMetricSq (L 0 0) (deriv (L 0) 0) = 1 := by
    have hU : ball (center4 0) (((0 : ℕ) : ℝ) + 1) ⊆ Ω := subset_iUnion (fun m : ℕ => ball (center4 m) ((m : ℝ) + 1)) 0
    have hderiv := ((hHLocallyUniform.mono hU).deriv ((hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)).mono
      fun k hk => hHDiff 0 (σ k) hk) isOpen_ball).tendsto_at (hTranslateMem 0 0 hZeroMem)
    have hDerivEq : deriv (L 0) 0 = deriv limitFun (0 + center4 0) := by
      simp only [hLDef]; exact deriv_comp_add_const _ _ _
    rw [hDerivEq]
    refine tendsto_nhds_unique (tendsto_projective_form hAtZero (hOnBall 0 0 hZeroMem) hderiv) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k hk
    have hEventuallyEq12 : H (σ k) =ᶠ[𝓝 (0 + center4 0)] fun z => G 0 (σ k) (z - center4 0) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (hTranslateMem 0 0 hZeroMem)) fun z hz => hHEqG 0 _ z hz
    simp only [Function.comp_apply]
    rw [hEventuallyEq12.deriv_eq, deriv_comp_sub_const, zero_add, sub_self]
    have hDiffHZero : DifferentiableAt ℂ (h 0 (σ k)) 0 :=
      (hDiff25 0 (σ k) hk).differentiableAt (isOpen_ball.mem_nhds hZeroMem)
    have hgDiffAt : DifferentiableAt ℂ (g (σ k)) 0 :=
      (hgd (σ k)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    have hD : HasDerivAt (fun z => exp (h 0 (σ k) z) • g (σ k) z) _ 0 :=
      hDiffHZero.hasDerivAt.cexp.smul hgDiffAt.hasDerivAt
    simp only [hGEq2]
    rw [hD.deriv, projective_form_smul_add_radial hG (fun h0 => hS0 (h0 ▸ hMapsTo20 (σ k) 0 (mem_ball_self (by positivity))))
      _ (Complex.exp_ne_zero _), hg0]
  have hfZeroNe : f 0 ≠ 0 := fun h0 => hS0 (h0 ▸ hfBound 0)
  have hDerivSymm : ∀ i j, deriv f 0 i * f 0 j = deriv f 0 j * f 0 i := by
    intro i j
    have hD := (hfd 0).hasDerivAt
    have hi := (hasDerivAt_pi.1 hD i).mul_const (f 0 j)
    have hj := (hasDerivAt_pi.1 hD j).mul_const (f 0 i)
    have heq : (fun z => f z i * f 0 j) = fun z => f z j * f 0 i := funext fun z => hCond f hfd hfBound z 0 i j
    rw [heq] at hi
    exact hi.unique hj
  have hKey := projective_form_eq_zero_of_cross_mul hG hfZeroNe hDerivSymm
  rw [hfEq, hfd0, projective_form_smul_add_radial hG hAtZero _ hc, hNormalized] at hKey
  exact one_ne_zero hKey

end ArithmeticCore.Hyperbolic2
