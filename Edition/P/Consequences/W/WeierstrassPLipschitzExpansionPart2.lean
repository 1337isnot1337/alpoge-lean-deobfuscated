/- Reading edition
Establishes summability and the exponential double series expansion of the Weierstrass ℘
function for nonintegral z with 0 ≤ Im z < Im τ.
-/

module
public import P.Consequences.Q.QExpansionOfWeierstrassPPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Complex Real Filter Topology
open scoped MatrixGroups Manifold

private noncomputable def wpFourierTerm (τ : ℍ) (w : ℂ) (hExistsDirection : ℕ × ℕ) : ℂ :=
  ((hExistsDirection.2 + 1 : ℕ) : ℂ) *
    (cexp (2 * π * Complex.I * w) ^ (hExistsDirection.2 + 1) +
      (cexp (2 * π * Complex.I * w))⁻¹ ^ (hExistsDirection.2 + 1) - 2) *
    cexp (2 * π * Complex.I * τ) ^ ((hExistsDirection.1 + 1) * (hExistsDirection.2 + 1))

private noncomputable def lipschitzExpansion (τ : ℍ) (w : ℂ) : ℂ :=
  -(4 * (π : ℂ) ^ 2) * (1 / 12 +
    cexp (2 * π * Complex.I * w) / (1 - cexp (2 * π * Complex.I * w)) ^ 2 +
    ∑' hExistsDirection : ℕ × ℕ, wpFourierTerm τ w hExistsDirection)

private lemma norm_exp_two_pi_I_mul (w : ℂ) :
    ‖cexp (2 * π * Complex.I * w)‖ = Real.exp (-(2 * π * w.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private noncomputable def lipschitzMajorant (τ : ℍ) (hExistsDirection : ℕ × ℕ) : ℝ :=
  Real.exp (-(2 * π * τ.im)) ^ hExistsDirection.1 *
    (4 * ((hExistsDirection.2 + 1 : ℕ) : ℝ) * Real.exp (-(π * τ.im)) ^ (hExistsDirection.2 + 1))

private lemma summable_lipschitz_majorant (τ : ℍ) : Summable (lipschitzMajorant τ) := by
  have hτ := τ.im_pos
  have hr : Real.exp (-(2 * π * τ.im)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_neg_of_pos (mul_pos (mul_pos two_pos pi_pos) hτ))
  have hs : ‖Real.exp (-(π * τ.im))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_neg_of_pos (mul_pos pi_pos hτ))
  have hf := summable_geometric_of_lt_one (Real.exp_pos _).le hr
  have hg :
      Summable (fun k : ℕ => 4 * ((k + 1 : ℕ) : ℝ) * Real.exp (-(π * τ.im)) ^ (k + 1)) := by
    have h :=
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-(π * τ.im)) ^ n) 1).2
        (summable_pow_mul_geometric_of_norm_lt_one 1 hs)
    refine (h.mul_left 4).congr fun k => ?_
    push_cast
    ring
  have h := Summable.mul_of_nonneg hf hg (fun _ => pow_nonneg (Real.exp_pos _).le _)
    (fun _ => by positivity)
  exact h

private lemma norm_wp_fourier_term_le (τ : ℍ) (w : ℂ) (h0 : 0 ≤ w.im) (h1 : w.im ≤ τ.im / 2)
    (hExistsDirection : ℕ × ℕ) : ‖wpFourierTerm τ w hExistsDirection‖ ≤ lipschitzMajorant τ hExistsDirection := by
  obtain ⟨n, k⟩ := hExistsDirection
  have hτ := τ.im_pos
  have hu : ‖cexp (2 * π * Complex.I * w)‖ ≤ 1 := by
    rw [norm_exp_two_pi_I_mul, ← Real.exp_zero]
    exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
  have hui : ‖(cexp (2 * π * Complex.I * w))⁻¹‖ ≤ Real.exp (π * τ.im) := by
    rw [norm_inv, norm_exp_two_pi_I_mul, ← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
  have hE : 1 ≤ Real.exp (π * τ.im) := Real.one_le_exp (mul_pos pi_pos hτ).le
  have hq : ‖cexp (2 * π * Complex.I * τ)‖ = Real.exp (-(2 * π * τ.im)) := by
    rw [norm_exp_two_pi_I_mul, UpperHalfPlane.coe_im]
  have hr0 : 0 ≤ Real.exp (-(2 * π * τ.im)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * π * τ.im)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
  have hmid :
      ‖cexp (2 * π * Complex.I * w) ^ (k + 1) + (cexp (2 * π * Complex.I * w))⁻¹ ^ (k + 1) - 2‖ ≤
        4 * Real.exp (π * τ.im) ^ (k + 1) := by
    have hFirst := pow_le_one₀ (norm_nonneg _) hu (n := k + 1)
    have h2' := pow_le_pow_left₀ (norm_nonneg _) hui (k + 1)
    have hTLe := one_le_pow₀ hE (n := k + 1)
    calc _ ≤ ‖cexp (2 * π * Complex.I * w) ^ (k + 1)‖ +
          ‖(cexp (2 * π * Complex.I * w))⁻¹ ^ (k + 1)‖ + ‖(2 : ℂ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 4 * Real.exp (π * τ.im) ^ (k + 1) := by
          rw [norm_pow, norm_pow, Complex.norm_ofNat]
          linarith
  have hs : Real.exp (-(π * τ.im)) = Real.exp (π * τ.im) * Real.exp (-(2 * π * τ.im)) := by
    rw [← Real.exp_add]
    ring_nf
  have hPowBound8 : Real.exp (-(2 * π * τ.im)) ^ ((n + 1) * (k + 1)) ≤
      Real.exp (-(2 * π * τ.im)) ^ (k + 1) * Real.exp (-(2 * π * τ.im)) ^ n := by
    rw [show (n + 1) * (k + 1) = (k + 1) + n * (k + 1) by ring, pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr0 hr1 (Nat.le_mul_of_pos_right n k.succ_pos)) (pow_nonneg hr0 _)
  simp only [wpFourierTerm, norm_mul, norm_pow, hq, Complex.norm_natCast]
  calc ((k + 1 : ℕ) : ℝ) * ‖cexp (2 * π * Complex.I * w) ^ (k + 1) +
        (cexp (2 * π * Complex.I * w))⁻¹ ^ (k + 1) - 2‖ *
          Real.exp (-(2 * π * τ.im)) ^ ((n + 1) * (k + 1))
      ≤ ((k + 1 : ℕ) : ℝ) * (4 * Real.exp (π * τ.im) ^ (k + 1)) *
        (Real.exp (-(2 * π * τ.im)) ^ (k + 1) * Real.exp (-(2 * π * τ.im)) ^ n) := by
        gcongr
    _ = lipschitzMajorant τ (n, k) := by
        rw [lipschitzMajorant, hs, mul_pow]
        ring

private lemma continuous_lipschitz_term (τ : ℍ) (hExistsDirection : ℕ × ℕ) : Continuous fun w => wpFourierTerm τ w hExistsDirection := by
  have hu : Continuous fun w : ℂ => cexp (2 * π * Complex.I * w) := by fun_prop
  have hi : Continuous fun w : ℂ => (cexp (2 * π * Complex.I * w))⁻¹ :=
    hu.inv₀ fun _ => Complex.exp_ne_zero _
  exact (continuous_const.mul (((hu.pow _).add (hi.pow _)).sub continuous_const)).mul
    continuous_const

theorem weierstrass_p_lipschitz_expansion (τ : ℍ) (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im < τ.im)
    (hz : ∀ n : ℤ, z ≠ n) :
    Summable (fun hExistsDirection : ℕ × ℕ => ((hExistsDirection.2 + 1 : ℕ) : ℂ) *
        (cexp (2 * π * Complex.I * z) ^ (hExistsDirection.2 + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (hExistsDirection.2 + 1) - 2) *
        cexp (2 * π * Complex.I * τ) ^ ((hExistsDirection.1 + 1) * (hExistsDirection.2 + 1))) ∧
    (periodPairOf τ).weierstrassP z = -(4 * (π : ℂ) ^ 2) * (1 / 12 +
      cexp (2 * π * Complex.I * z) / (1 - cexp (2 * π * Complex.I * z)) ^ 2 +
      ∑' hExistsDirection : ℕ × ℕ, ((hExistsDirection.2 + 1 : ℕ) : ℂ) *
        (cexp (2 * π * Complex.I * z) ^ (hExistsDirection.2 + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (hExistsDirection.2 + 1) - 2) *
        cexp (2 * π * Complex.I * τ) ^ ((hExistsDirection.1 + 1) * (hExistsDirection.2 + 1))) := by
  rcases h0.lt_or_eq with hpos | hZeroTerm
  · exact weierstrassP_q_expansion τ z hpos h1
  have hτ := τ.im_pos
  refine ⟨(summable_lipschitz_majorant τ).of_norm_bounded
    (norm_wp_fourier_term_le τ z h0 (by rw [← hZeroTerm]; positivity)), ?_⟩
  have hLevel : z ∉ (periodPairOf τ).lattice := by
    intro hm
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hm
    have hMapAux4 := congrArg Complex.im hmn
    have hn : (n : ℝ) * τ.im = 0 := by simpa [periodPairOf, ← hZeroTerm] using hMapAux4
    have hn' : n = 0 := by exact_mod_cast (mul_eq_zero.1 hn).resolve_right hτ.ne'
    subst hn'
    exact hz m (by simpa [periodPairOf] using hmn.symm)
  have hu1 : cexp (2 * π * Complex.I * z) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    apply hz n
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]
    ring
  have hMapAux4 : ∀ t : ℝ, (z + (t : ℂ) * Complex.I).im = t := fun t => by simp [← hZeroTerm]
  have hw : Tendsto (fun t : ℝ => z + (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => z + (t : ℂ) * Complex.I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hRealization : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 (τ.im / 2) := Ioc_mem_nhdsGT (half_pos hτ)
  have hP : Tendsto (fun t : ℝ => (periodPairOf τ).weierstrassP (z + (t : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 ((periodPairOf τ).weierstrassP z)) :=
    ((periodPairOf τ).differentiableOn_weierstrassP.continuousOn.continuousAt
      ((periodPairOf τ).isClosed_lattice.isOpen_compl.mem_nhds hLevel)).tendsto.comp hw
  have hF :
      Tendsto (fun t : ℝ => lipschitzExpansion τ (z + (t : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (lipschitzExpansion τ z)) := by
    have hu : Continuous fun w : ℂ => cexp (2 * π * Complex.I * w) := by fun_prop
    have h2 : ContinuousAt (fun w : ℂ => cexp (2 * π * Complex.I * w) /
        (1 - cexp (2 * π * Complex.I * w)) ^ 2) z :=
      hu.continuousAt.div ((continuous_const.sub hu).pow 2).continuousAt
        (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hu1)))
    have h3 : Tendsto (fun t : ℝ => ∑' hExistsDirection, wpFourierTerm τ (z + (t : ℂ) * Complex.I) hExistsDirection) (𝓝[>] 0)
        (𝓝 (∑' hExistsDirection, wpFourierTerm τ z hExistsDirection)) := by
      refine tendsto_tsum_of_dominated_convergence
        (f := fun (t : ℝ) (hExistsDirection : ℕ × ℕ) => wpFourierTerm τ (z + (t : ℂ) * Complex.I) hExistsDirection)
        (summable_lipschitz_majorant τ)
        (fun hExistsDirection => ((continuous_lipschitz_term τ hExistsDirection).tendsto z).comp hw) ?_
      filter_upwards [hRealization] with t ht hExistsDirection
      exact norm_wp_fourier_term_le τ (z + (t : ℂ) * Complex.I) (by rw [hMapAux4]; exact ht.1.le)
        (by rw [hMapAux4]; exact ht.2) hExistsDirection
    exact ((tendsto_const_nhds.add (h2.tendsto.comp hw)).add h3).const_mul _
  refine tendsto_nhds_unique hP (hF.congr' ?_)
  filter_upwards [hRealization] with t ht
  exact ((weierstrassP_q_expansion τ _ (by rw [hMapAux4]; exact ht.1)
    (by rw [hMapAux4]; linarith [ht.2])).2).symm

end ArithmeticResults
