/- Reading edition
Bounds a periodic analytic function on a horizontal strip from its small values at the
nodes i/n. It uses trigonometric interpolation, division by sin(πnt), and a maximum
principle on the strip.
-/

import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

noncomputable section
namespace ArithmeticResults.EllipticTorsionTheory
open Real Complex Filter Topology Set

namespace StripInterpolation

def trigInterpolationKernel (n m i : ℕ) (t : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, cexp (2 * π * I * ((k : ℂ) - m) * (t - i / n))

def trigInterpolant (φ : ℂ → ℂ) (n m : ℕ) (t : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, φ (i / n) * trigInterpolationKernel n m i t

theorem differentiable_interpolant (φ : ℂ → ℂ) (n m : ℕ) : Differentiable ℂ (trigInterpolant φ n m) := by
  unfold trigInterpolant trigInterpolationKernel
  fun_prop

theorem interpolant_periodic (φ : ℂ → ℂ) (n m : ℕ) (t : ℂ) : trigInterpolant φ n m (t + 1) = trigInterpolant φ n m t := by
  unfold trigInterpolant trigInterpolationKernel
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : 2 * π * I * ((k : ℂ) - m) * (t + 1 - i / n) =
      2 * π * I * ((k : ℂ) - m) * (t - i / n) + (((k : ℤ) - m : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem kernel_at_node (n m i j : ℕ) (hi : i < n) (hj : j < n) :
    trigInterpolationKernel n m i (j / n) = if j = i then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold trigInterpolationKernel
  split_ifs with hij
  · subst hij
    simp [hn]
  · set d : ℤ := (j : ℤ) - i with hd
    set w : ℂ := cexp (2 * π * I * d / n) with hw
    have hTerm12 : ∀ k : ℕ, cexp (2 * π * I * ((k : ℂ) - m) * ((j : ℂ) / n - i / n)) =
        w ^ k * cexp (-(2 * π * I * m * d / n)) := by
      intro k
      rw [hw, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      rw [hd]; push_cast; field_simp; ring
    have hwn : w ^ n = 1 := by
      rw [hw, ← Complex.exp_nat_mul]
      have : (n : ℂ) * (2 * π * I * d / n) = d * (2 * π * I) := by field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hw1 : w ≠ 1 := by
      intro h1
      obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 h1
      have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hdComplexEq : (d : ℂ) = N * n := by
        field_simp at hN
        linear_combination hN
      have hdEqMul : d = N * n := by exact_mod_cast hdComplexEq
      have hdZero : d = 0 := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left N hdEqMul.symm)
        (by rw [hd, abs_lt]; constructor <;> omega)
      omega
    have hsum : ∑ k ∈ Finset.range n, w ^ k = 0 := by
      rw [geom_sum_eq hw1, hwn, sub_self, zero_div]
    simp_rw [hTerm12, ← Finset.sum_mul, hsum, zero_mul, mul_zero]

theorem norm_kernel_le (n m i : ℕ) (hn : n = 2 * m + 1) (t : ℂ) :
    ‖trigInterpolationKernel n m i t‖ ≤ rexp (2 * π * m * |t.im|) := by
  have hnPos15 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hTerm12 : ∀ k ∈ Finset.range n,
      ‖cexp (2 * π * I * ((k : ℂ) - m) * (t - i / n))‖ ≤ rexp (2 * π * m * |t.im|) := by
    intro k hk
    have hk' : (k : ℝ) ≤ 2 * m := by
      have := Finset.mem_range.1 hk
      exact_mod_cast (show k ≤ 2 * m by omega)
    have hAbsSubLeM : |(k : ℝ) - m| ≤ m := by
      rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hExponentRe : (2 * π * I * ((k : ℂ) - m) * (t - i / n)).re = -(2 * π * ((k : ℝ) - m) * t.im) := by
      have h1 : ((i : ℂ) / n) = ((i / n : ℝ) : ℂ) := by push_cast; ring
      rw [h1]
      simp [Complex.mul_re, Complex.mul_im]
    rw [hExponentRe]
    calc -(2 * π * ((k : ℝ) - m) * t.im) ≤ |2 * π * ((k : ℝ) - m) * t.im| := neg_le_abs _
      _ = 2 * π * |(k : ℝ) - m| * |t.im| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      _ ≤ 2 * π * m * |t.im| := by gcongr
  unfold trigInterpolationKernel
  calc ‖(n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, cexp (2 * π * I * ((k : ℂ) - m) * (t - i / n))‖
      ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖cexp (2 * π * I * ((k : ℂ) - m) * (t - i / n))‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        gcongr
        exact norm_sum_le _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, rexp (2 * π * m * |t.im|) := by
        gcongr with k hk
        exact hTerm12 k hk
    _ = rexp (2 * π * m * |t.im|) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

theorem norm_interpolant_le (φ : ℂ → ℂ) (n m : ℕ) (hn : n = 2 * m + 1) (ε : ℝ)
    (hφ : ∀ i < n, ‖φ ((i : ℕ) / n)‖ ≤ ε) (t : ℂ) :
    ‖trigInterpolant φ n m t‖ ≤ n * ε * rexp (2 * π * m * |t.im|) := by
  unfold trigInterpolant
  calc ‖∑ i ∈ Finset.range n, φ (i / n) * trigInterpolationKernel n m i t‖
      ≤ ∑ i ∈ Finset.range n, ‖φ (i / n) * trigInterpolationKernel n m i t‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, ε * rexp (2 * π * m * |t.im|) := by
        gcongr with i hi
        rw [norm_mul]
        exact mul_le_mul (hφ i (Finset.mem_range.1 hi)) (norm_kernel_le n m i hn t) (norm_nonneg _)
          ((norm_nonneg _).trans (hφ i (Finset.mem_range.1 hi)))
    _ = n * ε * rexp (2 * π * m * |t.im|) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem interpolant_at_node (φ : ℂ → ℂ) (n m j : ℕ) (hj : j < n) : trigInterpolant φ n m (j / n) = φ (j / n) := by
  unfold trigInterpolant
  rw [Finset.sum_eq_single j]
  · simp [kernel_at_node n m j j hj hj]
  · intro b hb hbj
    simp [kernel_at_node n m b j (Finset.mem_range.1 hb) hj, Ne.symm hbj]
  · intro h
    exact absurd (Finset.mem_range.2 hj) h

theorem periodic_int_multiple {f : ℂ → ℂ} {Y c : ℝ} (h : ∀ t : ℂ, |t.im| ≤ Y → f (t + c) = f t) (t : ℂ)
    (ht : |t.im| ≤ Y) (q : ℤ) : f (t + ((q * c : ℝ) : ℂ)) = f t := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := h (t + ((((k : ℤ) : ℝ) * c : ℝ) : ℂ)) (by simpa using ht)
    rw [← ih, ← h1]
    congr 1
    push_cast
    ring
  | pred k ih =>
    have h1 := h (t + ((((-(k : ℤ) - 1 : ℤ) : ℝ) * c : ℝ) : ℂ)) (by simpa using ht)
    rw [← h1, ← ih]
    congr 1
    push_cast
    ring

def interpolationError (φ : ℂ → ℂ) (n m : ℕ) (t : ℂ) : ℂ := φ t - trigInterpolant φ n m t

theorem interpolationError_at_node (φ : ℂ → ℂ) (n m : ℕ) (hn : 0 < n) (Y : ℝ) (hY : 0 ≤ Y)
    (hper : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) (k : ℤ) : interpolationError φ n m (k / n) = 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr0 : 0 ≤ k % n := Int.emod_nonneg k (by omega)
  have hrn : k % n < n := Int.emod_lt_of_pos k (by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = k % n := ⟨(k % n).toNat, Int.toNat_of_nonneg hr0⟩
  have hrLtN : r < n := by omega
  have hk : (k : ℤ) = r + n * (k / n) := by rw [hr]; have := Int.emod_add_mul_ediv k n; linarith
  have hDivDecomp : (k : ℂ) / n = (r : ℂ) / n + ((((k / n : ℤ) : ℝ) * 1 : ℝ) : ℂ) := by
    have : (k : ℂ) = r + n * ((k / n : ℤ) : ℂ) := by exact_mod_cast hk
    rw [this]
    push_cast
    field_simp
  have hErrorPeriodOne : ∀ t : ℂ, |t.im| ≤ Y → interpolationError φ n m (t + ((1 : ℝ) : ℂ)) = interpolationError φ n m t := by
    intro t ht
    simp only [interpolationError, Complex.ofReal_one, hper t ht, interpolant_periodic]
  rw [hDivDecomp, periodic_int_multiple hErrorPeriodOne _ (by simpa using hY), interpolationError, interpolant_at_node φ n m r hrLtN, sub_self]

def sineNode (n : ℕ) (t : ℂ) : ℂ := Complex.sin (π * n * t)

theorem hasDerivAt_sineNode (n : ℕ) (t : ℂ) : HasDerivAt (sineNode n) (Complex.cos (π * n * t) * (π * n)) t := by
  have h := ((hasDerivAt_id t).const_mul ((π : ℂ) * n)).csin
  simp only [id, mul_one] at h
  exact h

theorem eq_div_of_sineNode_zero {n : ℕ} (hn : n ≠ 0) {t : ℂ} (h : sineNode n t = 0) : ∃ k : ℤ, t = k / n := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨k, ?_⟩
  rw [eq_div_iff hn']
  have h2 : (π : ℂ) * (t * n - k) = 0 := by linear_combination hk
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hpi)

theorem norm_sin_eq (w : ℂ) : ‖Complex.sin w‖ = ‖cexp (-w * I) - cexp (w * I)‖ / 2 := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  simp

theorem sinh_le_norm_sin (w : ℂ) : (rexp |w.im| - rexp (-|w.im|)) / 2 ≤ ‖Complex.sin w‖ := by
  rw [norm_sin_eq]
  have h1 : ‖cexp (-w * I)‖ = rexp w.im := by rw [Complex.norm_exp]; simp
  have h2 : ‖cexp (w * I)‖ = rexp (-w.im) := by rw [Complex.norm_exp]; simp
  gcongr
  rcases le_total 0 w.im with h | h
  · rw [abs_of_nonneg h, ← h1, ← h2]
    exact norm_sub_norm_le _ _
  · rw [abs_of_nonpos h, neg_neg, ← h1, ← h2, norm_sub_rev]
    exact norm_sub_norm_le _ _

theorem norm_sin_le_cosh (w : ℂ) : ‖Complex.sin w‖ ≤ (rexp |w.im| + rexp (-|w.im|)) / 2 := by
  rw [norm_sin_eq]
  have h1 : ‖cexp (-w * I)‖ = rexp w.im := by rw [Complex.norm_exp]; simp
  have h2 : ‖cexp (w * I)‖ = rexp (-w.im) := by rw [Complex.norm_exp]; simp
  gcongr
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [h1, h2]
  rcases le_total 0 w.im with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_neg, add_comm]

def regularizedSineQuotient (ψ : ℂ → ℂ) (n : ℕ) (t : ℂ) : ℂ :=
  if sineNode n t = 0 then deriv ψ t / (π * n * Complex.cos (π * n * t)) else ψ t / sineNode n t

theorem differentiableAt_quotient {ψ : ℂ → ℂ} {n : ℕ} (hn : n ≠ 0) {t₀ : ℂ}
    (hψ : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℂ ψ t) (h0 : sineNode n t₀ = 0 → ψ t₀ = 0) :
    DifferentiableAt ℂ (regularizedSineQuotient ψ n) t₀ := by
  by_cases hz : sineNode n t₀ = 0
  · have hNodeZero := h0 hz
    have hc : Complex.cos (π * n * t₀) ≠ 0 := by
      intro hc
      have := Complex.sin_sq_add_cos_sq (π * n * t₀)
      rw [show Complex.sin (π * n * t₀) = 0 from hz, hc] at this
      norm_num at this
    have hpn : (π : ℂ) * n ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by exact_mod_cast hn)
    have hNodeDerivNeZero : deriv (sineNode n) t₀ ≠ 0 := by
      rw [(hasDerivAt_sineNode n t₀).deriv]
      exact mul_ne_zero hc hpn
    have hSineDiff : Differentiable ℂ (sineNode n) := fun t => (hasDerivAt_sineNode n t).differentiableAt
    have hNonzero : ∀ᶠ t in 𝓝[≠] t₀, sineNode n t ≠ 0 := by
      rcases (hSineDiff.analyticAt t₀).eventually_eq_zero_or_eventually_ne_zero with h | h
      · exfalso
        apply hNodeDerivNeZero
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ)) h]
        simp
      · exact h
    have h1 : ∀ᶠ t in 𝓝[≠] t₀, regularizedSineQuotient ψ n t = dslope ψ t₀ t / dslope (sineNode n) t₀ t := by
      refine (hNonzero.and self_mem_nhdsWithin).mono fun t ⟨ht, htne⟩ => ?_
      have hsub : t - t₀ ≠ 0 := sub_ne_zero.2 htne
      simp only [regularizedSineQuotient, ht, ↓reduceIte]
      rw [dslope_of_ne _ htne, dslope_of_ne _ htne, slope_def_field, slope_def_field, hNodeZero, hz]
      field_simp
      ring
    have heq : regularizedSineQuotient ψ n =ᶠ[𝓝 t₀] fun t => dslope ψ t₀ t / dslope (sineNode n) t₀ t := by
      refine (eventually_nhdsWithin_iff.1 h1).mono fun t ht => ?_
      by_cases htEq5 : t = t₀
      · subst htEq5
        simp only [regularizedSineQuotient, hz, ↓reduceIte]
        rw [dslope_same, dslope_same, (hasDerivAt_sineNode n t).deriv]
        ring
      · exact ht htEq5
    obtain ⟨U, hPsiOnU, hUo, hTZeroMem⟩ := eventually_nhds_iff.1 hψ
    have hPsiSlopeDiff : DifferentiableAt ℂ (dslope ψ t₀) t₀ :=
      ((Complex.differentiableOn_dslope (hUo.mem_nhds hTZeroMem)).2
        (fun y hy => (hPsiOnU y hy).differentiableWithinAt)).differentiableAt (hUo.mem_nhds hTZeroMem)
    have hNodeSlopeDiff : DifferentiableAt ℂ (dslope (sineNode n) t₀) t₀ :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).2 hSineDiff.differentiableOn).differentiableAt
        Filter.univ_mem
    have hden : dslope (sineNode n) t₀ t₀ ≠ 0 := by rw [dslope_same]; exact hNodeDerivNeZero
    exact (hPsiSlopeDiff.div hNodeSlopeDiff hden).congr_of_eventuallyEq heq
  · have hNonzero : ∀ᶠ t in 𝓝 t₀, sineNode n t ≠ 0 := (hasDerivAt_sineNode n t₀).continuousAt.eventually_ne hz
    have heq : regularizedSineQuotient ψ n =ᶠ[𝓝 t₀] fun t => ψ t / sineNode n t := hNonzero.mono fun t ht => by simp only [regularizedSineQuotient, ht, ↓reduceIte]
    exact (hψ.self_of_nhds.div (hasDerivAt_sineNode n t₀).differentiableAt hz).congr_of_eventuallyEq heq

theorem eq_quotient_mul_sine {ψ : ℂ → ℂ} {n : ℕ} {t : ℂ} (h0 : sineNode n t = 0 → ψ t = 0) :
    ψ t = regularizedSineQuotient ψ n t * sineNode n t := by
  by_cases hz : sineNode n t = 0
  · rw [h0 hz, hz, mul_zero]
  · simp only [regularizedSineQuotient, hz, ↓reduceIte]
    rw [div_mul_cancel₀ _ hz]

theorem quotient_periodic_two {ψ : ℂ → ℂ} {n : ℕ} {Y : ℝ} (hY : 0 < Y)
    (hper : ∀ t : ℂ, |t.im| ≤ Y → ψ (t + 1) = ψ t) (t : ℂ) (ht : |t.im| ≤ Y)
    (hSineZero : sineNode n t = 0 → t.im = 0) : regularizedSineQuotient ψ n (t + ((2 : ℝ) : ℂ)) = regularizedSineQuotient ψ n t := by
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [h2]
  have hs : sineNode n (t + 2) = sineNode n t := by
    unfold sineNode
    rw [show (π : ℂ) * n * (t + 2) = π * n * t + n * (2 * π) by ring]
    exact Complex.sin_add_nat_mul_two_pi _ _
  have hc : Complex.cos (π * n * (t + 2)) = Complex.cos (π * n * t) := by
    rw [show (π : ℂ) * n * (t + 2) = π * n * t + n * (2 * π) by ring]
    exact Complex.cos_add_nat_mul_two_pi _ _
  have hPsiPeriodTwo : ∀ s : ℂ, |s.im| ≤ Y → ψ (s + 2) = ψ s := fun s hs => by
    rw [show s + 2 = s + 1 + 1 by ring, hper _ (by simpa using hs), hper s hs]
  unfold regularizedSineQuotient
  rw [hs, hc]
  split_ifs with hz
  · congr 1
    have hImAbsLtY : |t.im| < Y := by rw [hSineZero hz, abs_zero]; exact hY
    have hopen : IsOpen {s : ℂ | |s.im| < Y} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hU : (fun s => ψ (s + 2)) =ᶠ[𝓝 t] ψ := by
      filter_upwards [hopen.mem_nhds hImAbsLtY] with s hs using hPsiPeriodTwo s (le_of_lt hs)
    rw [← deriv_comp_add_const]
    exact hU.deriv_eq
  · rw [hPsiPeriodTwo t ht]

theorem bounded_of_periodic_continuous {f : ℂ → ℂ} {Y : ℝ} (hc : ∀ t : ℂ, |t.im| ≤ Y → ContinuousAt f t)
    (hp : ∀ t : ℂ, |t.im| ≤ Y → f (t + ((2 : ℝ) : ℂ)) = f t) :
    ∃ C, ∀ t : ℂ, |t.im| ≤ Y → ‖f t‖ ≤ C := by
  set K := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) '' (Icc 0 2 ×ˢ Icc (-Y) Y) with hKDef
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKs : ∀ z ∈ K, |z.im| ≤ Y := by
    rintro _ ⟨p, ⟨_, hp2⟩, rfl⟩
    simpa using abs_le.2 hp2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn fun z hz => (hc z (hKs z hz)).continuousWithinAt
  refine ⟨C, fun t ht => ?_⟩
  set q : ℤ := -⌊t.re / 2⌋
  have hfl := Int.floor_le (t.re / 2)
  have hFloorUpper := Int.lt_floor_add_one (t.re / 2)
  have hmem : t + ((q * 2 : ℝ) : ℂ) ∈ K := by
    refine ⟨((t + ((q * 2 : ℝ) : ℂ)).re, (t + ((q * 2 : ℝ) : ℂ)).im), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, q, Int.cast_neg]; linarith
    · simp only [Complex.add_re, Complex.ofReal_re, q, Int.cast_neg]; linarith
    · simpa using abs_le.1 ht
    · exact Complex.re_add_im (t + ((q * 2 : ℝ) : ℂ))
  rw [← periodic_int_multiple hp t ht q]
  exact hC _ hmem

theorem maximum_principle_strip {f : ℂ → ℂ} {Y C C₀ : ℝ} (hY : 0 < Y) (hd : ∀ t : ℂ, |t.im| ≤ Y → DifferentiableAt ℂ f t)
    (hb : ∀ t : ℂ, |t.im| ≤ Y → ‖f t‖ ≤ C₀) (hBoundary13 : ∀ t : ℂ, |t.im| = Y → ‖f t‖ ≤ C) (t : ℂ)
    (ht : |t.im| ≤ Y) : ‖f t‖ ≤ C := by
  have hStripClosure : closure (Complex.im ⁻¹' Ioo (-Y) Y) = Complex.im ⁻¹' Icc (-Y) Y := by
    rw [Complex.closure_preimage_im, closure_Ioo (by linarith)]
  refine PhragmenLindelof.horizontal_strip (a := -Y) (b := Y) ?_ ?_ ?_ ?_ (abs_le.1 ht).1 (abs_le.1 ht).2
  · apply DifferentiableOn.diffContOnCl
    rw [hStripClosure]
    intro z hz
    exact (hd z (abs_le.2 ⟨hz.1, hz.2⟩)).differentiableWithinAt
  · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
    refine Asymptotics.IsBigO.of_bound C₀ ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with z hz
    simpa using hb z (abs_le.2 ⟨hz.1.le, hz.2.le⟩)
  · intro z hz
    exact hBoundary13 z (by rw [hz, abs_neg, abs_of_pos hY])
  · intro z hz
    exact hBoundary13 z (by rw [hz, abs_of_pos hY])

theorem exp_pi_le_25 : rexp π ≤ 25 := by
  have h1 : rexp π ≤ rexp 3.15 := Real.exp_le_exp.2 Real.pi_lt_d2.le
  have h2 : rexp 3.15 = rexp 1 ^ 3 * rexp 0.15 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have h3 := Real.add_one_le_exp (-0.15)
  have h4 : rexp 0.15 * rexp (-0.15) = 1 := by rw [← Real.exp_add]; norm_num
  have h5 : rexp 0.15 ≤ 1 / 0.85 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [Real.exp_pos 0.15]
  have hExpOneCubeLe : rexp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  calc rexp π ≤ rexp 1 ^ 3 * rexp 0.15 := h2 ▸ h1
    _ ≤ 2.7182818286 ^ 3 * (1 / 0.85) := mul_le_mul hExpOneCubeLe h5 (Real.exp_pos _).le (by norm_num)
    _ ≤ 25 := by norm_num

theorem strip_interpolation_error_le {a A B E M x : ℝ} (ha4 : 4 ≤ a) (ha : a ≤ 25) (hA : a ≤ A) (hB : a ≤ B) (hENonneg : 0 ≤ E)
    (hE : E * B = A) (hM : 0 ≤ M) (hx : 0 ≤ x) :
    x * a + (M + x * E) / ((A - A⁻¹) / 2) * ((a + 1) / 2) ≤ 60 * x + 30 * M * A⁻¹ := by
  have hAPos : 0 < A := by linarith
  set u := A⁻¹ with hu
  have hAMulUEqOne : A * u = 1 := mul_inv_cancel₀ hAPos.ne'
  have hu0 : 0 < u := inv_pos.2 hAPos
  have huLeQuarter : u ≤ 1 / 4 := by nlinarith [mul_le_mul_of_nonneg_left (ha4.trans hA) hu0.le]
  have hD : 0 < (A - u) / 2 := by linarith
  have h1 : E * a ≤ A := by nlinarith [mul_le_mul_of_nonneg_left hB hENonneg]
  have h2 : 4 * E ≤ A := by nlinarith [mul_le_mul_of_nonneg_left ha4 hENonneg]
  have hMUA : M * u * A = M := by rw [mul_assoc, mul_comm u A, hAMulUEqOne, mul_one]
  have hMUU : M * u * u ≤ M * (1 / 4) * (1 / 4) := by
    have := mul_le_mul huLeQuarter huLeQuarter hu0.le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this hM]
  have hxu : x * u ≤ x * (A / 16) := by
    apply mul_le_mul_of_nonneg_left _ hx
    nlinarith [mul_le_mul_of_nonneg_right huLeQuarter hAPos.le]
  have key : (M + x * E) / ((A - u) / 2) * ((a + 1) / 2) ≤ 30 * M * u + 2 * x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left ha hM, mul_le_mul_of_nonneg_left h1 hx, mul_le_mul_of_nonneg_left h2 hx]
  nlinarith [mul_le_mul_of_nonneg_left ha hx]

theorem im_int_div_nat_eq_zero (k : ℤ) (n : ℕ) : ((k : ℂ) / n).im = 0 := by
  rw [show (k : ℂ) / n = ((k / n : ℝ) : ℂ) by push_cast; ring]
  exact Complex.ofReal_im _

theorem im_pi_mul (n : ℕ) (t : ℂ) : ((π : ℂ) * n * t).im = π * n * t.im := by simp

end StripInterpolation

open StripInterpolation in
theorem strip_interpolation_bound : StripInterpolation := by
  intro φ Y M ε n hodd hY hφ hper hSampleBound t ht
  obtain ⟨m, hm⟩ := hodd
  have hnPos15 : 0 < n := by omega
  have hn : n ≠ 0 := hnPos15.ne'
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hnPos15
  have hYPos : 0 < Y := by linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hper 0 (by simp; linarith)).2
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hSampleBound 0 hnPos15)
  have hPhiPer : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t := fun t ht => (hper t ht).1
  have hErrorZeroAtNodes : ∀ t, sineNode n t = 0 → interpolationError φ n m t = 0 := fun t h => by
    obtain ⟨k, rfl⟩ := eq_div_of_sineNode_zero hn h
    exact interpolationError_at_node φ n m hnPos15 Y hYPos.le hPhiPer k
  have hSineZero : ∀ t, sineNode n t = 0 → t.im = 0 := fun t h => by
    obtain ⟨k, rfl⟩ := eq_div_of_sineNode_zero hn h
    exact im_int_div_nat_eq_zero k n
  have hdψ : ∀ t : ℂ, |t.im| ≤ Y → ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ (interpolationError φ n m) s := fun t ht =>
    (hφ t ht).eventually_analyticAt.mono fun s hs => hs.differentiableAt.sub (differentiable_interpolant φ n m s)
  have hQuotientDiff : ∀ t : ℂ, |t.im| ≤ Y → DifferentiableAt ℂ (regularizedSineQuotient (interpolationError φ n m) n) t := fun t ht =>
    differentiableAt_quotient hn (hdψ t ht) (hErrorZeroAtNodes t)
  have hErrPer : ∀ t : ℂ, |t.im| ≤ Y → interpolationError φ n m (t + 1) = interpolationError φ n m t := fun t ht => by
    simp only [interpolationError, hPhiPer t ht, interpolant_periodic]
  obtain ⟨C₀, hC₀⟩ := bounded_of_periodic_continuous (fun t ht => (hQuotientDiff t ht).continuousAt)
    (fun t ht => quotient_periodic_two hYPos hErrPer t ht (hSineZero t))
  set a := rexp π with haDef
  set A := rexp (π * n * Y) with hA10
  set B := rexp (π * Y) with hBDef4
  set E := rexp (2 * π * m * Y) with hEEq2
  have ha4 : 4 ≤ a := by linarith [Real.add_one_le_exp π, Real.pi_gt_three]
  have hpi := Real.pi_pos
  have hA : a ≤ A := Real.exp_le_exp.2 (by nlinarith [mul_le_mul hnR hY zero_le_one (by linarith)])
  have hB : a ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have hEMulBEqA : E * B = A := by
    rw [hEEq2, hBDef4, hA10, ← Real.exp_add]
    congr 1
    rw [hm]; push_cast; ring
  have hA1 : 1 < A := by linarith
  have hD : 0 < (A - A⁻¹) / 2 := by
    have : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA1
    linarith
  have hBoundary13 : ∀ z : ℂ, |z.im| = Y → ‖regularizedSineQuotient (interpolationError φ n m) n z‖ ≤ (M + n * ε * E) / ((A - A⁻¹) / 2) := by
    intro z hz
    have hImAbsLeY : |z.im| ≤ Y := hz.le
    have hs : sineNode n z ≠ 0 := fun h => by
      have := hSineZero z h
      rw [this, abs_zero] at hz
      linarith
    simp only [regularizedSineQuotient, hs, ↓reduceIte]
    rw [norm_div]
    have hnum : ‖interpolationError φ n m z‖ ≤ M + n * ε * E := by
      calc ‖interpolationError φ n m z‖ ≤ ‖φ z‖ + ‖trigInterpolant φ n m z‖ := norm_sub_le _ _
        _ ≤ M + n * ε * E := by
          gcongr
          · exact (hper z hImAbsLeY).2
          · have := norm_interpolant_le φ n m hm ε hSampleBound z
            rwa [hz] at this
    have hden : (A - A⁻¹) / 2 ≤ ‖sineNode n z‖ := by
      have := sinh_le_norm_sin ((π : ℂ) * n * z)
      rw [im_pi_mul, abs_mul, abs_mul, abs_of_pos hpi, Nat.abs_cast, hz] at this
      rw [hA10, ← Real.exp_neg]
      exact this
    exact div_le_div₀ (by positivity) hnum hD hden
  have hq : ‖regularizedSineQuotient (interpolationError φ n m) n t‖ ≤ (M + n * ε * E) / ((A - A⁻¹) / 2) :=
    maximum_principle_strip hYPos hQuotientDiff hC₀ hBoundary13 t (ht.trans (by
      rw [div_le_iff₀ (by linarith)]; nlinarith))
  have hnt : (n : ℝ) * |t.im| ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at ht
    linarith
  have hmt : 2 * π * m * |t.im| ≤ π := by
    have hTwoMLeN : (2 * m : ℝ) ≤ n := by rw [hm]; push_cast; linarith
    have h1 : (2 * m : ℝ) * |t.im| ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hTwoMLeN (abs_nonneg t.im)]
    calc 2 * π * m * |t.im| = π * ((2 * m : ℝ) * |t.im|) := by ring
      _ ≤ π * 1 := mul_le_mul_of_nonneg_left h1 hpi.le
      _ = π := mul_one π
  have hint : ‖trigInterpolant φ n m t‖ ≤ n * ε * a := by
    exact (norm_interpolant_le φ n m hm ε hSampleBound t).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmt) (mul_nonneg (Nat.cast_nonneg n) hε))
  have hNodeNormLe : ‖sineNode n t‖ ≤ (a + 1) / 2 := by
    refine (norm_sin_le_cosh _).trans ?_
    rw [im_pi_mul, abs_mul, abs_mul, abs_of_pos hpi, Nat.abs_cast]
    have h1 : rexp (π * n * |t.im|) ≤ a := Real.exp_le_exp.2 (by nlinarith)
    have h2 : rexp (-(π * n * |t.im|)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := abs_nonneg t.im; have := mul_nonneg hpi.le (Nat.cast_nonneg n (α := ℝ)); nlinarith)
    linarith
  have hErrorNormLe : ‖interpolationError φ n m t‖ ≤ (M + n * ε * E) / ((A - A⁻¹) / 2) * ((a + 1) / 2) := by
    rw [eq_quotient_mul_sine (hErrorZeroAtNodes t), norm_mul]
    exact mul_le_mul hq hNodeNormLe (norm_nonneg _) (div_nonneg (by positivity) hD.le)
  have hsplit : φ t = trigInterpolant φ n m t + interpolationError φ n m t := by simp [interpolationError]
  have hExpNegEqInv : rexp (-π * n * Y) = A⁻¹ := by rw [hA10, ← Real.exp_neg]; congr 1; ring
  have hfin := strip_interpolation_error_le ha4 exp_pi_le_25 hA hB (Real.exp_pos _).le hEMulBEqA hM
    (mul_nonneg (Nat.cast_nonneg n) hε)
  rw [hsplit, hExpNegEqInv]
  calc ‖trigInterpolant φ n m t + interpolationError φ n m t‖ ≤ ‖trigInterpolant φ n m t‖ + ‖interpolationError φ n m t‖ := norm_add_le _ _
    _ ≤ n * ε * a + (M + n * ε * E) / ((A - A⁻¹) / 2) * ((a + 1) / 2) := add_le_add hint hErrorNormLe
    _ ≤ 60 * n * ε + 30 * M * A⁻¹ := by linarith

end ArithmeticResults.EllipticTorsionTheory
