/- Reading edition
Restricts admissible Fourier expansions to diagonal complex lines in the Siegel chart open
set, bounds theta-constant Gaussian sums over integer lattices, and proves linear upper
bounds on Fourier trace-vanishing orders in the degree.
-/

module
public import P.AbelianHeights.S.SiegelFourierCoefficientRecovery
public import P.AbelianHeights.T.ThetaConstantUniformLowerBound
public import P.AbelianHeights.E.ExplicitThetaApproximationBounds
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

def lineThroughChart (t : SymmetricIndex g → ℂ) (s : ℂ) : ExtendedSymmetricIndex g → ℂ :=
  fun i => i.elim 1 fun p => t p + s * diagImagShift g p

private theorem sum_half_diag_mul_eq_diag_sum (f : SymmetricIndex g → ℝ) :
    ∑ p, diagImagShift g p * f p = ∑ j, f (diagonalSymmetricIndex j) / 2 := by
  symm
  refine Fintype.sum_of_injective diagonalSymmetricIndex (fun i j h => ?_) _ _ (fun p hp => ?_) fun j => ?_
  · simpa [diagonalSymmetricIndex] using congrArg (fun p : SymmetricIndex g => p.1.1) h
  · have hNonzero : p.1.1 ≠ p.1.2 := fun h => hp ⟨p.1.1, Subtype.ext (Prod.ext rfl h)⟩
    simp [diagImagShift, hNonzero]
  · simp [diagImagShift, diagonalSymmetricIndex]
    ring

private theorem sum_freq_mul_half_diag (m : SymmetricIndex g → ℤ) :
    ∑ p, (m p : ℂ) * (diagImagShift g p : ℂ) = (frequencyTrace m : ℂ) / 2 := by
  have h : ∑ p, diagImagShift g p * (m p : ℝ) = (frequencyTrace m : ℝ) / 2 := by
    rw [sum_half_diag_mul_eq_diag_sum, frequencyTrace, Int.cast_sum, Finset.sum_div]
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  push_cast at h'
  rw [← h']
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

private theorem reduced_siegel_im_lower_bound {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsReducedSiegel c τ) (u : Fin g → ℝ) : c ^ 2 * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u := by
  refine le_trans ?_ (hτ.2.1 u)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hc.le
  exact mul_le_mul_of_nonneg_right (hτ.2.2.1 j) (sq_nonneg _)

private theorem specialized_point_im_quad_form (t : SymmetricIndex g → ℂ) (s : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (symmetricMatrixOfCoordinates (lineThroughChart t s)).map Complex.im *ᵥ x =
      x ⬝ᵥ (symmetricMatrixOfCoords t).map Complex.im *ᵥ x + s.im * ∑ j, x j ^ 2 := by
  have hb : symmetricMatrixOfCoordinates (lineThroughChart t s) = symmetricMatrixOfCoords fun p => t p + s * diagImagShift g p := rfl
  rw [hb, imQuadForm_symmetricMatrixOfCoords, imQuadForm_symmetricMatrixOfCoords]
  have h1 : ∀ p, (t p + s * diagImagShift g p).im * (2 * (x p.1.1 * x p.1.2)) =
      (t p).im * (2 * (x p.1.1 * x p.1.2)) + s.im * (diagImagShift g p * (2 * (x p.1.1 * x p.1.2))) := by
    intro p
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    ring
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, ← Finset.mul_sum, sum_half_diag_mul_eq_diag_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [diagonalSymmetricIndex]
  ring

private theorem specialized_point_mem_chart_open {c : ℝ} (hc : 0 < c) {t : SymmetricIndex g → ℂ} (ht : IsReducedSiegel c (symmetricMatrixOfCoords t))
    {s : ℂ} (hs : -c ^ 2 < s.im) : lineThroughChart t s ∈ siegelChartOpen g := by
  change sourceSiegel (symmetricMatrixOfCoords fun p => t p + s * diagImagShift g p)
  refine (siegel_coords_iff_quadForm_pos _).2 fun x hx => ?_
  have key : 0 < x ⬝ᵥ (symmetricMatrixOfCoordinates (lineThroughChart t s)).map Complex.im *ᵥ x := by
    rw [specialized_point_im_quad_form]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have hpos : 0 < ∑ j, x j ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _)
        (Ne.symm (pow_ne_zero 2 hj))⟩
    have h2 := reduced_siegel_im_lower_bound hc ht x
    nlinarith [mul_pos (by linarith : 0 < c ^ 2 + s.im) hpos]
  refine lt_of_lt_of_eq ?_ (imQuadForm_symmetricMatrixOfCoords _ x)
  exact key

private theorem fourier_char_specialized_point (M d : ℕ) (m : SymmetricIndex g → ℤ) (t : SymmetricIndex g → ℂ) (s : ℂ) :
    homogeneousFourierTerm M d m (lineThroughChart t s) = exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2) *
      exp ((frequencyTrace m : ℂ) * (Real.pi * I * s / (M : ℂ) ^ 2)) := by
  have hsum : ∑ p, (m p : ℂ) * (t p + s * (diagImagShift g p : ℂ)) / (M : ℂ) ^ 2 =
      ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2 + s / (M : ℂ) ^ 2 * ∑ p, (m p : ℂ) * (diagImagShift g p : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [homogeneousFourierTerm, lineThroughChart, Option.elim, one_pow, one_mul]
  rw [hsum, sum_freq_mul_half_diag, ← exp_add]
  congr 1
  ring

private theorem norm_thetaConstant_le_tsum_exp {M : ℕ} {δ : ℝ} (hδ : 0 < δ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (hY : ∀ u : Fin g → ℝ, δ * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u)
    (a : ThetaCharacteristic g M) :
    ‖thetaConstant M τ a‖ ≤
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * δ) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) := by
  set b : Fin g → ℝ := fun j => ((a.1 j : ℕ) : ℝ) / M with hb
  set z : Fin g → ℂ := fun j => (0 : Fin g → ℂ) j + ((a.2 j : ℕ) : ℂ) / M with hz
  have hG : Summable fun n : Fin g → ℤ => Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    refine (summable_poly_gaussian 0 (mul_pos Real.pi_pos hδ) one_ne_zero 0 b).congr fun n => ?_
    simp
  have hs := summable_norm_weighted_term 0 hτ b z
  have hle : ∀ n : Fin g → ℤ, ‖multisetMonomial 0 (fun j => n j + b j) * thetaExpTerm τ z fun j => n j + b j‖ ≤
      Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    intro n
    have hw : multisetMonomial (0 : Multiset (Fin g)) (fun j => (n j : ℝ) + b j) = 1 := by simp [multisetMonomial]
    have hzi : (fun j => (z j).im) = 0 := by
      funext j
      simp [hz]
    rw [hw, one_mul, norm_thetaTerm, hzi, dotProduct_zero, mul_zero, sub_zero, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left (hY fun j => (n j : ℝ) + b j) Real.pi_pos.le
    have h2 : ∑ j, (b j + 1 * n j) ^ 2 = ∑ j, ((n j : ℝ) + b j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    nlinarith
  rw [thetaConstant, theta_eq_weightedTheta_zero, weightedThetaSeries2, weightedShiftedThetaSum]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hG)

private theorem has_sum_int_geom_two_sided {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℤ => if 0 ≤ n then r ^ n.toNat else r ^ (-n - 1).toNat) (2 * (1 - r)⁻¹) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  rw [two_mul]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hg using 1
    funext k
    simp
  · convert hg using 1
    funext k
    have hk : ¬(0 : ℤ) ≤ -((k : ℤ) + 1) := by omega
    simp only [hk, ↓reduceIte]
    congr 1
    omega

private theorem exp_neg_sq_shift_le_pow {a b : ℝ} (ha : 0 < a) (hbNonneg4 : 0 ≤ b) (hb1 : b ≤ 1) (n : ℤ) :
    Real.exp (-a * (b + n) ^ 2) ≤
      if 0 ≤ n then Real.exp (-a) ^ n.toNat else Real.exp (-a) ^ (-n - 1).toNat := by
  have key : ∀ k : ℕ, (k : ℝ) ≤ |b + n| → Real.exp (-a * (b + n) ^ 2) ≤ Real.exp (-a) ^ k := by
    intro k hk
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have h2 : (k : ℝ) ^ 2 ≤ (b + n) ^ 2 := by
      rw [← sq_abs (b + n)]
      exact pow_le_pow_left₀ k.cast_nonneg hk 2
    nlinarith
  split_ifs with hn
  · refine key _ ?_
    have hc : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn
    have hnr : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hc, abs_of_nonneg (by linarith)]
    linarith
  · refine key _ ?_
    have hn' : n ≤ -1 := by omega
    have hc : (((-n - 1).toNat : ℕ) : ℝ) = -n - 1 := by
      have h := Int.toNat_of_nonneg (show 0 ≤ -n - 1 by omega)
      exact_mod_cast h
    have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
    rw [hc, abs_of_nonpos (by linarith)]
    linarith

private theorem tsum_exp_neg_sq_le_pow {a : ℝ} (ha : 0 < a) (b : Fin g → ℝ)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
    ∑' n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) ≤ (2 * (1 - Real.exp (-a))⁻¹) ^ g := by
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hsum := has_sum_int_geom_two_sided hr0 hr1
  have hValLe7 : ∀ n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) =
      ∏ j, Real.exp (-a * (b j + n j) ^ 2) := by
    intro n
    rw [← Real.exp_sum, Finset.mul_sum]
    simp only [one_mul]
  simp only [hValLe7]
  refine Real.tsum_le_of_sum_le (fun n => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) fun s => ?_
  set T : Finset ℤ := s.biUnion fun n => Finset.univ.image n with hT
  have hsub : s ⊆ Fintype.piFinset fun _ : Fin g => T := by
    intro n hn
    rw [Fintype.mem_piFinset]
    exact fun j => Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image_of_mem n (Finset.mem_univ j)⟩
  calc ∑ n ∈ s, ∏ j, Real.exp (-a * (b j + n j) ^ 2)
      ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin g => T), ∏ j, Real.exp (-a * (b j + n j) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
          Finset.prod_nonneg fun j _ => (Real.exp_pos _).le
    _ = ∏ j, ∑ k ∈ T, Real.exp (-a * (b j + k) ^ 2) :=
        (Finset.prod_univ_sum (fun _ => T) fun j k => Real.exp (-a * (b j + k) ^ 2)).symm
    _ ≤ ∏ _j : Fin g, 2 * (1 - Real.exp (-a))⁻¹ := by
        gcongr with j
        refine (Finset.sum_le_sum fun k _ => exp_neg_sq_shift_le_pow ha (hb j).1 (hb j).2 k).trans ?_
        refine sum_le_hasSum T (fun k _ => ?_) hsum
        split_ifs <;> positivity
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem two_mul_inv_one_sub_exp_neg_le {a : ℝ} (ha : 0 < a) :
    2 * (1 - Real.exp (-a))⁻¹ ≤ 2 + 2 / a := by
  have he : Real.exp (-a) * (1 + a) ≤ 1 := by
    have h := Real.add_one_le_exp a
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-a)]
  have hpos : 0 < 1 - Real.exp (-a) := by nlinarith [Real.exp_pos (-a)]
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  have h3 : (2 + 2 / a) * (1 - Real.exp (-a)) = 2 + 2 * (1 - Real.exp (-a) * (1 + a)) / a := by
    field_simp
    ring
  have h4 : 0 ≤ 2 * (1 - Real.exp (-a) * (1 + a)) / a := div_nonneg (by linarith) ha.le
  rw [h3]
  linarith

private theorem theta_gaussian_tsum_le {M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (a : ThetaCharacteristic g M) :
    ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * (c ^ 2 / 2)) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) ≤
      (2 + 2 / c ^ 2) ^ g := by
  have ha : 0 < Real.pi * (c ^ 2 / 2) := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : ∀ j, 0 ≤ ((a.1 j : ℕ) : ℝ) / M ∧ ((a.1 j : ℕ) : ℝ) / M ≤ 1 := by
    intro j
    refine ⟨by positivity, (div_le_one hMr).2 ?_⟩
    exact_mod_cast (a.1 j).isLt.le
  have hr1 : Real.exp (-(Real.pi * (c ^ 2 / 2))) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hr : 0 ≤ 2 * (1 - Real.exp (-(Real.pi * (c ^ 2 / 2))))⁻¹ :=
    mul_nonneg zero_le_two (inv_nonneg.2 (sub_nonneg.2 hr1.le))
  refine (tsum_exp_neg_sq_le_pow ha _ hb).trans (pow_le_pow_left₀ hr ?_ g)
  refine (two_mul_inv_one_sub_exp_neg_le ha).trans ?_
  have hcSqPos2 : 0 < c ^ 2 := by positivity
  have h : c ^ 2 ≤ Real.pi * (c ^ 2 / 2) := by nlinarith [Real.pi_gt_three]
  have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num) hcSqPos2 h
  linarith

private theorem vanishing_order_le_explicit {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (hA : UniformThetaEstimates g c M)
    (H : SiegelChartAlgebra g) (B e : ℕ) (S : ℝ) (x₀ : siegelChartOpen g) (hH : hasAdmissibleFourierExpansion ⊤ M H)
    (hB : ∀ d m, frequencyTrace m < B → fourierCoeffFunctional M d m H = 0) (hx₀ : x₀.1 none = 1)
    (hS : IsReducedSiegel c (symmetricMatrixOfCoordinates x₀.1)) (hNonzero : H.1 x₀ ≠ 0)
    (hLowerAt : S / 2 * ‖fun a => (thetaGenerator M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖)
    (hUpperBound28 : ∀ (s : ℂ) (hs : lineThroughChart (fun p => x₀.1 (some p)) s ∈ siegelChartOpen g),
      ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (thetaGenerator M a).1 ⟨_, hs⟩‖ ^ e) :
    (B : ℝ) ≤ (Real.log 2 + |Real.log ((2 + 2 / c ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2)) * (e + 1) := by
  set c₀ : ℝ := 1 / 2 with hcDef4
  have hc₀ : 0 < c₀ := by rw [hcDef4]; norm_num
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ → ∃ a : ThetaCharacteristic g M, c₀ ≤ ‖thetaConstant M τ a‖ :=
    exists_theta_norm_ge_half2 hM hA
  have hRealMSqPos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hComplexMSqNeZero : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hM.ne')
  have hcSqPos2 : 0 < c ^ 2 := pow_pos hc 2
  have hδ : 0 < c ^ 2 / 2 := by positivity
  set A : ℝ := (2 + 2 / c ^ 2) ^ g with hA
  have hOneLeA : 1 ≤ A := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 2 / c ^ 2 by positivity])
  set ℓ : ℝ := Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2) with hℓ
  have hEllPos : 0 < ℓ := by positivity
  set t₀ : SymmetricIndex g → ℂ := fun p => x₀.1 (some p) with ht₀
  have hS' : IsReducedSiegel c (symmetricMatrixOfCoords t₀) := hS
  have hmem : ∀ s : ℂ, -c ^ 2 < s.im → lineThroughChart t₀ s ∈ siegelChartOpen g := fun s hs => specialized_point_mem_chart_open hc hS' hs
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, ∀ s, Q s = exp (Real.pi * I * s / (M : ℂ) ^ 2) := ⟨_, fun s => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ × (SymmetricIndex g → ℤ) → ℕ, ∀ q, k q = (frequencyTrace q.2 - B).toNat :=
    ⟨_, fun q => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ × (SymmetricIndex g → ℤ) → ℂ, ∀ q, u q =
      fourierCoeffFunctional M q.1 q.2 H * exp (2 * Real.pi * I * ∑ p, (q.2 p : ℂ) * t₀ p / (M : ℂ) ^ 2) :=
    ⟨_, fun q => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun w => ∑' q, u q * w ^ k q := ⟨_, rfl⟩
  have hNormQ : ∀ s, ‖Q s‖ = Real.exp (Real.pi / (M : ℝ) ^ 2 * -s.im) := by
    intro s
    rw [hQ, Complex.norm_exp]
    congr 1
    have h : Real.pi * I * s / (M : ℂ) ^ 2 = ((Real.pi / (M : ℝ) ^ 2 : ℝ) : ℂ) * (I * s) := by
      push_cast
      ring
    rw [h, Complex.re_ofReal_mul, Complex.I_mul_re]
  have hValLe7 : ∀ s q, fourierCoeffFunctional M q.1 q.2 H * homogeneousFourierTerm M q.1 q.2 (lineThroughChart t₀ s) =
      Q s ^ B * (u q * Q s ^ k q) := by
    intro s q
    rw [fourier_char_specialized_point, hu, hQ]
    by_cases hq : fourierCoeffFunctional M q.1 q.2 H = 0
    · simp [hq]
    have hBLeOrder : (B : ℤ) ≤ frequencyTrace q.2 := by
      by_contra h
      exact hq (hB _ _ (not_le.1 h))
    have hz : frequencyTrace q.2 = (B : ℤ) + (k q : ℤ) := by
      rw [hk]
      omega
    have hc' : (frequencyTrace q.2 : ℂ) = (B : ℂ) + (k q : ℂ) := by
      rw [hz]
      push_cast
      ring
    rw [hc', add_mul, exp_add, exp_nat_mul, exp_nat_mul]
    ring
  have hSeriesSum : ∀ s (hs : -c ^ 2 < s.im),
      HasSum (fun q => Q s ^ B * (u q * Q s ^ k q)) (H.1 ⟨_, hmem s hs⟩) ∧
        Summable fun q => ‖Q s ^ B * (u q * Q s ^ k q)‖ := by
    intro s hs
    have h := hH.has_sum_fourier_coeff_expansion hM ⟨lineThroughChart t₀ s, hmem s hs⟩
    refine ⟨?_, ?_⟩
    · convert h.1 using 1
      funext q
      exact (hValLe7 s q).symm
    · convert h.2 using 1
      funext q
      exact congrArg _ (hValLe7 s q).symm
  have hFactorization : ∀ s (hs : -c ^ 2 < s.im), H.1 ⟨_, hmem s hs⟩ = Q s ^ B * f (Q s) := by
    intro s hs
    rw [← (hSeriesSum s hs).1.tsum_eq, tsum_mul_left, hf]
  set s₁ : ℂ := ((-(3 / 4 * c ^ 2) : ℝ) : ℂ) * I with hs₁
  have hImagEq : s₁.im = -(3 / 4 * c ^ 2) := by
    simp only [hs₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one,
      mul_zero, add_zero]
  have hs₁ : -c ^ 2 < s₁.im := by rw [hImagEq]; linarith
  have hNormQPos : 0 < ‖Q s₁‖ := by rw [hNormQ]; exact Real.exp_pos _
  have hExpEllLtNormQ : Real.exp ℓ < ‖Q s₁‖ := by
    rw [hNormQ, hImagEq, Real.exp_lt_exp, hℓ]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hWeightedSummable : Summable fun q => ‖u q‖ * ‖Q s₁‖ ^ k q := by
    refine ((hSeriesSum s₁ hs₁).2.mul_left (‖Q s₁‖ ^ B)⁻¹).congr fun q => ?_
    have hB0 : ‖Q s₁‖ ^ B ≠ 0 := (pow_pos hNormQPos B).ne'
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    field_simp
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 ‖Q s₁‖) := by
    rw [hf]
    refine differentiableOn_tsum_of_summable_norm hWeightedSummable (fun q => by fun_prop) Metric.isOpen_ball
      fun q w hw => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le _)
      (norm_nonneg _)
  have hm0 : -c ^ 2 < (0 : ℂ).im := by rw [Complex.zero_im]; linarith
  have hAtZeroEqBase : (⟨lineThroughChart t₀ 0, hmem 0 hm0⟩ : siegelChartOpen g) = x₀ := by
    apply Subtype.ext
    funext i
    cases i with
    | none => exact hx₀.symm
    | some p => simp [lineThroughChart, ht₀]
  have hQZero : Q 0 = 1 := by rw [hQ]; simp
  have hBaseValue : H.1 x₀ = f 1 := by
    have h := hFactorization 0 hm0
    rwa [hAtZeroEqBase, hQZero, one_pow, one_mul] at h
  have hBaseNormLe : ‖H.1 x₀‖ ≤ S * ‖fun a => (thetaGenerator M a).1 x₀‖ ^ e := by
    have h := hUpperBound28 0 (hmem 0 hm0)
    rwa [hAtZeroEqBase] at h
  have hSPos : 0 < S := by
    have hBaseNormPos : 0 < ‖H.1 x₀‖ := norm_pos_iff.2 hNonzero
    by_contra hS0
    push Not at hS0
    nlinarith [pow_nonneg (norm_nonneg (fun a => (thetaGenerator M a).1 x₀)) e]
  have hBaseNormLower : c₀ ≤ ‖fun a => (thetaGenerator M a).1 x₀‖ := by
    obtain ⟨a, ha⟩ := hθ (symmetricMatrixOfCoordinates x₀.1) hS
    calc c₀ ≤ ‖thetaConstant M (symmetricMatrixOfCoordinates x₀.1) a‖ := ha
      _ = ‖(thetaGenerator M a).1 x₀‖ := by rw [scaledThetaConstant_apply, hx₀, one_mul]
      _ ≤ _ := norm_le_pi_norm (fun a => (thetaGenerator M a).1 x₀) a
  have hStripBound : ∀ s (hs : -c ^ 2 < s.im), -(c ^ 2 / 2) ≤ s.im →
      ‖fun a => (thetaGenerator M a).1 ⟨lineThroughChart t₀ s, hmem s hs⟩‖ ≤ A := by
    intro s hs hBoundary
    have hANonneg : 0 ≤ A := zero_le_one.trans hOneLeA
    refine (pi_norm_le_iff_of_nonneg hANonneg).2 fun a => ?_
    rw [scaledThetaConstant_apply, show (⟨lineThroughChart t₀ s, hmem s hs⟩ : siegelChartOpen g).1 none = 1 from rfl, one_mul]
    have hY : ∀ v : Fin g → ℝ, c ^ 2 / 2 * ∑ j, v j ^ 2 ≤
        v ⬝ᵥ (symmetricMatrixOfCoordinates (lineThroughChart t₀ s)).map Complex.im *ᵥ v := by
      intro v
      rw [specialized_point_im_quad_form]
      have h1 := reduced_siegel_im_lower_bound hc hS' v
      have h2 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      nlinarith [mul_nonneg (by linarith : 0 ≤ s.im + c ^ 2 / 2) h2]
    refine (norm_thetaConstant_le_tsum_exp hδ (hmem s hs) hY a).trans ?_
    exact theta_gaussian_tsum_le hc hM a
  have hr0 : 0 < Real.exp ℓ := Real.exp_pos ℓ
  have hr1 : 1 < Real.exp ℓ := by
    have h := Real.exp_lt_exp.2 hEllPos
    rwa [Real.exp_zero] at h
  have hmax : ‖f 1‖ ≤ S * A ^ e / Real.exp ℓ ^ B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball ?_ (fun w hw => ?_)
      (subset_closure (mem_ball_zero_iff.2 (by rw [norm_one]; exact hr1) : (1 : ℂ) ∈ Metric.ball 0 (Real.exp ℓ)))
    · refine DifferentiableOn.diffContOnCl (hdiff.mono ?_)
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact Metric.closedBall_subset_ball hExpEllLtNormQ
    rw [frontier_ball (0 : ℂ) hr0.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hw
      linarith
    set s : ℂ := -(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ) with hsDef
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hQs : Q s = w := by
      rw [hQ, hsDef]
      have h : Real.pi * I * (-(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ)) / (M : ℂ) ^ 2 = log w := by
        push_cast
        calc (Real.pi : ℂ) * I * (-(I * log w) * ((M : ℂ) ^ 2 / Real.pi)) / (M : ℂ) ^ 2
            = -(I * I) * log w * ((Real.pi : ℂ) / Real.pi) * ((M : ℂ) ^ 2 / (M : ℂ) ^ 2) := by ring
          _ = log w := by rw [I_mul_I, div_self hπ, div_self hComplexMSqNeZero]; ring
      rw [h, exp_log hw0]
    have hImBoundary : s.im = -(c ^ 2 / 2) := by
      rw [hsDef]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.neg_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.log_re, hw, Real.log_exp, hℓ]
      field_simp
    have hs : -c ^ 2 < s.im := by rw [hImBoundary]; linarith
    have hWitness := hFactorization s hs
    rw [hQs] at hWitness
    rw [le_div_iff₀ (pow_pos hr0 B)]
    calc ‖f w‖ * Real.exp ℓ ^ B = ‖H.1 ⟨lineThroughChart t₀ s, hmem s hs⟩‖ := by
          rw [hWitness, norm_mul, norm_pow, hw, mul_comm]
      _ ≤ S * ‖fun a => (thetaGenerator M a).1 ⟨lineThroughChart t₀ s, hmem s hs⟩‖ ^ e := hUpperBound28 s (hmem s hs)
      _ ≤ S * A ^ e := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hStripBound s hs hImBoundary.ge) e) hSPos.le
  have key : S / 2 * c₀ ^ e ≤ S * A ^ e / Real.exp ℓ ^ B :=
    calc S / 2 * c₀ ^ e ≤ S / 2 * ‖fun a => (thetaGenerator M a).1 x₀‖ ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le hBaseNormLower e) (by positivity)
      _ ≤ ‖H.1 x₀‖ := hLowerAt
      _ = ‖f 1‖ := by rw [hBaseValue]
      _ ≤ _ := hmax
  rw [le_div_iff₀ (pow_pos hr0 B)] at key
  have hPowExpLe : c₀ ^ e * Real.exp ℓ ^ B ≤ 2 * A ^ e := by
    have h3 : S / 2 * (c₀ ^ e * Real.exp ℓ ^ B) ≤ S / 2 * (2 * A ^ e) := by linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hA1 : 0 < A := lt_of_lt_of_le one_pos hOneLeA
  have hLogPowExpLe := Real.log_le_log (by positivity) hPowExpLe
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_exp] at hLogPowExpLe
  have hL : Real.log (A / c₀) = Real.log A - Real.log c₀ := Real.log_div hA1.ne' hc₀.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ hEllPos]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have habs := le_abs_self (Real.log (A / c₀))
  have hAbsLogNonneg := abs_nonneg (Real.log (A / c₀))
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  nlinarith [mul_le_mul_of_nonneg_left habs he, mul_nonneg h2 he, mul_nonneg hAbsLogNonneg he]

theorem exists_vanishing_order_linear_bound {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hA : UniformThetaEstimates g c M) : ∃ C : ℝ,
    ∀ (H : SiegelChartAlgebra g) (B e : ℕ) (S : ℝ) (x₀ : siegelChartOpen g), hasAdmissibleFourierExpansion ⊤ M H →
      (∀ d m, frequencyTrace m < B → fourierCoeffFunctional M d m H = 0) → x₀.1 none = 1 →
      IsReducedSiegel c (symmetricMatrixOfCoordinates x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (thetaGenerator M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : lineThroughChart (fun p => x₀.1 (some p)) s ∈ siegelChartOpen g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (thetaGenerator M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) :=
  ⟨_, fun H B e S x₀ hH hB hx₀ hS hNonzero hLowerAt hUpperBound28 =>
    vanishing_order_le_explicit hc hM hA H B e S x₀ hH hB hx₀ hS hNonzero hLowerAt hUpperBound28⟩

def vanishingOrderSlopeBound (g M : ℕ) : ℕ :=
  (1 + 2 * M ^ (2 * g) * (2 + 2 * reductionDenominatorBound g ^ 2) ^ g) * M ^ 2 * reductionDenominatorBound g ^ 2 + 1

private theorem explicit_slope_le_nat_bound (g : ℕ) {M : ℕ} (hM : 0 < M) :
    (Real.log 2 + |Real.log ((2 + 2 / (1 / (reductionDenominatorBound g : ℝ)) ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * ((1 / (reductionDenominatorBound g : ℝ)) ^ 2 / 2)) ≤ (vanishingOrderSlopeBound g M : ℝ) := by
  have hD : (0 : ℝ) < reductionDenominatorBound g := Nat.cast_pos.2 (reduction_denominator_bound_pos g)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hc : 2 / (1 / (reductionDenominatorBound g : ℝ)) ^ 2 = 2 * (reductionDenominatorBound g : ℝ) ^ 2 := by
    field_simp
  have hl : Real.pi / (M : ℝ) ^ 2 * ((1 / (reductionDenominatorBound g : ℝ)) ^ 2 / 2) =
      Real.pi / (2 * ((M : ℝ) ^ 2 * (reductionDenominatorBound g : ℝ) ^ 2)) := by
    field_simp
  rw [hc, hl, div_div_eq_mul_div, div_le_iff₀ Real.pi_pos]
  set X : ℝ := (M : ℝ) ^ 2 * (reductionDenominatorBound g : ℝ) ^ 2 with hX
  set A : ℝ := (2 + 2 * (reductionDenominatorBound g : ℝ) ^ 2) ^ g with hA
  have hXPos : 0 < X := by positivity
  have hA1 : 1 ≤ A := one_le_pow₀ (by nlinarith [sq_nonneg (reductionDenominatorBound g : ℝ)])
  have hP : 1 ≤ (M : ℝ) ^ (2 * g) := one_le_pow₀ (by exact_mod_cast hM)
  have hDivHalf : A / (1 / 2) = 2 * A := by ring
  have hLogTwoANonneg : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have hLogTwoALe : Real.log (2 * A) ≤ 2 * A - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [hDivHalf, abs_of_nonneg hLogTwoANonneg]
  have hWitness : (vanishingOrderSlopeBound g M : ℝ) = (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by
    simp only [vanishingOrderSlopeBound, hA, hX]
    push_cast
    ring
  rw [hWitness]
  have hALePowMul : A ≤ (M : ℝ) ^ (2 * g) * A := le_mul_of_one_le_left (by linarith) hP
  have hR : 0 ≤ (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by positivity
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * A - (Real.log 2 + Real.log (2 * A))) hXPos.le,
    mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 3) hR, mul_le_mul_of_nonneg_right hALePowMul hXPos.le]

theorem vanishing_order_le_nat_bound {g M : ℕ} (hM : 0 < M) (hA : UniformThetaEstimates g (1 / reductionDenominatorBound g) M) :
    ∀ (H : SiegelChartAlgebra g) (B e : ℕ) (S : ℝ) (x₀ : siegelChartOpen g), hasAdmissibleFourierExpansion ⊤ M H →
      (∀ d m, frequencyTrace m < B → fourierCoeffFunctional M d m H = 0) → x₀.1 none = 1 →
      IsReducedSiegel (1 / reductionDenominatorBound g) (symmetricMatrixOfCoordinates x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (thetaGenerator M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : lineThroughChart (fun p => x₀.1 (some p)) s ∈ siegelChartOpen g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (thetaGenerator M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ vanishingOrderSlopeBound g M * (e + 1) :=
  fun H B e S x₀ hH hB hx₀ hS hNonzero hLowerAt hUpperBound28 =>
    (vanishing_order_le_explicit (one_div_pos.2 (Nat.cast_pos.2 (reduction_denominator_bound_pos g))) hM hA H B e S x₀ hH hB hx₀ hS hNonzero
      hLowerAt hUpperBound28).trans (mul_le_mul_of_nonneg_right (explicit_slope_le_nat_bound g hM) (by positivity))

theorem exists_level_vanishing_order_bound (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → ∃ C : ℝ,
    ∀ (H : SiegelChartAlgebra g) (B e : ℕ) (S : ℝ) (x₀ : siegelChartOpen g), hasAdmissibleFourierExpansion ⊤ M H →
      (∀ d m, frequencyTrace m < B → fourierCoeffFunctional M d m H = 0) → x₀.1 none = 1 →
      IsReducedSiegel c (symmetricMatrixOfCoordinates x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (thetaGenerator M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : lineThroughChart (fun p => x₀.1 (some p)) s ∈ siegelChartOpen g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (thetaGenerator M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) := by
  obtain ⟨M₀, hEventually⟩ := eventually_theta_estimates g hc
  exact ⟨M₀, fun M hM hMBound => exists_vanishing_order_linear_bound hc hMBound (hEventually M hM)⟩

end ArithmeticCore.AbelianHeights2
