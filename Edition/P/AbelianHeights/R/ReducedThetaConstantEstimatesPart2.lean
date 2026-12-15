/- Reading edition
Combines Gaussian lattice bounds and cancellation of roots of unity to control theta
constants and establish a uniform lower bound for at least one characteristic at
sufficiently large levels.
-/

module
public import P.AbelianHeights.T.ThetaLevelThresholdInterfacesPart2

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

private lemma summable_shifted_gaussian_int2 {α : ℝ} (hα : 0 < α) (s : ℝ) :
    Summable fun k : ℤ => Real.exp (-(α * ((k : ℝ) + s) ^ 2)) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound (α * |s| / Real.pi)
    (T := α / Real.pi) (by positivity) 0
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) h
  simp only [pow_zero, one_mul]
  apply Real.exp_le_exp.mpr
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e : -Real.pi * (α / Real.pi * (k : ℝ) ^ 2 - 2 * (α * |s| / Real.pi) * |(k : ℝ)|) =
      -(α * (k : ℝ) ^ 2 - 2 * α * |s| * |(k : ℝ)|) := by field_simp
  rw [Int.cast_abs, e]
  have h1 : -(|s| * |(k : ℝ)|) ≤ s * k := by
    rw [← abs_mul]; exact neg_abs_le _ |>.trans (le_of_eq (by ring))
  nlinarith [sq_nonneg s]

private lemma summable_gaussian_lattice {α : ℝ} (hα : 0 < α) :
    ∀ (g : ℕ) (s : Fin g → ℝ),
      Summable fun n : Fin g → ℤ => Real.exp (-(α * ∑ i, ((n i : ℝ) + s i) ^ 2))
  | 0, _ => Summable.of_finite
  | g + 1, s => by
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    have h := (summable_shifted_gaussian_int2 hα (s 0)).mul_of_nonneg
      (summable_gaussian_lattice hα g (fun i => s i.succ)) (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)
    refine h.congr fun p => ?_
    simp only [Function.comp_apply, Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, ← Real.exp_add]
    ring_nf

private lemma im_quadratic_form_real {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (x : Fin g → ℝ) :
    ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)).im = x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

private lemma norm_exp_quadratic_real {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℝ) :
    ‖cexp (Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (x j : ℂ)) +
      2 * Real.pi * I * ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)))‖ =
      Real.exp (-(Real.pi * (x ⬝ᵥ τ.map Complex.im *ᵥ x))) := by
  rw [Complex.norm_exp]
  congr 1
  have hy : ((fun j => (x j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) = ((x ⬝ᵥ y : ℝ) : ℂ) := by
    simp [dotProduct]
  rw [hy, Complex.add_re, ← im_quadratic_form_real]
  simp [Complex.mul_re, Complex.mul_im]


variable {g : ℕ}

private def shiftedLatticePoint (M : ℕ) (a : Fin g → Fin M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((a j : ℕ) : ℝ) / M

private def thetaConstantTerm3 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (ch : ThetaCharacteristic g M)
    (n : Fin g → ℤ) : ℂ :=
  cexp (Real.pi * I * ((fun j => (shiftedLatticePoint M ch.1 n j : ℂ)) ⬝ᵥ τ *ᵥ
      fun j => (shiftedLatticePoint M ch.1 n j : ℂ)) +
    2 * Real.pi * I * ((fun j => (shiftedLatticePoint M ch.1 n j : ℂ)) ⬝ᵥ
      fun j => ((((ch.2 j : ℕ) : ℝ) / M : ℝ) : ℂ)))

private lemma theta_constant_eq_tsum (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ch : ThetaCharacteristic g M) : thetaConstant M τ ch = ∑' n, thetaConstantTerm3 M τ ch n := by
  unfold thetaConstant thetaSeries thetaConstantTerm3 shiftedLatticePoint
  congr 1
  funext n
  push_cast
  simp

private lemma norm_thetaConstantTerm (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (ch : ThetaCharacteristic g M)
    (n : Fin g → ℤ) :
    ‖thetaConstantTerm3 M τ ch n‖ =
      Real.exp (-(Real.pi * (shiftedLatticePoint M ch.1 n ⬝ᵥ τ.map Complex.im *ᵥ shiftedLatticePoint M ch.1 n))) :=
  norm_exp_quadratic_real τ _ _

private lemma trace_add_sq_sum_le_im_quadratic_form {c r : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : isMinkowskiReduced c τ) (x : Fin g → ℝ) (hx : ∀ i, r ≤ x i ^ 2) :
    c * r / 2 * ∑ i, (τ i i).im + c ^ 2 / 2 * ∑ i, x i ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x := by
  have h1 := hτ.2.2.1 x
  have h2 : r * ∑ i, (τ i i).im ≤ ∑ i, (τ i i).im * x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := (hc.trans_le (hτ.1 i)).le
    nlinarith [hx i]
  have h3 : c * ∑ i, x i ^ 2 ≤ ∑ i, (τ i i).im * x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hτ.1 i) (sq_nonneg _)
  nlinarith

private lemma norm_thetaConstant_le_exp {M : ℕ} {c r : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : isMinkowskiReduced c τ) (ch : ThetaCharacteristic g M)
    (hr : ∀ i (k : ℤ), r ≤ ((k : ℝ) + ((ch.1 i : ℕ) : ℝ) / M) ^ 2) :
    ‖thetaConstant M τ ch‖ ≤ Real.exp (-(Real.pi * (c * r / 2 * ∑ i, (τ i i).im))) *
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 2 *
        ∑ i, ((n i : ℝ) + ((ch.1 i : ℕ) : ℝ) / M) ^ 2)) := by
  have hG := summable_gaussian_lattice (α := Real.pi * c ^ 2 / 2) (by positivity) g
    (fun i => ((ch.1 i : ℕ) : ℝ) / M)
  set E := Real.exp (-(Real.pi * (c * r / 2 * ∑ i, (τ i i).im)))
  have hGaussianNormBound : ∀ n, ‖thetaConstantTerm3 M τ ch n‖ ≤ E * Real.exp (-(Real.pi * c ^ 2 / 2 *
      ∑ i, ((n i : ℝ) + ((ch.1 i : ℕ) : ℝ) / M) ^ 2)) := by
    intro n
    rw [norm_thetaConstantTerm, ← Real.exp_add, Real.exp_le_exp]
    have := trace_add_sq_sum_le_im_quadratic_form hc hτ (shiftedLatticePoint M ch.1 n) (fun i => hr i (n i))
    simp only [shiftedLatticePoint] at this ⊢
    nlinarith [Real.pi_pos]
  have hs : Summable fun n => ‖thetaConstantTerm3 M τ ch n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hGaussianNormBound (hG.mul_left E)
  rw [theta_constant_eq_tsum]
  calc ‖∑' n, thetaConstantTerm3 M τ ch n‖ ≤ ∑' n, ‖thetaConstantTerm3 M τ ch n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ _ := hs.tsum_le_tsum hGaussianNormBound (hG.mul_left E)
    _ = _ := tsum_mul_left

private lemma shifted_square_ge_sixteenth {M : ℕ} (hM : 0 < M) (a : Fin M) (hq : M ∣ 4 * (a : ℕ))
    (hodd : 4 * (a : ℕ) / M % 2 = 1) (k : ℤ) : 1 / 16 ≤ ((k : ℝ) + ((a : ℕ) : ℝ) / M) ^ 2 := by
  obtain ⟨q, hq⟩ := hq
  have hFourMulADivMEqQ : 4 * (a : ℕ) / M = q := by rw [hq, Nat.mul_div_cancel_left _ hM]
  rw [hFourMulADivMEqQ] at hodd
  have hFourMulKAddQNeZero : 4 * k + (q : ℤ) ≠ 0 := by omega
  have h1 : (1 : ℤ) ≤ (4 * k + q) ^ 2 := by nlinarith [Int.one_le_abs hFourMulKAddQNeZero, sq_abs (4 * k + (q : ℤ))]
  have hOneLeCastShiftSq : (1 : ℝ) ≤ ((4 * k + q : ℤ) : ℝ) ^ 2 := by exact_mod_cast h1
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hqr : (4 * (a : ℕ) : ℝ) = M * q := by exact_mod_cast hq
  have e : (k : ℝ) + ((a : ℕ) : ℝ) / M = ((4 * k + q : ℤ) : ℝ) / 4 := by
    field_simp
    push_cast
    linarith
  rw [e]
  nlinarith

private lemma root_of_unity_sum_eq_zero {M : ℕ} (k : ℤ) (hk : ¬ (M : ℤ) ∣ k) :
    ∑ t : Fin M, cexp (2 * Real.pi * I * k * ((t : ℕ) : ℂ) / M) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hMPos10
  · simp
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast hMPos10.ne'
  set ζ := cexp (2 * Real.pi * I * k / M)
  have hValLe7 : ∀ t : ℕ, cexp (2 * Real.pi * I * k * (t : ℂ) / M) = ζ ^ t := by
    intro t
    rw [← Complex.exp_nat_mul]
    ring_nf
  simp_rw [hValLe7]
  rw [Fin.sum_univ_eq_sum_range (fun i => ζ ^ i)]
  have hζ : ζ ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    apply hk
    refine ⟨m, ?_⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (k : ℂ) = M * m := by
      field_simp at hm
      linear_combination hm
    exact_mod_cast this
  rw [geom_sum_eq hζ]
  have hZetaPowMEqOne : ζ ^ M = 1 := by
    rw [← Complex.exp_nat_mul]
    have : (M : ℂ) * (2 * Real.pi * I * k / M) = k * (2 * Real.pi * I) := by
      field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  simp [hZetaPowMEqOne]

private lemma sum_theta_terms_eq_zero_of_not_dvd {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (n : Fin g → ℤ) (j : Fin g) (hj : ¬ (M : ℤ) ∣ n j) :
    ∑ b : Fin g → Fin M, thetaConstantTerm3 M τ ((fun _ => ⟨0, hM⟩), b) n = 0 := by
  have hx : shiftedLatticePoint M (fun _ => (⟨0, hM⟩ : Fin M)) n = fun j => (n j : ℝ) := by
    funext j; simp [shiftedLatticePoint]
  have key : ∀ b : Fin g → Fin M, thetaConstantTerm3 M τ ((fun _ => ⟨0, hM⟩), b) n =
      cexp (Real.pi * I * ((fun j => ((n j : ℝ) : ℂ)) ⬝ᵥ τ *ᵥ fun j => ((n j : ℝ) : ℂ))) *
        ∏ i, cexp (2 * Real.pi * I * (n i : ℤ) * ((b i : ℕ) : ℂ) / M) := by
    intro b
    unfold thetaConstantTerm3
    rw [hx, Complex.exp_add, ← Complex.exp_sum]
    congr 2
    simp only [dotProduct, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [key, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun i (t : Fin M) => cexp (2 * Real.pi * I * (n i : ℤ) *
    ((t : ℕ) : ℂ) / M))]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (root_of_unity_sum_eq_zero _ hj))

private lemma exists_char_thetaConstant_large {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M)
    (hTailSmall : Real.exp (-(Real.pi * c ^ 2 / 4 * M ^ 2)) *
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2)) ≤ 1 / 2)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : isMinkowskiReduced c τ) :
    ∃ ch : ThetaCharacteristic g M, 1 / 2 ≤ ‖thetaConstant M τ ch‖ := by
  set a0 : Fin g → Fin M := fun _ => ⟨0, hM⟩
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hx : ∀ n : Fin g → ℤ, shiftedLatticePoint M a0 n = fun j => (n j : ℝ) := by
    intro n; funext j; simp [shiftedLatticePoint, a0]
  set h : (Fin g → ℤ) → ℝ := fun n => Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))
  have hh : Summable h := by
    simpa using summable_gaussian_lattice (α := Real.pi * c ^ 2 / 4) (by positivity) g 0
  have hGaussianSummable : Summable fun n : Fin g → ℤ =>
      Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (n i : ℝ) ^ 2)) := by
    simpa using summable_gaussian_lattice (α := Real.pi * c ^ 2 / 2) (by positivity) g 0
  set ε := Real.exp (-(Real.pi * c ^ 2 / 4 * M ^ 2))
  have hValLe7 : ∀ b n, ‖thetaConstantTerm3 M τ (a0, b) n‖ ≤
      Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (n i : ℝ) ^ 2)) := by
    intro b n
    rw [norm_thetaConstantTerm, Real.exp_le_exp]
    have := trace_add_sq_sum_le_im_quadratic_form (r := 0) hc hτ (shiftedLatticePoint M a0 n) (fun i => sq_nonneg _)
    simp only [hx] at this ⊢
    nlinarith [Real.pi_pos]
  have hSummableForAllB : ∀ b, Summable (thetaConstantTerm3 M τ (a0, b)) := fun b =>
    Summable.of_norm_bounded hGaussianSummable (hValLe7 b)
  set A : (Fin g → ℤ) → ℂ := fun n => ∑ b, thetaConstantTerm3 M τ (a0, b) n
  have hA : Summable A := summable_sum fun b _ => hSummableForAllB b
  have hThetaSumEqTsum : ∑ b, thetaConstant M τ (a0, b) = ∑' n, A n := by
    simp only [theta_constant_eq_tsum]
    exact (Summable.tsum_finsetSum fun b _ => hSummableForAllB b).symm
  have hAZero : A 0 = (M : ℂ) ^ g := by
    simp [A, thetaConstantTerm3, shiftedLatticePoint, a0, dotProduct]
  have htail : ∀ n, ‖if n = 0 then 0 else A n‖ ≤ (M : ℝ) ^ g * (ε * h n) := by
    intro n
    split_ifs with hZero21
    · simp only [norm_zero]; positivity
    by_cases hd : ∀ j, (M : ℤ) ∣ n j
    · obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hZero21 (funext hcon)
      have hMSqLeSumSq : (M : ℝ) ^ 2 ≤ ∑ i, (n i : ℝ) ^ 2 := by
        have h1 : (M : ℤ) ≤ |n j| := Int.le_of_dvd (abs_pos.mpr hj) ((dvd_abs _ _).mpr (hd j))
        have h2 : (M : ℝ) ≤ |(n j : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
        have h3 : (M : ℝ) ^ 2 ≤ (n j : ℝ) ^ 2 := by
          nlinarith [sq_abs (n j : ℝ), (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
        exact h3.trans (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ j))
      have hpc : 0 ≤ Real.pi * c ^ 2 := by positivity
      calc ‖A n‖ ≤ ∑ b, ‖thetaConstantTerm3 M τ (a0, b) n‖ := norm_sum_le _ _
        _ ≤ ∑ b : Fin g → Fin M, Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (n i : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun b _ => hValLe7 b n
        _ = (M : ℝ) ^ g * Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (n i : ℝ) ^ 2)) := by simp
        _ ≤ (M : ℝ) ^ g * (ε * h n) := by
          gcongr
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_left hMSqLeSumSq hpc]
    · push Not at hd
      obtain ⟨j, hj⟩ := hd
      rw [show A n = 0 from sum_theta_terms_eq_zero_of_not_dvd hM τ n j hj, norm_zero]
      positivity
  have hbound : Summable fun n => (M : ℝ) ^ g * (ε * h n) := (hh.mul_left ε).mul_left _
  have hTailNormSummable : Summable fun n => ‖if n = 0 then 0 else A n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail hbound
  have hHalfPowLeThetaSumNorm : (M : ℝ) ^ g / 2 ≤ ‖∑ b, thetaConstant M τ (a0, b)‖ := by
    rw [hThetaSumEqTsum, hA.tsum_eq_add_tsum_ite 0, hAZero]
    set X := ∑' n, if n = 0 then 0 else A n
    have h1 : ‖X‖ ≤ (M : ℝ) ^ g * (ε * ∑' n, h n) := by
      calc ‖X‖ ≤ ∑' n, ‖if n = 0 then 0 else A n‖ := norm_tsum_le_tsum_norm hTailNormSummable
        _ ≤ ∑' n, (M : ℝ) ^ g * (ε * h n) := hTailNormSummable.tsum_le_tsum htail hbound
        _ = _ := by rw [tsum_mul_left, tsum_mul_left]
    have h3 : ‖(M : ℂ) ^ g‖ - ‖X‖ ≤ ‖(M : ℂ) ^ g + X‖ := by
      simpa using norm_sub_norm_le ((M : ℂ) ^ g) (-X)
    have h4 : ‖(M : ℂ) ^ g‖ = (M : ℝ) ^ g := by simp
    have hMg : 0 < (M : ℝ) ^ g := by positivity
    nlinarith
  by_contra hcon
  push Not at hcon
  have : ‖∑ b, thetaConstant M τ (a0, b)‖ < (M : ℝ) ^ g / 2 := by
    calc _ ≤ ∑ b, ‖thetaConstant M τ (a0, b)‖ := norm_sum_le _ _
      _ < ∑ b : Fin g → Fin M, (1 / 2 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => hcon (a0, b)
      _ = (M : ℝ) ^ g / 2 := by simp; ring
  linarith

theorem theta_constant_bounds_at_threshold : FaltingsHeightBounds.ThetaNullDecayHolds := by
  intro g c hc M hM
  set S := ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))
  have hS : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hpc : 0 < Real.pi * c ^ 2 / 4 := by positivity
  set M₁ := ⌊2 * S / (Real.pi * c ^ 2 / 4)⌋₊ + 1 with hMOneDef2
  have hM₁ : 2 * S / (Real.pi * c ^ 2 / 4) < M₁ := by
    rw [hMOneDef2]; push_cast; exact Nat.lt_floor_add_one _
  have hThresholdEqSucc : FaltingsHeightBounds.decayThreshold g c = M₁ + 1 := rfl
  rw [hThresholdEqSucc] at hM
  have hMPos10 : 0 < M := by omega
  have hTailSmall : Real.exp (-(Real.pi * c ^ 2 / 4 * M ^ 2)) * S ≤ 1 / 2 := by
    set y := Real.pi * c ^ 2 / 4 * M ^ 2
    have hy : 2 * S ≤ y := by
      have h1 : 2 * S ≤ Real.pi * c ^ 2 / 4 * M₁ := by
        rw [div_lt_iff₀ hpc] at hM₁; linarith
      have h2 : (M₁ : ℝ) ≤ (M : ℝ) ^ 2 := by
        have : (M₁ : ℝ) + 1 ≤ M := by exact_mod_cast hM
        nlinarith
      have hyEq : y = Real.pi * c ^ 2 / 4 * M ^ 2 := rfl
      nlinarith [mul_le_mul_of_nonneg_left h2 hpc.le]
    have hy0 : 0 < y := by positivity
    have he : Real.exp (-y) * (y + 1) ≤ 1 := by
      calc Real.exp (-y) * (y + 1) ≤ Real.exp (-y) * Real.exp y :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp y]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-y)]
  set G : ThetaCharacteristic g M → ℝ := fun ch => ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 2 *
    ∑ i, ((n i : ℝ) + ((ch.1 i : ℕ) : ℝ) / M) ^ 2))
  have hGNonneg : ∀ ch, 0 ≤ G ch := fun ch => tsum_nonneg fun _ => (Real.exp_pos _).le
  set C0 := max 1 (∑ ch, G ch)
  have hOneLeCZero : 1 ≤ C0 := le_max_left _ _
  have hGLeCZero : ∀ ch, G ch ≤ C0 := fun ch =>
    (Finset.single_le_sum (fun ch _ => hGNonneg ch) (Finset.mem_univ ch)).trans (le_max_right _ _)
  set N := Fintype.card (ThetaCharacteristic g M)
  have : Nonempty (Fin M) := ⟨⟨0, hMPos10⟩⟩
  have hN : N ≠ 0 := Fintype.card_ne_zero
  refine ⟨C0 ^ N, min (1 / 2) (Real.pi * c / 32), by positivity, fun τ _ hτ => ?_⟩
  have hThetaNormLeCZero : ∀ ch, ‖thetaConstant M τ ch‖ ≤ C0 := by
    intro ch
    have := norm_thetaConstant_le_exp (r := 0) hc hτ ch (fun _ _ => sq_nonneg _)
    simp only [mul_zero, zero_div, zero_mul, neg_zero, Real.exp_zero, one_mul] at this
    exact this.trans (hGLeCZero ch)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ch, h⟩ := exists_char_thetaConstant_large hc hMPos10 hTailSmall hτ
    exact ⟨ch, (min_le_left _ _).trans h⟩
  · exact fun ch => (hThetaNormLeCZero ch).trans (le_self_pow₀ hOneLeCZero hN)
  · intro T hT
    have hImagTraceNonneg : 0 ≤ ∑ i, (τ i i).im := Finset.sum_nonneg fun i _ => hc.le.trans (hτ.1 i)
    obtain ⟨cs, hCsMem, hCsImage⟩ := hT.2.surjOn
      (show ((fun _ => 1, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
        {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} by simp)
    have hq := hT.1 cs hCsMem
    have hr : ∀ i (k : ℤ), 1 / 16 ≤ ((k : ℝ) + ((cs.1 i : ℕ) : ℝ) / M) ^ 2 := by
      intro i k
      have hodd : 4 * (cs.1 i : ℕ) / M % 2 = 1 := congrFun (congrArg Prod.fst hCsImage) i
      exact shifted_square_ge_sixteenth hMPos10 (cs.1 i) (hq i).1 hodd k
    have hCsBound := norm_thetaConstant_le_exp hc hτ cs hr
    set E := Real.exp (-(Real.pi * (c * (1 / 16) / 2 * ∑ i, (τ i i).im)))
    have hE : E ≤ Real.exp (-(min (1 / 2) (Real.pi * c / 32) * ∑ i, (τ i i).im)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff]
      have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (Real.pi * c / 32)) hImagTraceNonneg
      linarith
    have hEvalEqThetaProd : eval (thetaConstantVector M τ) (characteristicMonomial T) = ∏ ch ∈ T, thetaConstant M τ ch := by
      simp [characteristicMonomial, thetaConstantVector]
    rw [hEvalEqThetaProd, norm_prod, ← Finset.mul_prod_erase T _ hCsMem]
    have hErasedThetaProdBound : ∏ ch ∈ T.erase cs, ‖thetaConstant M τ ch‖ ≤ C0 ^ (T.erase cs).card := by
      rw [← Finset.prod_const]
      gcongr with ch
      exact hThetaNormLeCZero ch
    have hcard : (T.erase cs).card + 1 ≤ N := by
      rw [Finset.card_erase_add_one hCsMem]; exact Finset.card_le_univ T
    calc ‖thetaConstant M τ cs‖ * ∏ ch ∈ T.erase cs, ‖thetaConstant M τ ch‖
        ≤ (E * C0) * C0 ^ (T.erase cs).card := by
          gcongr
          exact hCsBound.trans (mul_le_mul_of_nonneg_left (hGLeCZero cs) (Real.exp_pos _).le)
      _ = E * C0 ^ ((T.erase cs).card + 1) := by ring
      _ ≤ E * C0 ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeCZero hcard) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hE (by positivity)

end ArithmeticCore.AbelianHeights2
