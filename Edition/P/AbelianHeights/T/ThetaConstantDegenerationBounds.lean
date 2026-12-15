/- Reading edition
Compares theta constants on reduced Siegel matrices with lower-genus constants after
deleting an index, giving exponential decay in a large diagonal entry and some constant of
norm at least one half.
-/

module
public import P.AbelianHeights.E.EvenThetaProductRadicalMembership
public import P.AbelianHeights.E.ExplicitThetaApproximationBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

def ThetaCharacteristic.erase {g' M : ℕ} (j : Fin (g' + 1)) (a : ThetaCharacteristic (g' + 1) M) : ThetaCharacteristic g' M :=
  (a.1 ∘ j.succAbove, a.2 ∘ j.succAbove)

def minorMatrix {g' : ℕ} (j : Fin (g' + 1)) (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ) :
    Matrix (Fin g') (Fin g') ℂ :=
  τ.submatrix j.succAbove j.succAbove

def degenerateThetaConstant {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ)
    (a : ThetaCharacteristic (g' + 1) M) : ℂ :=
  if (a.1 j : ℕ) = 0 then thetaConstant M (minorMatrix j τ) (a.erase j) else 0

private theorem quadForm_insertNth_zero {g' : ℕ} (j : Fin (g' + 1))
    (Y : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℝ) (x : Fin g' → ℝ) :
    (Fin.insertNth j 0 x : Fin (g' + 1) → ℝ) ⬝ᵥ Y *ᵥ (Fin.insertNth j 0 x : Fin (g' + 1) → ℝ) =
      x ⬝ᵥ Y.submatrix j.succAbove j.succAbove *ᵥ x := by
  simp [dotProduct, mulVec, Fin.sum_univ_succAbove _ j]

theorem IsReducedSiegel.minorMatrix {g' : ℕ} {c : ℝ} {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : IsReducedSiegel c τ) (j : Fin (g' + 1)) : IsReducedSiegel c (minorMatrix j τ) := by
  obtain ⟨⟨hsym, hpos⟩, hq, hd, ho⟩ := hτ
  have hMapImEq : (ArithmeticCore.AbelianHeights2.minorMatrix j τ).map Complex.im =
      (τ.map Complex.im).submatrix j.succAbove j.succAbove := rfl
  refine ⟨⟨hsym.submatrix _, ?_⟩, fun x => ?_, fun i => hd _, fun i k => ho _ _⟩
  · rw [hMapImEq]
    exact hpos.submatrix Fin.succAbove_right_injective
  · have h := hq (Fin.insertNth j 0 x)
    rw [hMapImEq, ← quadForm_insertNth_zero]
    refine le_of_eq_of_le ?_ h
    simp [Fin.sum_univ_succAbove _ j, ArithmeticCore.AbelianHeights2.minorMatrix]

private theorem theta_constant_eq_tsum2 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (a : ThetaCharacteristic g M) :
    thetaConstant M τ a = ∑' n : Fin g → ℤ, thetaExpTerm τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) := by
  rw [thetaConstant, theta_eq_weightedTheta_zero, weightedThetaSeries2, weightedShiftedThetaSum]
  refine tsum_congr fun n => ?_
  simp [multisetMonomial]

private theorem summable_norm_theta_constant_term {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (a : ThetaCharacteristic g M) :
    Summable fun n : Fin g → ℤ => ‖thetaExpTerm τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M)‖ := by
  refine (summable_norm_weighted_term 0 hτ (fun k => ((a.1 k : ℕ) : ℝ) / M)
    (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))).congr fun n => ?_
  simp [multisetMonomial]

private theorem norm_thetaTerm_real {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (b u : Fin g → ℝ) :
    ‖thetaExpTerm τ (fun k => (b k : ℂ)) u‖ = Real.exp (-Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u)) := by
  rw [norm_thetaTerm]
  simp [Complex.ofReal_im]

private theorem thetaTerm_erase_of_zero {g' : ℕ} (j : Fin (g' + 1))
    (τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ) (z : Fin (g' + 1) → ℂ) {u : Fin (g' + 1) → ℝ}
    (hu : u j = 0) : thetaExpTerm τ z u = thetaExpTerm (minorMatrix j τ) (z ∘ j.succAbove) (u ∘ j.succAbove) := by
  simp [thetaExpTerm, dotProduct, mulVec, Fin.sum_univ_succAbove _ j, hu, minorMatrix]

private theorem summable_shifted_lattice_gaussian {g : ℕ} {δ : ℝ} (hδ : 0 < δ) (A : Fin g → ℝ) :
    Summable fun n : Fin g → ℤ => Real.exp (-δ * ∑ k, ((n k : ℝ) + A k) ^ 2) := by
  refine (summable_poly_gaussian 0 hδ one_ne_zero 0 A).congr fun n => ?_
  have h : ∑ k, (A k + 1 * (n k : ℝ)) ^ 2 = ∑ k, ((n k : ℝ) + A k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  simp

private theorem thetaTerm_decay_of_offset {g M : ℕ} {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsReducedSiegel c τ) (b u : Fin g → ℝ) (j : Fin g) (hj : 1 / (M : ℝ) ≤ |u j|) :
    ‖thetaExpTerm τ (fun k => (b k : ℂ)) u‖ ≤
      Real.exp (-(Real.pi * c / 2) * (τ j j).im / M ^ 2) *
        Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, u k ^ 2) := by
  rw [norm_thetaTerm_real, ← Real.exp_add, Real.exp_le_exp]
  have hY := hτ.2.1 u
  have hd := hτ.2.2.1
  have hpi := Real.pi_pos
  have hTauImNonneg : 0 ≤ (τ j j).im := hc.le.trans (hd j)
  have h1 : (τ j j).im * u j ^ 2 ≤ ∑ k, (τ k k).im * u k ^ 2 :=
    Finset.single_le_sum (f := fun k => (τ k k).im * u k ^ 2)
      (fun k _ => mul_nonneg (hc.le.trans (hd k)) (sq_nonneg _)) (Finset.mem_univ j)
  have h2 : c * ∑ k, u k ^ 2 ≤ ∑ k, (τ k k).im * u k ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hd k) (sq_nonneg _)
  have h3 : 1 / (M : ℝ) ^ 2 ≤ u j ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hj 2
    simpa [div_pow, sq_abs] using this
  have h4 : (τ j j).im / M ^ 2 ≤ (τ j j).im * u j ^ 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h3 hTauImNonneg
  have hpc : 0 ≤ Real.pi * c / 2 := by positivity
  have e1 := mul_le_mul_of_nonneg_left hY hpi.le
  have e2 := mul_le_mul_of_nonneg_left (h4.trans h1) hpc
  have hScaledLe := mul_le_mul_of_nonneg_left h2 hpc
  have hrw : -(Real.pi * c / 2) * (τ j j).im / (M : ℝ) ^ 2 =
      -((Real.pi * c / 2) * ((τ j j).im / M ^ 2)) := by ring
  rw [hrw]
  nlinarith

private theorem norm_tsum_le_mul_tsum {ι : Type*} {F : ι → ℂ} {G : ι → ℝ} (hG : Summable G) (E : ℝ)
    (hF : ∀ n, ‖F n‖ ≤ E * G n) : ‖∑' n, F n‖ ≤ E * ∑' n, G n := by
  have hs : Summable fun n => ‖F n‖ := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hF (hG.mul_left E)
  calc ‖∑' n, F n‖ ≤ ∑' n, ‖F n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, E * G n := hs.tsum_le_tsum hF (hG.mul_left E)
    _ = E * ∑' n, G n := tsum_mul_left

private theorem one_div_le_abs_shifted {M a : ℕ} (ha0 : a ≠ 0) (haM : a < M) (m : ℤ) :
    1 / (M : ℝ) ≤ |(m : ℝ) + (a : ℝ) / M| := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le a) haM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hMulAddNeZero : (M : ℤ) * m + (a : ℤ) ≠ 0 := by
    intro h
    have hlt : (a : ℤ) < M := by exact_mod_cast haM
    have hpos : (0 : ℤ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    rcases le_or_gt 0 m with hm | hm
    · nlinarith
    · nlinarith
  have h1 : (1 : ℝ) ≤ |(((M : ℤ) * m + (a : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hMulAddNeZero
  have h2 : (m : ℝ) + (a : ℝ) / M = (((M : ℤ) * m + (a : ℤ) : ℤ) : ℝ) / M := by
    push_cast
    field_simp
  rw [h2, abs_div, abs_of_pos hMr]
  exact div_le_div_of_nonneg_right h1 hMr.le

theorem thetaConstant_degeneration_bound (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∃ C : ℝ, ∀ τ, IsReducedSiegel c τ → ∀ (j : Fin (g' + 1))
      (a : ThetaCharacteristic (g' + 1) M),
        ‖thetaConstant M τ a - degenerateThetaConstant M j τ a‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  classical
  refine ⟨Real.pi * c / 2, by positivity, fun M hM => ?_⟩
  have hδ : 0 < Real.pi * c ^ 2 / 2 := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set S : ThetaCharacteristic (g' + 1) M → ℝ := fun a => ∑' n : Fin (g' + 1) → ℤ,
    Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, ((n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) ^ 2) with hS4
  refine ⟨∑ a, S a, fun τ hτ j a => ?_⟩
  set E := Real.exp (-(Real.pi * c / 2) * (τ j j).im / M ^ 2) with hE
  have hG := summable_shifted_lattice_gaussian hδ fun k => ((a.1 k : ℕ) : ℝ) / M
  have hS : S a ≤ ∑ a, S a :=
    Finset.single_le_sum (f := S) (fun a _ => tsum_nonneg fun n => (Real.exp_pos _).le) (Finset.mem_univ a)
  have hfin : ∀ F : (Fin (g' + 1) → ℤ) → ℂ, (∀ n, ‖F n‖ ≤ E *
      Real.exp (-(Real.pi * c ^ 2 / 2) * ∑ k, ((n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) ^ 2)) →
      ‖∑' n, F n‖ ≤ (∑ a, S a) * E := fun F hF =>
    (norm_tsum_le_mul_tsum hG E hF).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le)
  have hf := summable_norm_theta_constant_term hτ.1 a
  rw [theta_constant_eq_tsum2]
  by_cases ha : (a.1 j : ℕ) = 0
  ·
    set f : (Fin (g' + 1) → ℤ) → ℂ := fun n => thetaExpTerm τ (fun k => ((((a.2 k : ℕ) : ℝ) / M : ℝ) : ℂ))
      (fun k => (n k : ℝ) + ((a.1 k : ℕ) : ℝ) / M) with hF4
    have hEqTsumZeroCoord : degenerateThetaConstant M j τ a = ∑' n, if n j = 0 then f n else 0 := by
      simp only [degenerateThetaConstant, ha, ↓reduceIte]
      rw [theta_constant_eq_tsum2]
      have hinj : Function.Injective fun m : Fin g' → ℤ => (Fin.insertNth j 0 m : Fin (g' + 1) → ℤ) := by
        intro m m' h
        funext i
        simpa using congrFun h (j.succAbove i)
      rw [← hinj.tsum_eq]
      · refine tsum_congr fun m => ?_
        simp only [Fin.insertNth_apply_same, ↓reduceIte, hF4]
        rw [thetaTerm_erase_of_zero j τ _ (by simp [ha])]
        congr 1
        funext i
        simp [ThetaCharacteristic.erase]
      · intro n hn
        have h0 : n j = 0 := by
          by_contra h
          exact hn (by simp [h])
        refine ⟨Fin.removeNth j n, ?_⟩
        simp only [Fin.insertNth_removeNth, ← h0, Function.update_eq_self]
    have hs1 : Summable fun n : Fin (g' + 1) → ℤ => if n j = 0 then f n else 0 :=
      Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        split_ifs <;> simp [hF4])
    have hSummableIf : Summable fun n : Fin (g' + 1) → ℤ => if n j = 0 then 0 else f n :=
      Summable.of_norm (hf.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
        split_ifs <;> simp [hF4])
    have hsplit : ∑' n, f n = (∑' n, if n j = 0 then f n else 0) + ∑' n, if n j = 0 then 0 else f n := by
      rw [← hs1.tsum_add hSummableIf]
      exact tsum_congr fun n => by split_ifs <;> simp
    rw [hEqTsumZeroCoord, hsplit, add_sub_cancel_left]
    refine hfin _ fun n => ?_
    split_ifs with hn
    · simp only [norm_zero]
      positivity
    · refine thetaTerm_decay_of_offset hc hτ _ _ j ?_
      have h1 : (1 : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have h2 : 1 / (M : ℝ) ≤ 1 := (div_le_one hMr).mpr (by exact_mod_cast hM)
      simpa [ha] using h2.trans h1
  ·
    simp only [degenerateThetaConstant, ha, ↓reduceIte, sub_zero]
    exact hfin _ fun n => thetaTerm_decay_of_offset hc hτ _ _ j
      (one_div_le_abs_shifted ha (a.1 j).isLt (n j))

theorem exists_large_thetaConstant {g M : ℕ} {c : ℝ} (hM : 2 ≤ M) (hA : UniformThetaEstimates g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ → ∃ a : ThetaCharacteristic g M, 1 / 2 ≤ ‖thetaConstant M τ a‖ := by
  intro τ hτ
  have hδ : 1 / (thetaErrorDenominator g : ℝ) ≤ 1 := by
    have h2 : (2 : ℝ) ≤ thetaErrorDenominator g := by exact_mod_cast two_le_theta_error_denominator g
    rw [div_le_one (by linarith)]
    linarith
  have hMono : WeightedThetaTailBound g c 1 M := (hA g le_rfl).1.mono hδ
  have hMPos : 0 < M := by omega
  have h2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨l, hl, hL⟩ := exists_bounded_theta_combination hMPos (0 : Fin g → ℤ)
  have hd := hMono τ hτ 0 (by simp) 0 (by simp)
  have hθ : (multisetMonomial 0 fun j => ((0 : Fin g → ℤ) j : ℝ) / M) *
      thetaExpTerm τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
    simp [multisetMonomial, thetaExpTerm]
  have hAtZeroEqOne : thetaExpTerm τ 0 (fun j => ((0 : Fin g → ℤ) j : ℝ) / M) = 1 := by
    simp [thetaExpTerm]
  rw [hθ, hAtZeroEqOne, norm_one, mul_one, hL 0 τ hτ.1 0] at hd
  by_contra hneg
  simp only [not_exists, not_le] at hneg
  have hsum : ‖∑ a, l a * weightedThetaSeries2 0 M τ 0 a‖ ≤ 1 / 2 := by
    calc ‖∑ a, l a * weightedThetaSeries2 0 M τ 0 a‖ ≤ ∑ a, ‖l a‖ * ‖weightedThetaSeries2 0 M τ 0 a‖ :=
          (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
      _ ≤ ∑ a, ‖l a‖ * (1 / 2) := Finset.sum_le_sum fun a _ => by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [← theta_eq_weightedTheta_zero]
          exact (hneg a).le
      _ = (∑ a, ‖l a‖) * (1 / 2) := by rw [Finset.sum_mul]
      _ ≤ 1 * (1 / 2) := by gcongr
      _ = 1 / 2 := one_mul _
  have hInvMSqLeQuarter : 1 / (M : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hNormSubNormLe := norm_sub_norm_le (1 : ℂ) (∑ a, l a * weightedThetaSeries2 0 M τ 0 a)
  rw [norm_sub_rev, norm_one] at hNormSubNormLe
  linarith

theorem eventually_exists_theta_norm_ge_half (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ →
      ∃ a : ThetaCharacteristic g M, 1 / 2 ≤ ‖thetaConstant M τ a‖ := by
  obtain ⟨M₀, hMZero⟩ := eventually_theta_estimates g hc
  exact ⟨max M₀ 2, fun M hM =>
    exists_large_thetaConstant ((le_max_right M₀ 2).trans hM) (hMZero M ((le_max_left M₀ 2).trans hM))⟩

end ArithmeticCore.AbelianHeights2
