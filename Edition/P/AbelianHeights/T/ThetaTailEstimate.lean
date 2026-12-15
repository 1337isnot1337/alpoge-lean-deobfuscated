/- Reading edition
Expands the imaginary quadratic form along shifts, bounds shifted lattice terms by
exponential decay, and combines these to prove summability and an exponentially small tail
for the weighted theta sum.
-/

import P.AbelianHeights.T.ThetaSectionSumDefinitions
import P.AbelianHeights.T.ThetaSeriesSummability
import P.Periods.E.ExponentialLatticeSumsAndThetaWeights

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.HarmonicSeparation
open Matrix Complex PeriodLatticeRealization
open scoped Nat

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {v : Fin g → ℝ}

namespace ThetaTailBound

theorem form_add_smul (h : IsSiegelReduced3 τ) (t : ℝ) (v x : Fin g → ℝ) :
    imaginaryQuadForm τ (fun i => v i + t * x i) =
      imaginaryQuadForm τ v + 2 * t * (∑ i, ∑ j, v i * ((τ i j).im * x j)) + t ^ 2 * imaginaryQuadForm τ x := by
  have hs : ∑ i, ∑ j, x i * ((τ i j).im * v j) = ∑ i, ∑ j, v i * ((τ i j).im * x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.symm.apply i j]; ring
  have e : 2 * t * (∑ i, ∑ j, v i * ((τ i j).im * x j)) =
      t * (∑ i, ∑ j, v i * ((τ i j).im * x j)) + t * ∑ i, ∑ j, x i * ((τ i j).im * v j) := by
    rw [hs]; ring
  rw [e]
  simp only [imaginaryQuadForm, dotProduct, mulVec, map_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem abs_le_sq (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  have h : |m| ≤ m ^ 2 := by
    rw [← sq_abs]; exact Int.le_self_sq _
  exact_mod_cast h

theorem abs_im_bilinear_le_diagonal_sum (h : IsSiegelReduced3 τ) {r : ℝ} (hWitness : ∀ i, |v i| ≤ r) (n : Fin g → ℤ) :
    |∑ i, ∑ j, v i * ((τ i j).im * (n j : ℝ))| ≤ g ^ 2 * r * ∑ j, (τ j j).im * (n j : ℝ) ^ 2 := by
  calc _ ≤ ∑ i, ∑ j, |v i * ((τ i j).im * (n j : ℝ))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin g, ∑ j, r * (g * (τ j j).im * (n j : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : |(τ i j).im| ≤ g * (τ j j).im := h.hermite.size i j
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hWitness i) (mul_le_mul h1 (abs_le_sq _) (abs_nonneg _) ((abs_nonneg _).trans h1))
          (by positivity) ((abs_nonneg _).trans (hWitness i))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem form_add_lattice_le (h : IsSiegelReduced3 τ) {M : ℝ} (hM : 4 * g ^ 2 * (g + 1)! ≤ M) (hWitness : ∀ i, |v i| ≤ 1)
    (k : Fin g → ℤ) :
    imaginaryQuadForm τ v + M ^ 2 / (4 * (g + 1)!) * ∑ i, |(k i : ℝ)| ≤ imaginaryQuadForm τ fun i => v i + M * k i := by
  have hK : (0 : ℝ) < (g + 1)! := by exact_mod_cast Nat.factorial_pos (g + 1)
  have hMPos10 : 0 ≤ M := le_trans (by positivity) hM
  have hc := (abs_le.1 (abs_im_bilinear_le_diagonal_sum h hWitness k)).1
  have hf : ∑ j, (τ j j).im * (k j : ℝ) ^ 2 ≤ (g + 1)! * imaginaryQuadForm τ fun i => k i := h.hermite.form fun i => k i
  have hS : ∑ i, |(k i : ℝ)| ≤ 2 * ∑ j, (τ j j).im * (k j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (abs_le_sq _).trans ?_
    nlinarith [h.imLower j, sq_nonneg (k j : ℝ)]
  have hS0 : 0 ≤ ∑ i, |(k i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [form_add_smul h M v fun i => k i]
  generalize ∑ i, |(k i : ℝ)| = S at *
  generalize ∑ j, (τ j j).im * (k j : ℝ) ^ 2 = D at *
  generalize ∑ i, ∑ j, v i * ((τ i j).im * (k j : ℝ)) = C at *
  generalize (imaginaryQuadForm τ fun i => k i) = Q at *
  generalize ((g + 1)! : ℝ) = K at *
  have hD : 0 ≤ D := by linarith
  have h1 : -(2 * M * g ^ 2 * D) ≤ 2 * M * C := by nlinarith
  have h2 : M ^ 2 * D ≤ K * (M ^ 2 * Q) := by nlinarith [sq_nonneg M]
  have h3 : 2 * M * g ^ 2 * D * K ≤ M * (M / 2) * D := by
    have := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ M * D / 2)
    nlinarith
  have key : M ^ 2 * S / 4 ≤ K * (2 * M * C + M ^ 2 * Q) := by nlinarith [mul_le_mul_of_nonneg_left h1 hK.le]
  have : M ^ 2 / (4 * K) * S ≤ 2 * M * C + M ^ 2 * Q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith


theorem one_add_pow_le_mul_exp {y a : ℝ} (hy : 0 ≤ y) (ha : 1 ≤ a) (d : ℕ) :
    (1 + y) ^ d ≤ a ^ d * Real.exp (d * y / a) := by
  have ha0 : 0 < a := by linarith
  have h1 : 1 + y ≤ a * Real.exp (y / a) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y / a)) ha0.le
    have e : a * (y / a + 1) = y + a := by field_simp
    linarith
  calc (1 + y) ^ d ≤ (a * Real.exp (y / a)) ^ d := pow_le_pow_left₀ (by linarith) h1 d
    _ = a ^ d * Real.exp (d * y / a) := by rw [mul_pow, ← Real.exp_nat_mul, mul_div_assoc]

theorem norm_theta_term_zero (u : Fin g → ℝ) : ‖thetaExpTerm τ 0 u‖ = Real.exp (-(Real.pi * imaginaryQuadForm τ u)) := by
  rw [norm_thetaTerm]
  congr 1
  simp [imaginaryQuadForm, dotProduct]

theorem one_le_sum_abs_of_ne_zero {n : Fin g → ℤ} (hn : n ≠ 0) : 1 ≤ ∑ i, |(n i : ℝ)| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have e : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact e.trans (Finset.single_le_sum (f := fun i => |(n i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

theorem sum_abs_shift_le {M : ℝ} (hM : 0 ≤ M) (hWitness : ∀ i, |v i| ≤ 1) (k : Fin g → ℤ) :
    ∑ i, |v i + M * k i| ≤ g + M * ∑ i, |(k i : ℝ)| := by
  calc ∑ i, |v i + M * k i| ≤ ∑ i, (1 + M * |(k i : ℝ)|) :=
        Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans (add_le_add (hWitness i) (by rw [abs_mul, abs_of_nonneg hM]))
    _ = g + M * ∑ i, |(k i : ℝ)| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Finset.mul_sum]

end ThetaTailBound

namespace ThetaTailBound

theorem bounds_of_theta_level_threshold_le {g d M : ℕ} (hM : thetaLevelThreshold4 g d ≤ M) :
    4 * (g : ℝ) ^ 2 * (g + 1)! ≤ M ∧ ((d : ℝ) + 4 * g + 2) * (4 * (g + 1)!) ≤ M ∧
      8 * ((d : ℝ) + 1) * (g + 1)! ≤ M ∧ (1 : ℝ) ≤ M := by
  have hK : (1 : ℝ) ≤ (g + 1)! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP : 4 * (4 * (g + d) + 15) ≤ 2 ^ (4 * (g + d + 4)) := by
    have h1 := Nat.lt_two_pow_self (n := 4 * (g + d) + 14)
    have h2 : 2 ^ (4 * (g + d + 4)) = 4 * 2 ^ (4 * (g + d) + 14) := by
      rw [show 4 * (g + d + 4) = 2 + (4 * (g + d) + 14) by ring, pow_add]
      norm_num
    rw [h2]
    linarith
  have hQ : 4 * g ^ 2 ≤ 2 ^ (4 * (g + d + 4)) := by
    have h1 : g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 2
    have h3 : 2 ^ (g * 2 + 2) ≤ 2 ^ (4 * (g + d + 4)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← pow_mul] at h1
    rw [pow_add] at h3
    linarith
  have hMLower : (2 : ℝ) ^ (4 * (g + d + 4)) * (g + 1)! ≤ M := by
    have := hM
    unfold thetaLevelThreshold4 at this
    exact_mod_cast this
  have hA : (4 * (4 * ((g : ℝ) + d) + 15)) * (g + 1)! ≤ M :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hP) (by positivity)) hMLower
  have hga : 4 * (g : ℝ) ^ 2 * (g + 1)! ≤ M :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (by positivity)) hMLower
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hgFactNonneg : 0 ≤ (g : ℝ) * (g + 1)! := mul_nonneg hg0 (by positivity)
  have hdFactNonneg : 0 ≤ (d : ℝ) * (g + 1)! := mul_nonneg hdNonneg (by positivity)
  refine ⟨hga, by linarith, by linarith, by linarith⟩

theorem norm_sectionTerm_le {g d M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ} {B : ℝ}
    {v v' : Fin g → ℝ} (hτ : IsSiegelReduced3 τ) (hM : thetaLevelThreshold4 g d ≤ M) (hWitness : ∀ j, |v j| ≤ 1) (hv' : ∀ j, |v' j| ≤ 1)
    (hF : ∀ x x', ‖F x x'‖ ≤ B * (1 + M * (∑ j, |x j| + ∑ j, |x' j|)) ^ d) (hB : 0 ≤ B)
    (k : (Fin g → ℤ) × (Fin g → ℤ)) : ‖weightedSectionTerm M τ F v v' k‖ ≤
      B * (8 * (d + 1) * (g + 1)!) ^ d * Real.exp M * ‖thetaExpTerm τ 0 v * thetaExpTerm τ 0 v'‖ *
        Real.exp (-(2 * ((M : ℝ) ^ 2 / (4 * (g + 1)!)) * (∑ i, |(k.1 i : ℝ)| + ∑ i, |(k.2 i : ℝ)|))) := by
  obtain ⟨hga, -, haM, hM1⟩ := bounds_of_theta_level_threshold_le hM
  have hK : (0 : ℝ) < (g + 1)! := by exact_mod_cast Nat.factorial_pos (g + 1)
  have hK1 : (1 : ℝ) ≤ (g + 1)! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hgLeFact : (g : ℝ) ≤ (g + 1)! := by exact_mod_cast (Nat.le_succ g).trans (Nat.self_le_factorial (g + 1))
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hMPos10 : (0 : ℝ) ≤ M := by linarith
  have hx := sum_abs_shift_le hMPos10 hWitness k.1
  have hx' := sum_abs_shift_le hMPos10 hv' k.2
  have hg1 := form_add_lattice_le hτ hga hWitness k.1
  have hg2 := form_add_lattice_le hτ hga hv' k.2
  have hFShift := hF (fun i => v i + M * k.1 i) (fun i => v' i + M * k.2 i)
  have hS1 : 0 ≤ ∑ i, |(k.1 i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hS2 : 0 ≤ ∑ i, |(k.2 i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [weightedSectionTerm, norm_mul, norm_mul, norm_theta_term_zero, norm_theta_term_zero, norm_mul,
    norm_theta_term_zero, norm_theta_term_zero]
  generalize ∑ i, |(k.1 i : ℝ)| = S1 at *
  generalize ∑ i, |(k.2 i : ℝ)| = s2Term at *
  generalize ((g + 1)! : ℝ) = K at *
  generalize hL : (M : ℝ) ^ 2 / (4 * K) = L at *
  have hLK : L * (4 * K) = (M : ℝ) ^ 2 := by rw [← hL]; field_simp
  have hLNonneg : 0 ≤ L := by rw [← hL]; positivity
  generalize hY : (M : ℝ) * (∑ j, |v j + M * k.1 j| + ∑ j, |v' j + M * k.2 j|) = Y at hFShift
  have hYNonneg : 0 ≤ Y := by
    rw [← hY]
    exact mul_nonneg hMPos10 (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hYBound : Y ≤ M * (2 * g + M * (S1 + s2Term)) := by
    rw [← hY]
    exact mul_le_mul_of_nonneg_left (by linarith) hMPos10
  have hOneLeScale : 1 ≤ 8 * ((d : ℝ) + 1) * K := by nlinarith
  have hHeightPow := one_add_pow_le_mul_exp hYNonneg hOneLeScale d
  have hExpProd : d * Y / (8 * ((d : ℝ) + 1) * K) ≤ M + L * (S1 + s2Term) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have e : (M + L * (S1 + s2Term) / 2) * (8 * ((d : ℝ) + 1) * K) =
        8 * (d + 1) * K * M + (d + 1) * (S1 + s2Term) * (L * (4 * K)) := by ring
    rw [e, hLK]
    have t0 := mul_le_mul_of_nonneg_right hgLeFact hdNonneg
    have t1 : (g : ℝ) * d ≤ 4 * (d + 1) * K := by linarith
    have t2 := mul_le_mul_of_nonneg_right t1 hMPos10
    have hScaledBound := mul_le_mul_of_nonneg_left hYBound hdNonneg
    have hMSqNonneg := mul_nonneg (sq_nonneg (M : ℝ)) (add_nonneg hS1 hS2)
    linarith
  have hFa : ‖F (fun i => v i + M * k.1 i) (fun i => v' i + M * k.2 i)‖ ≤
      B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp (d * Y / (8 * ((d : ℝ) + 1) * K)) := by
    rw [mul_assoc]
    exact hFShift.trans (mul_le_mul_of_nonneg_left hHeightPow hB)
  have key : d * Y / (8 * ((d : ℝ) + 1) * K) + -(Real.pi * imaginaryQuadForm τ fun i => v i + M * k.1 i) +
      -(Real.pi * imaginaryQuadForm τ fun i => v' i + M * k.2 i) ≤
      M + -(Real.pi * imaginaryQuadForm τ v) + -(Real.pi * imaginaryQuadForm τ v') + -(2 * L * (S1 + s2Term)) := by
    have hLSNonneg : 0 ≤ L * (S1 + s2Term) := mul_nonneg hLNonneg (add_nonneg hS1 hS2)
    have f1 := mul_le_mul_of_nonneg_left hg1 Real.pi_pos.le
    have f2 := mul_le_mul_of_nonneg_left hg2 Real.pi_pos.le
    have hPiNonneg := mul_nonneg (by linarith [Real.pi_gt_three] : (0 : ℝ) ≤ Real.pi - 3) hLSNonneg
    linarith
  have hBScaleNonneg : 0 ≤ B * (8 * ((d : ℝ) + 1) * K) ^ d := mul_nonneg hB (by positivity)
  calc _ ≤ B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp (d * Y / (8 * ((d : ℝ) + 1) * K)) *
        Real.exp (-(Real.pi * imaginaryQuadForm τ fun i => v i + M * k.1 i)) *
        Real.exp (-(Real.pi * imaginaryQuadForm τ fun i => v' i + M * k.2 i)) := by gcongr
    _ = B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp (d * Y / (8 * ((d : ℝ) + 1) * K) +
        -(Real.pi * imaginaryQuadForm τ fun i => v i + M * k.1 i) + -(Real.pi * imaginaryQuadForm τ fun i => v' i + M * k.2 i)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ B * (8 * ((d : ℝ) + 1) * K) ^ d *
        Real.exp (M + -(Real.pi * imaginaryQuadForm τ v) + -(Real.pi * imaginaryQuadForm τ v') + -(2 * L * (S1 + s2Term))) := by
        gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring

end ThetaTailBound

open ThetaTailBound in
theorem thetaTailBound_holds : ThetaTailBound := by
  intro g d M τ F B v v' hτ hM hWitness hv' hF
  obtain ⟨-, hA, haM, hM1⟩ := bounds_of_theta_level_threshold_le hM
  have hK : (0 : ℝ) < (g + 1)! := by exact_mod_cast Nat.factorial_pos (g + 1)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hB : 0 ≤ B := by
    have h := hF 0 0
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, add_zero, mul_zero, one_pow, mul_one] at h
    exact (norm_nonneg _).trans h
  have hTermBound := norm_sectionTerm_le hτ hM hWitness hv' hF hB
  have hθ : 0 ≤ ‖thetaExpTerm τ 0 v * thetaExpTerm τ 0 v'‖ := norm_nonneg _
  generalize ((g + 1)! : ℝ) = K at *
  generalize hL : (M : ℝ) ^ 2 / (4 * K) = L at hTermBound
  generalize ‖thetaExpTerm τ 0 v * thetaExpTerm τ 0 v'‖ = θ at *
  have hLLower : ((d : ℝ) + 4 * g + 2) * M ≤ L := by
    rw [← hL, le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ M)
    rw [sq]
    linarith
  have hOneLeL : 1 ≤ L := by nlinarith
  set C := B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp M * θ with hC
  have hCNonneg : 0 ≤ C := by positivity
  have hs := summable_exp_neg_l1_shift (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at hs
  have hw := Summable.mul_of_nonneg hs.1 hs.1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hTsumBound : ∑' k : (Fin g → ℤ) × (Fin g → ℤ), Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|) ≤
      4 ^ g * 4 ^ g := by
    rw [← hs.1.tsum_mul_tsum hs.1 hw]
    exact mul_le_mul hs.2 hs.2 (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
  have hExpProd : ∀ k : (Fin g → ℤ) × (Fin g → ℤ), Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|) =
      Real.exp (-(∑ i, |(k.1 i : ℝ)| + ∑ i, |(k.2 i : ℝ)|)) := fun k => by rw [← Real.exp_add]; ring_nf
  have hTermDecay : ∀ k, ‖weightedSectionTerm M τ F v v' k‖ ≤
      C * (Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|)) := fun k => by
    refine (hTermBound k).trans ?_
    rw [hExpProd]
    have hS : 0 ≤ ∑ i, |(k.1 i : ℝ)| + ∑ i, |(k.2 i : ℝ)| :=
      add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    gcongr
    nlinarith
  refine ⟨Summable.of_norm_bounded (hw.mul_left C) hTermDecay, ?_⟩
  have htail : ∀ k : (Fin g → ℤ) × (Fin g → ℤ), ‖if k = 0 then 0 else weightedSectionTerm M τ F v v' k‖ ≤
      C * Real.exp (-L) * (Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|)) := fun k => by
    split_ifs with hk
    · rw [norm_zero]; positivity
    · refine (hTermBound k).trans ?_
      rw [hExpProd, mul_assoc C, ← Real.exp_add]
      have hS1 : 0 ≤ ∑ i, |(k.1 i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hS2 : 0 ≤ ∑ i, |(k.2 i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hS : 1 ≤ ∑ i, |(k.1 i : ℝ)| + ∑ i, |(k.2 i : ℝ)| := by
        by_cases h1 : k.1 = 0
        · have h2 : k.2 ≠ 0 := fun h2 => hk (Prod.ext h1 h2)
          linarith [one_le_sum_abs_of_ne_zero h2]
        · linarith [one_le_sum_abs_of_ne_zero h1]
      gcongr
      nlinarith
  refine (tsum_of_norm_bounded ((hw.mul_left (C * Real.exp (-L))).hasSum) htail).trans ?_
  rw [tsum_mul_left]
  have e1 : (8 * ((d : ℝ) + 1) * K) ^ d ≤ Real.exp (d * M) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (haM.trans (by linarith [Real.add_one_le_exp (M : ℝ)])) d
  have hFourLeExp : (4 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp 1
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have e2 : (4 : ℝ) ^ g * 4 ^ g ≤ Real.exp (4 * g) := by
    have h : (4 : ℝ) ^ g ≤ Real.exp (g * 2) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) hFourLeExp g
    calc (4 : ℝ) ^ g * 4 ^ g ≤ Real.exp (g * 2) * Real.exp (g * 2) := mul_le_mul h h (by positivity) (by positivity)
      _ = Real.exp (4 * g) := by rw [← Real.exp_add]; ring_nf
  have hExpBound : Real.exp (d * M) * Real.exp M * Real.exp (-L) * Real.exp (4 * g) ≤ Real.exp (-M) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc C * Real.exp (-L) * ∑' k : (Fin g → ℤ) × (Fin g → ℤ),
        Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|)
      ≤ C * Real.exp (-L) * (4 ^ g * 4 ^ g) := by gcongr
    _ ≤ B * θ * (Real.exp (d * M) * Real.exp M * Real.exp (-L) * Real.exp (4 * g)) := by
        rw [hC]
        have hBThetaNonneg : 0 ≤ B * θ := mul_nonneg hB hθ
        have := mul_le_mul e1 e2 (by positivity) (by positivity)
        calc B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp M * θ * Real.exp (-L) * (4 ^ g * 4 ^ g)
            = B * θ * (Real.exp M * Real.exp (-L)) * ((8 * ((d : ℝ) + 1) * K) ^ d * (4 ^ g * 4 ^ g)) := by ring
          _ ≤ B * θ * (Real.exp M * Real.exp (-L)) * (Real.exp (d * M) * Real.exp (4 * g)) := by gcongr
          _ = _ := by ring
    _ ≤ B * θ * Real.exp (-M) := by gcongr
    _ = B * Real.exp (-M) * θ := by ring

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.HarmonicSeparation
