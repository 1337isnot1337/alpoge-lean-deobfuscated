/- Reading edition
Proves an exponential lower bound for the theta gradient determinant on reduced period
matrices at large even levels, by level doubling, unit-modulus phases and a dominant-term
estimate.
-/

import P.AbelianHeights.M.ModularThetaFormInterfaces
import P.Periods.S.ShiftedThetaWronskianLowerBound

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open PeriodLatticeRealization Transcendence.K Matrix Complex ArithmeticCore.V.Vojta

def nonvanishingLevel (g : ℕ) : ℕ := 2 * PeriodLatticeRealization.reductionConstant g + 64 * g ^ 3

namespace GradientDetLowerBound

variable {g : ℕ}

def doubleCharacteristic {N : ℕ} (b : ThetaCharacteristic g N) : EvenChar g (2 * N) :=
  ⟨(fun i => ⟨2 * b.1 i, by have := (b.1 i).isLt; omega⟩, fun i => ⟨2 * b.2 i, by have := (b.2 i).isLt; omega⟩),
    fun i => ⟨even_two_mul _, even_two_mul _⟩⟩

theorem theta_doubled_level {N : ℕ} (s : Multiset (Fin g)) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (b : ThetaCharacteristic g N) : weightedThetaSeries2 s (2 * N) Ω z (doubleCharacteristic b).1 = weightedThetaSeries2 s N Ω z b := by
  simp [weightedThetaSeries2, doubleCharacteristic, mul_div_mul_left]

theorem gaussianPhase_eq_thetaTerm (Ω : Matrix (Fin g) (Fin g) ℂ) (s u : Fin g → ℝ) :
    gaussianPhase Ω s u = thetaExpTerm Ω (hcLe2 s) u := by
  rw [gaussianPhase, thetaExpTerm, ex]
  congr 1
  have e : hcLe2 u = fun j => (u j : ℂ) := rfl
  rw [e]
  ring

theorem gradient_eval_eq_phase_mul {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : LayeredIndex (Fin g) N) (j : Fin g) :
    weightedThetaConstant Ω (point2 b) (fun x => (x j : ℂ)) = ex (-(hcLe2 (point2 b).1 ⬝ᵥ hcLe2 (point2 b).2)) * weightedThetaSeries2 {j} N Ω 0 b := by
  rw [weightedThetaConstant, latticeThetaSum, weightedThetaSeries2, weightedShiftedThetaSum]
  congr 1
  refine tsum_congr fun n => ?_
  have hu : (fun i => (point2 b).1 i + ((1 : ℕ) : ℝ) * (n i : ℝ)) = fun i => (n i : ℝ) + ((b.1 i : ℕ) : ℝ) / N := by
    funext i
    simp only [point2, Nat.cast_one, one_mul]
    ring
  have hz : (fun i => (0 : Fin g → ℂ) i + ((b.2 i : ℕ) : ℂ) / N) = hcLe2 (point2 b).2 := by
    funext i
    simp [point2, hcLe2]
  rw [hu, hz, gaussianPhase_eq_thetaTerm]
  congr 1
  simp [multisetMonomial]

theorem norm_phase_eq_one3 (a b : Fin g → ℝ) : ‖ex (-(hcLe2 a ⬝ᵥ hcLe2 b))‖ = 1 := by
  have : hcLe2 a ⬝ᵥ hcLe2 b = ((a ⬝ᵥ b : ℝ) : ℂ) := by simp [dotProduct, hcLe2]
  rw [this, ex, Complex.norm_exp]
  simp

theorem exists_large_gradient_det {Ω : Matrix (Fin g) (Fin g) ℂ} {N : ℕ} (h : IsSiegelReduced3 Ω) (hN : PeriodLatticeRealization.reductionConstant g ≤ N) :
    ∃ I : Fin g → LayeredIndex (Fin g) N, 1 / 2 * (1 / N : ℝ) ^ g *
      Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * PeriodLatticeRealization.imaginaryTrace2 Ω)) ≤
        ‖(of fun k j => weightedThetaConstant Ω (point2 (I k)) fun x => (x j : ℂ)).det‖ := by
  have N₂ : 2 ≤ N := le_trans (by
    have := (g + 2).factorial_pos
    have : 0 < 2 ^ g := by positivity
    rw [PeriodLatticeRealization.reductionConstant, pow_add]
    nlinarith) hN
  have := NeZero.mk (show N ≠ 0 by omega)
  have N₃ : (2 : ℝ) ≤ N := by exact_mod_cast N₂
  have N₀ : (0 : ℝ) < N := by linarith
  let m : Fin g → Fin g → ℤ := fun k => Pi.single k 1
  let v : Fin g → Fin g → ℝ := fun k i => (m k i : ℝ) / N
  have hVBound : ∀ k i, |v k i| ≤ 2 / N := fun k i => by
    simp only [v, m, Pi.single_apply]
    rw [abs_div, abs_of_pos N₀]
    gcongr
    split_ifs <;> norm_num
  have hp : ∀ j : Fin g, IsExpBounded2 fun x : Fin g → ℝ => (x j : ℂ) := fun j => exp_bound_option_coord (some j)
  choose c hc hc' using fun k => exists_coeffs_sum_weightedTheta_eq_latticeSum (NeZero.ne N) 0 (m k)
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at hc'
  let A : Matrix (LayeredIndex (Fin g) N) (Fin g) ℂ := of fun b j => weightedThetaConstant Ω (point2 b) fun x => (x j : ℂ)
  obtain ⟨I, hI⟩ := Finite.exists_max fun I : Fin g → LayeredIndex (Fin g) N => ‖(A.submatrix I id).det‖
  let γ := fun k => gaussianPhase Ω 0 (v k)
  have γ₀ : ∀ k, γ k ≠ 0 := fun k => ex_ne_zero2 _
  let B : Matrix (Fin g) (Fin g) ℂ := of fun k j => (of c * A) k j / γ k
  let S : Matrix (Fin g) (Fin g) ℂ := of fun k j => (v k j : ℂ)
  have hS : ‖S.det‖ = (1 / N) ^ g := by
    have e : S = (1 / (N : ℂ)) • (1 : Matrix (Fin g) (Fin g) ℂ) := by
      ext k j
      rcases eq_or_ne k j with rfl | hkj
      · simp [S, v, m]
      · simp [S, v, m, hkj, hkj.symm, Matrix.one_apply, Pi.single_apply]
    rw [e, det_smul, det_one, mul_one, norm_pow, Fintype.card_fin]
    simp
  have hB := norm_det_sub_det_le (A := S) (B := B) (δ := Real.exp (-((g + 2) * N))) (fun k j => by
      have := (hVBound k j).trans ((div_le_one N₀).2 N₃)
      simpa [S, Complex.norm_real] using this)
    (fun k j => by
      have e := h.norm_weighted_theta_tail_le hN (hVBound k) (hp j) 0
      rw [← hc' k Ω _ _ h.four_point_height_bound (hp j)] at e
      simp only [B, S, A, of_apply, mul_apply]
      rwa [div_sub' (γ₀ k), norm_div, div_le_iff₀ (norm_pos_iff.2 (γ₀ k)), mul_comm (γ k)])
    (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  simp only [Fintype.card_fin] at hB
  have hB' : 1 / 2 * (1 / N : ℝ) ^ g ≤ ‖B.det‖ := by
    have e₁ := scaled_det_error_le_one hN
    have hNPowPos : (0 : ℝ) < N ^ g := pow_pos N₀ g
    have f₁ : (g.factorial : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ g)
    have f₂ : (2 : ℝ) ^ g ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ g)
    have f₃ : (g : ℝ) ≤ g + 1 := by linarith
    have hδ : 0 ≤ Real.exp (-((g + 2) * N)) := (Real.exp_pos _).le
    have f₄ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤
        (g + 1).factorial * ((g + 1) * 2 ^ (g + 1) * Real.exp (-((g + 2) * N))) := by gcongr
    have f₅ : (g.factorial : ℝ) * (g * 2 ^ g * Real.exp (-((g + 2) * N))) ≤ 1 / 2 * (1 / N : ℝ) ^ g := by
      rw [_root_.one_div_pow, mul_one_div, le_div_iff₀ hNPowPos]
      nlinarith [mul_le_mul_of_nonneg_right f₄ hNPowPos.le]
    have e₂ := norm_sub_norm_le S.det B.det
    rw [norm_sub_rev, hS] at e₂
    linarith
  have hγ : Real.exp (-(4 * Real.pi * g * g ^ 2 / N ^ 2 * PeriodLatticeRealization.imaginaryTrace2 Ω)) ≤ ‖∏ k, γ k‖ := by
    simp only [norm_prod, γ, norm_theta_kernel, ← Real.exp_sum, Real.exp_le_exp]
    refine le_trans ?_ (Finset.sum_le_sum fun k _ =>
      neg_le_neg (mul_le_mul_of_nonneg_left (h.quadratic_le_of_coord_bound (hVBound k)) Real.pi_pos.le))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have e : (of c * A).det = (∏ k, γ k) * B.det := by
    rw [← det_mul_column]
    congr 1
    ext k j
    simp only [B, of_apply, mul_div_cancel₀ _ (γ₀ k)]
  have le := norm_det_mul_le_of_row_sum_le_one (of c) A hc hI (norm_nonneg _)
  rw [e, norm_mul, mul_comm] at le
  exact ⟨I, (mul_le_mul hB' hγ (Real.exp_pos _).le (norm_nonneg _)).trans le⟩

theorem norm_gradient_det_eq {N : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (I : Fin g → LayeredIndex (Fin g) N) :
    ‖(of fun k j => weightedThetaConstant Ω (point2 (I k)) fun x => (x j : ℂ)).det‖ = ‖gradientThetaDet N Ω I‖ := by
  have e : (of fun k j => weightedThetaConstant Ω (point2 (I k)) fun x => (x j : ℂ)) =
      of fun k j => ex (-(hcLe2 (point2 (I k)).1 ⬝ᵥ hcLe2 (point2 (I k)).2)) * (of fun k j => weightedThetaSeries2 {j} N Ω 0 (I k)) k j := by
    ext k j
    simp only [of_apply, gradient_eval_eq_phase_mul]
  rw [e, det_mul_column, norm_mul, norm_prod, gradientThetaDet]
  simp [norm_phase_eq_one3]

end GradientDetLowerBound

theorem nonvanishingLevel_le_iterate {G : ℕ → ℕ} (h : Good G) (g : ℕ) : nonvanishingLevel g ≤ G^[50] g := by
  have h0 : g ≤ G^[2] g := h.le_growth_iterate 2 g
  have h4 : 4 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_iterate g)
  have hSixtyFourLe : 64 ≤ G^[2] g := le_trans (by norm_num) (h.thousand_le_iterate g)
  have a₁ : g + 4 ≤ G^[3] g := h.val_add_le h0 h4
  have a₂ : 2 ^ (g + 4) ≤ G^[4] g := h.two_pow_le_growth a₁
  have b₁ : g + 2 ≤ G^[3] g := h.val_add_le h0 (le_trans (by norm_num) h4)
  have b₂ : (g + 2).factorial ≤ G^[4] g := h.factorial_le_growth b₁
  have c₁ : PeriodLatticeRealization.reductionConstant g ≤ G^[5] g := h.val_prod_le_add a₂ b₂
  have c₂ : 2 * PeriodLatticeRealization.reductionConstant g ≤ G^[6] g := h.val_prod_le_add (h.up (le_trans (by norm_num) h4) (by norm_num)) c₁
  have d₁ : g ^ 3 ≤ G^[3] g := h.twice_pow_le h0 (le_trans (by norm_num) h4)
  have d₂ : 64 * g ^ 3 ≤ G^[4] g := h.val_prod_le_add (h.up hSixtyFourLe (by norm_num)) d₁
  have e₁ : nonvanishingLevel g ≤ G^[7] g := h.val_add_le c₂ (h.up d₂ (by norm_num))
  exact h.up e₁ (by norm_num)

open GradientDetLowerBound in
theorem gradient_det_lower_bound : GradientDetLowerBound nonvanishingLevel := by
  intro g M hM h4
  obtain ⟨N, rfl⟩ : 2 ∣ M := (by norm_num : 2 ∣ 4).trans h4
  have hN : PeriodLatticeRealization.reductionConstant g ≤ N := by
    have : 2 * PeriodLatticeRealization.reductionConstant g ≤ 2 * N := le_trans (Nat.le_add_right _ _) hM
    omega
  have hN₀ : (0 : ℝ) < N := by
    have : 0 < PeriodLatticeRealization.reductionConstant g := by unfold PeriodLatticeRealization.reductionConstant; positivity
    exact_mod_cast (show 0 < N by omega)
  refine ⟨1 / 2 * (1 / N : ℝ) ^ g, by positivity, fun Ω hOmega => ?_⟩
  obtain ⟨I, hI⟩ := exists_large_gradient_det hOmega hN
  refine ⟨fun k => doubleCharacteristic (I k), le_trans ?_ (hI.trans_eq ?_)⟩
  · have hT : 0 ≤ PeriodLatticeRealization.imaginaryTrace2 Ω := Finset.sum_nonneg fun i _ => le_trans (by norm_num) (hOmega.imLower i)
    have hl : (64 : ℝ) * g ^ 3 ≤ nonvanishingLevel g := by
      unfold nonvanishingLevel
      push_cast
      linarith [(by positivity : (0 : ℝ) ≤ 2 * (PeriodLatticeRealization.reductionConstant g : ℝ))]
    have hr : 4 * Real.pi * g * g ^ 2 / N ^ 2 ≤ (nonvanishingLevel g : ℝ) / ((2 * N : ℕ) : ℝ) ^ 2 := by
      rw [show ((2 * N : ℕ) : ℝ) = 2 * N by push_cast; ring, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (N : ℝ)),
        mul_nonneg (sub_nonneg.2 Real.pi_le_four) (mul_nonneg (pow_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) 3)
          (sq_nonneg (N : ℝ)))]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    exact mul_le_mul_of_nonneg_right hr hT
  · rw [norm_gradient_det_eq]
    simp only [gradientDet, gradientThetaDet, Function.comp_apply, theta_doubled_level]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
