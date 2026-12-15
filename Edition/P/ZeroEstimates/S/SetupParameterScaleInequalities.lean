/- Reading edition
Derives five numeric scale inequalities for modular setup parameters, bounding reciprocals
of the height and prime-multiplied representatives by 4 T⁻⁴⁰ and bounding the
log-cardinality of ZMod (h D α) by the base scale.
-/

module

public import P.ZeroEstimates.S.ScaledFactorizationDataExistence

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory

variable {w : Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → RectangleRepresentation g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem shift_scale_and_modulus_bounds (ST : FactorizationScaleData w sc g S hi q J P s cS) (hq : ∀ α, Real.log (q α) ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ 1 / (ST.h : ℝ) ≤ 4 * (sc.T ^ 40)⁻¹ ∧ 2 / (ST.h : ℝ) ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (ZMod (ST.h * ST.D α))) ≤ ST.scale10.T) ∧
      ∀ α (d : ZMod (ST.h * ST.D α)), |(((-((P : ℤ) * (d.val : ℤ))) : ℤ) : ℝ)| ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTPowFortyPos : 0 < sc.T ^ 40 := pow_pos hTPos 40
  have hh : sc.T ^ 40 ≤ (ST.h : ℝ) := ST.hPowLeH
  have hinv : (ST.h : ℝ)⁻¹ ≤ (sc.T ^ 40)⁻¹ := inv_anti₀ hTPowFortyPos hh
  have hInvT40Nonneg : 0 ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.mpr hTPowFortyPos.le
  have hP : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
  have hInvMulPow : (sc.T ^ 40)⁻¹ * sc.T ^ 41 = sc.T := by
    rw [show sc.T ^ 41 = sc.T ^ 40 * sc.T by ring, ← mul_assoc, inv_mul_cancel₀ hTPowFortyPos.ne', one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hT40Ge16 : (16 : ℝ) ≤ sc.T ^ 40 :=
      calc (16 : ℝ) ≤ sc.T := by linarith
        _ ≤ sc.T ^ 40 := le_self_pow₀ hOneLeT (by norm_num)
    have : (sc.T ^ 40)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hT40Ge16
    linarith
  · rw [one_div]; linarith
  · rw [div_eq_mul_inv]; linarith
  · intro α
    rw [ZMod.card, ST.hFieldsEq.2.2.2.2]
    have hpos : (0 : ℝ) < ((ST.h * ST.D α : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.h * ST.D α))
    have hle : ((ST.h * ST.D α : ℕ) : ℝ) ≤ (q α : ℝ) := by
      have h1 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ hOneLeT
      have h2 : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
      calc ((ST.h * ST.D α : ℕ) : ℝ) = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by push_cast; ring
        _ ≤ (P : ℝ) * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
        _ = (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.hScaledDLeQ α
    have hLogLe : Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤ Real.log (q α) := Real.log_le_log hpos hle
    linarith [hq α]
  · intro α d
    have hdValLeHD : (d.val : ℝ) ≤ (ST.h : ℝ) * ST.D α := by
      have := (ZMod.val_lt d).le
      exact_mod_cast this
    have hX : (0 : ℝ) ≤ (P : ℝ) * ST.h * ST.D α := by positivity
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    calc (P : ℝ) * (d.val : ℝ) ≤ (P : ℝ) * ((ST.h : ℝ) * ST.D α) := by gcongr
      _ = (P : ℝ) * ST.h * ST.D α := by ring
      _ ≤ 4 * sc.T * ((P : ℝ) * ST.h * ST.D α) := by nlinarith
      _ = 4 * (sc.T ^ 40)⁻¹ * ((P : ℝ) * ST.h * ST.D α * sc.T ^ 41) := by
        rw [show 4 * (sc.T ^ 40)⁻¹ * ((P : ℝ) * ST.h * ST.D α * sc.T ^ 41) =
          4 * ((P : ℝ) * ST.h * ST.D α) * ((sc.T ^ 40)⁻¹ * sc.T ^ 41) by ring, hInvMulPow]
        ring
      _ ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by gcongr; exact ST.hScaledDLeQ α

end ZeroEstimates
