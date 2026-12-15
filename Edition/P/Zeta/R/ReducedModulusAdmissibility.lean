/- Reading edition
Proves that the lower scale parameter is at least one and deduces that every copy frame's
reduced modulus defines an admissible extension once the local cover satisfies sufficient
bounds.
-/

module

public import P.Zeta.C.CopyFrameShiftedGatherDefinitions

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameShift.CopyFramePrelims
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem one_le_scale_lo (E : ZeroDensityData2 L) : 1 ≤ E.sc.lo := by
  obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.width_params_exist
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeBeta : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
  have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := by nlinarith
  exact le_trans (one_le_pow₀ hOneLeBetaT) hlo

theorem exists_bound_admissible_extension : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, ZetaTheory.IsAdmissibleExtension E.w E.sc F.m F.q₁ := by
  refine ⟨0, fun E _ F => ?_⟩
  have hScaleAux := one_le_scale_lo E
  have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have h := E.hLoLower
    unfold ZeroDensityData2.Υ
    push_cast
    exact h
  have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hOneLeQOne : 1 ≤ F.q₁ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hQOneLeQ : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have hQuotientUpper : F.q < (F.q₁ + 1) * E.Υ := by
    rw [F.q₁_eq]
    have h1 := Nat.div_add_mod F.q E.Υ
    have h2 := Nat.mod_lt F.q (show 0 < E.Υ by omega)
    nlinarith
  have hadm := F.adm
  unfold ZetaTheory.IsAdmissibleExtension at hadm ⊢
  obtain ⟨-, hAdmRight⟩ := hadm
  obtain ⟨hSideLeft, -, -⟩ := F.side
  refine ⟨?_, ?_⟩
  · have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast hQuotientUpper
    have hOneLeQOneReal : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast hOneLeQOne
    have hOneLeUpsilonReal : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hOneLeUpsilon
    have hLoLeUpsilon : E.sc.lo ≤ E.Υ := by nlinarith
    rcases le_or_gt (E.sc.Y ^ F.m) 0 with ha | ha
    · have h := mul_le_mul_of_nonneg_right ha (le_trans zero_le_one hScaleAux)
      linarith
    · rcases Nat.lt_or_ge E.Υ 2 with hUpsilonCase | hUpsilonCase
      · have hUpsilonEqOne : E.Υ = 1 := by omega
        have hQOneEqQ : F.q₁ = F.q :=  by rw [F.q₁_eq, hUpsilonEqOne, Nat.div_one]
        rw [hUpsilonEqOne] at hSideLeft hLoLeUpsilon
        rw [hQOneEqQ]
        push_cast at hSideLeft hLoLeUpsilon
        have h := mul_le_mul_of_nonneg_left hLoLeUpsilon ha.le
        linarith
      · have hTwoLeUpsilonReal : (2 : ℝ) ≤ E.Υ := by exact_mod_cast hUpsilonCase
        set a := E.sc.Y ^ F.m with hAEq6
        set u : ℝ := (E.Υ : ℝ) with hu
        set k : ℝ := (F.q₁ : ℝ) with hk
        have h1 : a * u ^ 3 < k + 1 := by
          by_contra hc
          push_neg at hc
          have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ u by linarith)
          nlinarith
        have h2 : 4 * u ≤ u ^ 3 := by
          have hu2 : 4 ≤ u ^ 2 := by nlinarith
          have h := mul_le_mul_of_nonneg_left hu2 (by linarith : (0 : ℝ) ≤ u)
          calc 4 * u = u * 4 := by ring
            _ ≤ u * u ^ 2 := h
            _ = u ^ 3 := by ring
        have h3 : a * E.sc.lo ≤ a * u :=    mul_le_mul_of_nonneg_left hLoLeUpsilon ha.le
        have h4 : a * (4 * u) ≤ a * u ^     3 := mul_le_mul_of_nonneg_left h2 ha.le
        nlinarith
  · have hQOnePos : (0 : ℝ) < F.q₁ := by exact_mod_cast hOneLeQOne
    have hLogQOneLeLogQ : Real.log F.q₁ ≤ Real.log F.q := Real.log_le_log hQOnePos (by exact_mod_cast hQOneLeQ)
    exact le_trans (mul_le_mul_of_nonneg_left hLogQOneLeLogQ (Nat.cast_nonneg _)) hAdmRight

end ZetaTheory.ZeroDensityData2.CopyFrameShift.CopyFramePrelims

end
