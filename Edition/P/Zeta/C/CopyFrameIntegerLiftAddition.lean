/- Reading edition
Bounds the exceptional rate where the integer lift of a reindexed copy differs from the
sum of the original and auxiliary lifts by τ/8.
-/

module
public import P.Zeta.C.CopyFrameShiftedGatherDefinitions
public import P.Zeta.G.GatherConcentrationEstimates
public import P.ZeroEstimates.M.ModularDigitCarryEstimates
public import P.ZeroEstimates.S.ShearPerturbationConeNormBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameGathering
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2.CopyFrameShift

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lift_reindexed_add_error_le : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ (F : E.CopyFrame) (j : Fin F.M),
    prob (fun o => E.w.galoisIntegerLift 1 (reindex2 F j) o ≠ E.w.galoisIntegerLift 1 F.X o + (1 : 𝓞 L) * E.w.galoisIntegerLift 1 (F.coords3 j) o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE F j => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hQPos : 0 < F.q := Nat.pos_of_ne_zero (NeZero.ne _)
  have hQOneLeQ : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have hQOneMulUpsilon : F.q₁ * E.Υ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_mul_le_self _ _
  have himp : ∀ o, E.w.galoisIntegerLift 1 (reindex2 F j) o ≠ E.w.galoisIntegerLift 1 F.X o + (1 : 𝓞 L) * E.w.galoisIntegerLift 1 (F.coords3 j) o →
      ∃ d ∈ (Finset.univ : Finset E.w.D), F.q - F.q₁ ≤ (F.X o d).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have hValAdd : ∀ d, (reindex2 F j o d).val = (F.X o d).val + (F.coords3 j o d).val := by
      intro d
      have h1 := hno d (Finset.mem_univ _)
      have h2 := ZMod.val_lt (F.coords3 j o d)
      simp only [reindex2, ZeroDensityData2.addLiftedResidues]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (F.coords3 j o d).val < F.q),
        Nat.mod_eq_of_lt (by omega)]
    simp only [Quantitative2.Setup2.galoisIntegerLift, ZeroEstimates.Field.lift2, hValAdd, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (ZeroEstimates.FrameShift.prob_mono10 himp).trans ?_
  refine (ZeroEstimates.Field.PairEstimates2.prob_exists_finset_le_sum _ _).trans ?_
  have hUX : Uniform2 F.X := nondegenerate_fst_of_pair (E' := fun ω k => F.coords3 k ω) F.exists_uniform_multiplier_of_lifts
  have hd : ∀ d, prob (fun o => F.q - F.q₁ ≤ (F.X o d).val) ≤ ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) := by
    intro d
    have hEvalNondeg : Uniform2 (fun o => F.X o d) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod F.q) d) :=
        fun y => ⟨fun _ => y, rfl⟩
      exact Uniform2.comp hUX (uniform_fibers_surjective_add_hom _ hs)
    have := ZeroEstimates.FrameShift.prob_le_val_le hEvalNondeg (F.q - F.q₁)
    rwa [Nat.sub_sub_self hQOneLeQ] at this
  refine (Finset.sum_le_sum fun d _ => hd d).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.width_params_exist.1
  obtain ⟨-, -, hTPowLeBeta, hBetaAux, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hc1 : 1 ≤ E.depth6 := le_trans (by norm_num) hcR
  have hTLeBeta : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) hTPowLeBeta
  have hBetaPos : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) hBetaAux
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.hLoLower
    simp only [ZeroDensityData2.Υ, Nat.cast_pow]
    exact this
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.primeBound
    have hPowLe := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have hZLeT : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have hQCastPos : (0 : ℝ) < (F.q : ℝ) := by exact_mod_cast hQPos
  have hUpsilonPos : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast hOneLeUpsilon
  have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have hBetaTSqLeUpsilon : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hlo 2).trans hY
  have hQRatioLeInvBetaTSq : ((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ) ≤ 1 / (E.g.β * E.sc.T) ^ 2 := by
    rw [div_le_div_iff₀ hQCastPos (by positivity)]
    have h1 : ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) ≤ (F.q : ℝ) := by exact_mod_cast hQOneMulUpsilon
    have h2 : ((F.q₁ : ℕ) : ℝ) * (E.g.β * E.sc.T) ^ 2 ≤ ((F.q₁ : ℕ) : ℝ) * (E.Υ : ℝ) :=
      mul_le_mul_of_nonneg_left hBetaTSqLeUpsilon (Nat.cast_nonneg _)
    linarith
  have hOneLeTauMulBeta : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ hBetaPos.le
    rwa [inv_mul_cancel₀ hBetaPos.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (((F.q₁ : ℕ) : ℝ) / ((F.q : ℕ) : ℝ))
      ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 2) :=
        mul_le_mul hD hQRatioLeInvBetaTSq (by positivity) (by linarith)
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have hTauPos : 0 < E.sc.τ := by nlinarith
        have h3 : E.sc.τ * (E.g.β * E.sc.T) ^ 2 = (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by ring
        rw [h3]
        have h4 : E.g.β * E.sc.T * E.sc.T ≤ (E.sc.τ * E.g.β) * (E.g.β * E.sc.T) * E.sc.T := by
          have := mul_le_mul_of_nonneg_right hOneLeTauMulBeta (by positivity : (0 : ℝ) ≤ E.g.β * E.sc.T * E.sc.T)
          nlinarith
        nlinarith

end ZetaTheory.ZeroDensityData2.CopyFrameGathering

end
