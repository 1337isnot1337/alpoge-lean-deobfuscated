/- Reading edition
Bounds the metric distance between a reduced gathered box sum of two jointly nondegenerate
modular variables and the reduction of the second summand by the square root of the
profile quadratic form plus an inverse-power error.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.G.GatheredRowAndSumNormBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_add_restrictedGather_combinedOutput_le : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (a s : GaloisWeightFamily L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → GaloisWeightFamily.On2 E.g m a → GaloisWeightFamily.On2 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → E.AdmissibleModulus m r E.top →
      ∀ (D : SampleDomain → ResidueVector E.w.D E.top) (W : SampleDomain → ResidueVector E.w.D (E.complementModulus E.υ)), Uniform2 (pair2 W D) →
        dist (E.restrictedGather a (E.complementModulus E.υ) W ⊞₂ E.restrictedGather s E.top D)
            (E.S.reduce2 (E.combinedOutput (fun _ : Unit => s) (fun _ => E.top) (fun _ => D))) ≤
          Real.sqrt (totalCrossEnergy m a a) + (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ExistenceBounds.norm_rows_sq_le_self_pairing_add (L := L)
  refine ⟨max (max c₀ (2 * k)) 7, ?_⟩
  intro E hE m r a s hm1 hMoment hmn ha hs hr hValid D W hDW
  have hBoundsAtCZero : E.withinBounds c₀ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hHundredLeZ
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hZT : E.Z ^ (max (max c₀ (2 * k)) 7) ≤ E.sc.T := hE.2.1
  have hTPos : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.hundred_le_T
  have hW : Uniform2 W := Locality.nondegenerate_fst_of_pair hDW
  have hsum : E.combinedOutput (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) = E.ℛ.evalOrZero s E.top D := by
    simp only [ZeroDensityData2.combinedOutput, coneSum, Finset.univ_unique, Finset.toList_singleton, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil, box_zero]
  rw [hsum]
  have hcR : 1 ≤ E.depth6 := le_trans (le_trans (by norm_num) (le_max_right _ _)) hE.1
  obtain ⟨⟨-, ⟨-, -, hBetaLowerBound, hLoLowerBound, -⟩⟩, -⟩ := E.width_params_exist
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeBeta : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT) hBetaLowerBound
  have hOneLeLo : (1 : ℝ) ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT)) hLoLowerBound
  have hP1 : 1 ≤ E.P := le_trans (by norm_num) E.primeBound
  have hUpsilonCastEqPow : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [ZeroDensityData2.Υ]
  have hLoLeUpsilon : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) := by
    rw [hUpsilonCastEqPow]; nlinarith [E.hLoLower]
  have hUpsilonPos : (0 : ℝ) < ((E.Υ : ℕ) : ℝ) := lt_of_lt_of_le one_pos (le_trans hOneLeLo hLoLeUpsilon)
  have hTopLeMulUpsilon : E.top ≤ E.complementModulus E.υ * E.Υ := by
    simp only [ZeroDensityData2.top, ZeroDensityData2.complementModulus, ZeroDensityData2.Υ, ← pow_add]
    exact Nat.pow_le_pow_right hP1 (by omega)
  have htop : ((E.top : ℕ) : ℝ) ≤ ((E.complementModulus E.υ : ℕ) : ℝ) * ((E.Υ : ℕ) : ℝ) := by exact_mod_cast hTopLeMulUpsilon
  have hLevelLeTop : E.complementModulus E.υ ≤ E.top := by
    simp only [ZeroDensityData2.top, ZeroDensityData2.complementModulus]
    exact Nat.pow_le_pow_right hP1 (Nat.sub_le _ _)
  have hYPowMulLoLe : E.sc.Y ^ m * E.sc.lo ≤ ((E.complementModulus E.υ : ℕ) : ℝ) := by
    have h1 := hValid.1
    have hFactorNonneg : (0 : ℝ) ≤ ((E.complementModulus E.υ : ℕ) : ℝ) := Nat.cast_nonneg _
    have hYPowMulUpsilonLe : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ≤ ((E.complementModulus E.υ : ℕ) : ℝ) := by
      by_contra hcon
      have := mul_lt_mul_of_pos_right (lt_of_not_ge hcon) hUpsilonPos
      nlinarith
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left hLoLeUpsilon hy) hYPowMulUpsilonLe
    · nlinarith
  have hCardMulLogLeT : (Fintype.card E.w.D : ℝ) * Real.log ((E.complementModulus E.υ : ℕ) : ℝ) ≤ E.sc.T := by
    have hOneLeP : (1 : ℝ) ≤ ((E.P : ℕ) : ℝ) := by exact_mod_cast hP1
    have hLogPNonneg : 0 ≤ Real.log ((E.P : ℕ) : ℝ) := Real.log_nonneg hOneLeP
    have hCardDNonneg : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) := Nat.cast_nonneg _
    have hlt : Real.log ((E.complementModulus E.υ : ℕ) : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((E.complementModulus E.υ : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (E.complementModulus E.υ))
      have h := Real.log_le_log hpos (show ((E.complementModulus E.υ : ℕ) : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast hLevelLeTop)
      refine le_trans h (le_of_eq ?_)
      simp only [ZeroDensityData2.top, Nat.cast_pow, Real.log_pow]
    have hdP : (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos hOneLeP) _) E.pow_le
    have hLogZLeZ : Real.log E.Z ≤ E.Z := by
      have := Real.add_one_le_exp (Real.log E.Z)
      rw [Real.exp_log hZPos] at this; linarith
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (pow_nonneg hZPos.le _))
    have hZLeZPowSix : E.Z ≤ E.Z ^ 6 := le_self_pow₀ hOneLeZ (by norm_num)
    have hZPowSevenLeT : E.Z ^ 7 ≤ E.sc.T := le_trans (pow_le_pow_right₀ hOneLeZ (le_max_right _ _)) hZT
    have hc0 : (0 : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card E.w.D : ℝ) * Real.log ((E.complementModulus E.υ : ℕ) : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlt hCardDNonneg
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := by
          apply mul_le_mul hceil (le_trans hdP hLogZLeZ) (mul_nonneg hCardDNonneg hLogPNonneg) (by positivity)
      _ ≤ E.Z ^ 7 := by nlinarith [pow_pos hZPos 6]
      _ ≤ E.sc.T := hZPowSevenLeT
  have hParametersValid : E.SizeParams m a (E.complementModulus E.υ) := ⟨hm1, hmn, hMoment, ha, hYPowMulLoLe, hCardMulLogLeT⟩
  have hn := hc₀ E hBoundsAtCZero m (E.complementModulus E.υ) a W hParametersValid hW
  have hd : dist (E.restrictedGather a (E.complementModulus E.υ) W ⊞₂ E.restrictedGather s E.top D) (E.S.reduce2 (E.ℛ.evalOrZero s E.top D)) ≤
      norm2 (E.restrictedGather a (E.complementModulus E.υ) W) := by
    have h := AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible (E.restrictedGather a (E.complementModulus E.υ) W) (E.restrictedGather s E.top D) 0 (E.restrictedGather s E.top D)
    rw [AuxiliaryTheory.MetricCone.zero_box, dist_self, add_zero] at h
    exact h
  refine le_trans hd ?_
  have hε0 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos hZPos _)
  have hTRelation : E.sc.T⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    apply inv_anti₀ (pow_pos hZPos _)
    refine le_trans (pow_le_pow_right₀ hOneLeZ ?_) hZT
    exact le_trans (by omega) (le_trans (le_max_right c₀ (2 * k)) (le_max_left _ _))
  have hConstructionResult := AuxiliaryTheory.MetricCone.normOf_nonneg (E.restrictedGather a (E.complementModulus E.υ) W)
  have hS0 : 0 ≤ Real.sqrt (totalCrossEnergy m a a) := Real.sqrt_nonneg _
  have hG : totalCrossEnergy m a a ≤ Real.sqrt (totalCrossEnergy m a a) ^ 2 := by
    rcases le_or_gt 0 (totalCrossEnergy m a a) with h | h
    · rw [Real.sq_sqrt h]
    · nlinarith
  nlinarith
