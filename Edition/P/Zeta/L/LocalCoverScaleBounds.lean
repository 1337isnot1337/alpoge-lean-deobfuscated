/- Reading edition
Proves bounds for local sequence covers, including approximation levels below the top,
remaining-coordinate counts at most exponential, band scales at least β, and a small
positive band width.
-/

module

public import P.Zeta.T.TransvectionCertificateSetup
public import P.Zeta.L.LocalSequenceCoverStructure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.LocalCoverBounds2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14
open ZeroEstimates.Field.Quantitative2.LowerBound.HeightEstimates14.PairMerging ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : ZeroDensityData2 L)

theorem card_d_le_z : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h2 : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast (E.p.1.P).2.two_le
  have h₁ : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by exact_mod_cast Nat.lt_two_pow_self
  have h₂ : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) h2 _
  linarith [E.pow_le]

theorem hYNonneg3 : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := E.sc.ω.w) (by rw [E.sc.ω.weightSum3]; norm_num)
  exact (Nat.cast_nonneg _).trans (E.sc.bounded2 P hP).2

theorem approx_level_le_top {m Q : ℕ} (hQ : E.AdmissibleModulus m 0 Q) : Q ≤ E.top := by
  rcases hQ.2.2 with h | h
  · have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact (Nat.le_mul_of_pos_right Q hOneLeUpsilon).trans h
  · exact h.le

theorem card_d_mul_log_le_of_height_approximation {m Q : ℕ} [NeZero Q] (hQ : E.AdmissibleModulus m 0 Q) :
    (Fintype.card E.w.D : ℝ) * Real.log Q ≤ 2 * E.Z ^ 6 := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hP : (1 : ℝ) ≤ E.P := by exact_mod_cast (E.p.1.P).2.one_lt.le
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQLePow : (Q : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have := approx_level_le_top E hQ
    unfold ZeroDensityData2.top at this
    exact_mod_cast this
  have hLogQLe : Real.log Q ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
    rw [← Real.log_pow]; exact Real.log_le_log hQPos hQLePow
  have hCardLogPLe : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have hLogZLe : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogPNonneg : 0 ≤ Real.log E.P := Real.log_nonneg hP
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hc0 : (0 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := Nat.cast_nonneg _
  calc (Fintype.card E.w.D : ℝ) * Real.log Q ≤ Fintype.card E.w.D * (⌈E.Z ^ 5⌉₊ * Real.log E.P) :=
        mul_le_mul_of_nonneg_left hLogQLe hCardNonneg
    _ = ⌈E.Z ^ 5⌉₊ * (Fintype.card E.w.D * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hc (hCardLogPLe.trans hLogZLe) (by positivity) (by positivity)
    _ ≤ 2 * E.Z ^ 6 := by
        have h5 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
        nlinarith [show E.Z ^ 6 = E.Z ^ 5 * E.Z by ring]

theorem card_remaining_le_exp {ι : Type} [Fintype ι] [DecidableEq ι] {κ m Q : ℕ} {q : ι → ℕ} [∀ z, NeZero (q z)]
    {x y : ι} (hQ : E.AdmissibleModulus m 0 Q) (hq : ∀ z, z ≠ x → q z = Q) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hZT : E.Z ^ (κ + 7) ≤ E.sc.T) :
    (Fintype.card (RemainingCoordinates E.w q x y) : ℝ) ≤ Real.exp E.sc.T := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hfac : ∀ γ : OtherIndices2 x y, (Fintype.card (ResidueVector E.w.D (q γ.1)) : ℝ) ≤ Real.exp (2 * E.Z ^ 6) := by
    intro γ
    have hQ' : NeZero Q := ⟨by rw [← hq γ.1 γ.2.1]; exact NeZero.ne _⟩
    have he : q γ.1 = Q := hq γ.1 γ.2.1
    refine card_copySum_le_exp ?_
    rw [he]
    exact card_d_mul_log_le_of_height_approximation E hQ
  have hCardLe : (Fintype.card (OtherIndices2 x y) : ℝ) ≤ E.Z ^ κ :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hι
  rw [Fintype.card_pi]
  push_cast
  calc (∏ γ : OtherIndices2 x y, (Fintype.card (ResidueVector E.w.D (q γ.1)) : ℝ)) ≤ ∏ gamma8 : OtherIndices2 x y, Real.exp (2 * E.Z ^ 6) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => hfac γ)
    _ = Real.exp (Fintype.card (OtherIndices2 x y) * (2 * E.Z ^ 6)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    _ ≤ Real.exp E.sc.T := by
        refine Real.exp_le_exp.mpr ?_
        calc (Fintype.card (OtherIndices2 x y) : ℝ) * (2 * E.Z ^ 6) ≤ E.Z ^ κ * (E.Z * E.Z ^ 6) :=
              mul_le_mul hCardLe (by nlinarith [pow_pos (by linarith : (0:ℝ) < E.Z) 6]) (by positivity) (by positivity)
          _ = E.Z ^ (κ + 7) := by ring
          _ ≤ E.sc.T := hZT

theorem beta_le_levelScale (j : ℕ) : E.g.β ≤ E.bandScale j := by
  have hBetaPos5 : 0 < E.g.β := E.g.betaPos
  unfold ZeroDensityData2.bandScale
  exact le_mul_of_one_le_right hBetaPos5.le (Real.one_le_exp (mul_nonneg (by positivity) E.g.etaPos.le))

theorem bandWidth_pos_le : 0 < E.bandWidth ∧ E.bandWidth ≤ 1 / 50 := by
  have hη := E.g.etaPos
  have hN1 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
  have hEData := E.hFiberEstimate
  unfold ZeroDensityData2.bandWidth
  constructor
  · exact mul_pos (by linarith) hη
  · have : ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith

theorem upper_scale_le {j₁ : ℕ} (hj : j₁ < E.index7) (hZT : E.Z ≤ E.sc.T) :
    E.bandScale j₁ * Real.exp E.bandWidth ≤ E.g.β * E.sc.T ^ 2 := by
  have hη := E.g.etaPos
  have hBetaPos5 : 0 < E.g.β := E.g.betaPos
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.hundred_le_T]
  have hK : (E.g.K : ℝ) = E.N₁ * E.index7 := by exact_mod_cast E.primeField
  have hSuccLe : (j₁ : ℝ) + 1 ≤ E.index7 := by exact_mod_cast hj
  have hNNonneg : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hIndexLe : (j₁ : ℝ) * E.N₁ + (E.N₁ - 1) ≤ E.N₁ * E.index7 := by nlinarith
  have hSumLe : (j₁ : ℝ) * E.N₁ * E.g.η + E.bandWidth ≤ E.g.K * E.g.η := by
    unfold ZeroDensityData2.bandWidth
    rw [hK]
    have := mul_le_mul_of_nonneg_right hIndexLe hη.le
    linarith
  have hExpLe : Real.exp (E.g.K * E.g.η) ≤ E.sc.T := E.scaled_bound_le.trans hZT
  calc E.bandScale j₁ * Real.exp E.bandWidth = E.g.β * Real.exp ((j₁ : ℝ) * E.N₁ * E.g.η + E.bandWidth) := by
        rw [ZeroDensityData2.bandScale, Real.exp_add]; ring
    _ ≤ E.g.β * Real.exp (E.g.K * E.g.η) := by gcongr
    _ ≤ E.g.β * E.sc.T := by gcongr
    _ ≤ E.g.β * E.sc.T ^ 2 := by
        gcongr
        calc E.sc.T = E.sc.T * 1 := (mul_one _).symm
          _ ≤ E.sc.T * E.sc.T := by gcongr
          _ = E.sc.T ^ 2 := (sq _).symm

theorem exp_width_le_mul {k : ℝ} (hk : 2 ≤ k) : Real.exp E.bandWidth ≤ k * (1 - 1 / E.sc.T) := by
  obtain ⟨hLower, hUpper⟩ := bandWidth_pos_le E
  have hT := E.sc.hundred_le_T
  have he := Real.add_one_le_exp (-E.bandWidth)
  have hep := Real.exp_pos E.bandWidth
  have hmul : Real.exp E.bandWidth * Real.exp (-E.bandWidth) = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp E.bandWidth ≤ 50 / 49 := by nlinarith
  have hTi : 1 / E.sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
  have h3 : 2 * (1 - 1 / E.sc.T) ≤ k * (1 - 1 / E.sc.T) := mul_le_mul_of_nonneg_right hk (by linarith)
  linarith

end ZetaTheory.LocalCoverBounds2

end
