/- Reading edition
Derives auxiliary scale and parameter inequalities for the dual-chain setting under band
approximants, including prime-power bounds, exponential step bounds, and positivity and
range bounds for the grid parameters.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Analytic.Z.ZerosLibraryPublicUmbrella
public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.F.FrobeniusPowersAndReductionKernels
public import P.Zeta.B.BoundedCongruentShiftSeparation
public import P.Zeta.I.IndexSwapConstructionAndCertificate
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.R.ResidueQuotientCardinality
public import P.Zeta.F.FrobeniusPeriodicityAndChainMonotonicity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DualChainSymmetry
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem basic_companion (hH : Quantitative2.BandApproximantExists L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r₁ F → E.IsBoundedIncrementSequence m r₂ F' → E.disjointSupports (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AdmissibleModulus m (r₁ + r₂) Q →
      E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IsAdmissibleExtension E.w E.sc m (q z)) → E.jointlyNondegenerate X → j₁ < E.index7 → j₂ < E.index7 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ b b' : ℕ,
      (∀ a : 𝓞 L, ∃ s : algClosureZMod E.p.1.P,
        s ^ ((E.p.1.P : ℕ) ^ b) = E.p.1.ι (τ • a) ∧ s ^ ((E.p.1.P : ℕ) ^ b') = E.p.1.ι (τ' • a)) ∧
      max (((E.p.1.P : ℕ) : ℝ) ^ b * (E.bandScale j₁ * Real.exp E.bandWidth)) (((E.p.1.P : ℕ) : ℝ) ^ b' * (E.bandScale j₂ * Real.exp E.bandWidth)) ≤
        (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) / 2 * min (((E.p.1.P : ℕ) : ℝ) ^ b * E.bandScale j₁) (((E.p.1.P : ℕ) : ℝ) ^ b' * E.bandScale j₂) ∧
      (((E.p.1.P : ℕ) : ℝ) ^ b * (E.bandScale j₁ * Real.exp E.bandWidth) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b' * E.bandScale j₂) ∨
        ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.bandScale j₂ * Real.exp E.bandWidth) ≤ Real.exp (-E.g.η) * (((E.p.1.P : ℕ) : ℝ) ^ b * E.bandScale j₁)) ∧
      ((E.p.1.P : ℕ) : ℝ) ^ b ≤ E.Z ^ 3 ∧ ((E.p.1.P : ℕ) : ℝ) ^ b' ≤ E.Z ^ 3 ∧
      E.bandScale j₁ * Real.exp E.bandWidth ≤ E.g.β * E.Z ^ 2 ∧ E.bandScale j₂ * Real.exp E.bandWidth ≤ E.g.β * E.Z ^ 2 ∧
      0 ≤ E.g.β ∧ 0 < E.g.η ∧ E.g.η⁻¹ ≤ E.Z ∧ E.g.η ≤ 1 := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ _ _ _ _ hC hC' hKer2 _ htx _ ht _ _ _ _ _ _ _ _
    hj₁ hj₂ hF hF' hKernelEq
  obtain ⟨f, hf1, hNormPower⟩ := exists_card_quotient_ker_eq_pow E.p.1
  have hnorm : Ideal.absNorm E.p.1.kernelIdeal2 = E.P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hNormPower
  obtain ⟨normWitness, hNormWitness⟩ := ZeroDensityData2.frobenius_pow_eq_one_and_degree_le E f hnorm
  obtain ⟨c', hc'⟩ := ZeroDensityData2.exists_frobenius_pow_of_ker_eq E τ τ' hKernelEq
  have hi : i + 1 ≤ r₁ := by have := (ht x).1; rw [htx] at this; exact this
  have hj : j + 1 ≤ r₂ := by have := (ht x).2; rw [htx] at this; exact this
  have hpos₁ : F r₁ τ j₁ ≠ 0 := by
    have h1 : F (i + 1) τ j₁ = F i τ j₁ + 1 := by rw [hF, Function.update_self, Function.update_self]
    have := stage_chain_apply_le E hC τ j₁ (i + 1) r₁ hi le_rfl
    omega
  have hpos₂ : F' r₂ τ' j₂ ≠ 0 := by
    have h1 : F' (j + 1) τ' j₂ = F' j τ' j₂ + 1 := by rw [hF', Function.update_self, Function.update_self]
    have := stage_chain_apply_le E hC' τ' j₂ (j + 1) r₂ hj le_rfl
    omega
  have hShiftDiffNotDvd : ¬ ((f * E.m₁ : ℕ) : ℤ) ∣ (j₁ : ℤ) - j₂ - c' * E.m₁ := by
    intro hd
    exact hKer2 (τ, j₁) (τ', j₂) hj₁ hj₂ hpos₁ hpos₂ (by rw [hc']; exact site_projection_eq_of_dvd_sub E normWitness τ c' j₁ j₂ hj₁ hj₂ hd)
  have hFiveLeP : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.primeBound
  have hPPos : (0 : ℝ) < ((E.p.1.P : ℕ) : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by linarith
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hη := E.g.etaPos
  have hβ := E.g.betaPos
  have hN₁ : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
  have hm₁ : (1 : ℝ) ≤ E.m₁ := by exact_mod_cast E.hFiberBound2
  have hLogPEq : Real.log ((E.p.1.P : ℕ) : ℝ) = E.N₁ * E.m₁ * E.g.η := E.clippedFloor.symm
  have hPowExp : ∀ n : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n = Real.exp (n * (E.N₁ * E.m₁ * E.g.η)) := by
    intro n; rw [← hLogPEq, Real.exp_nat_mul, Real.exp_log hPPos]
  have hKEqProduct : (E.g.K : ℝ) = E.N₁ * E.index7 := by exact_mod_cast E.primeField
  have hK : Real.exp (E.N₁ * E.index7 * E.g.η) ≤ E.Z := by have := E.scaled_bound_le; rwa [hKEqProduct] at this
  have hPf : ((E.p.1.P : ℕ) : ℝ) ^ f ≤ E.Z := le_trans (pow_le_pow_right₀ hP1 hNormWitness) E.pow_le
  have hPK : ((E.p.1.P : ℕ) : ℝ) ^ (E.index7 / E.m₁) ≤ E.Z := by
    rw [hPowExp]
    refine le_trans (Real.exp_le_exp.2 ?_) hK
    have h0 : ((E.index7 / E.m₁ : ℕ) : ℝ) * E.m₁ ≤ E.index7 := by exact_mod_cast Nat.div_mul_le_self _ _
    have h := mul_le_mul_of_nonneg_right h0 (le_of_lt (mul_pos (by linarith : (0 : ℝ) < E.N₁) hη))
    calc ((E.index7 / E.m₁ : ℕ) : ℝ) * (E.N₁ * E.m₁ * E.g.η) = ((E.index7 / E.m₁ : ℕ) : ℝ) * E.m₁ * (E.N₁ * E.g.η) := by ring
      _ ≤ E.index7 * (E.N₁ * E.g.η) := h
      _ = E.N₁ * E.index7 * E.g.η := by ring
  obtain ⟨b, b', shiftDiff, hD0, hShiftDiffBound, hb, hb'⟩ := ShiftSeparation.exists_bounded_congruent_shifts (E.p.1.P : ℕ) E.m₁ f E.index7 c' j₁ j₂ E.Z
    (by have := E.primeBound; omega) hf1 E.hFiberBound2 hj₁ hj₂ hPf hPK hShiftDiffNotDvd
  have hLogFive : Real.log 4 + 1 / 25 ≤ Real.log 5 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    norm_num at h
    linarith
  have hLogFour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogFiveLe : Real.log 5 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_le_log (by norm_num) hFiveLeP
  have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  have hLogFiveLeProduct : Real.log 5 ≤ f * (E.N₁ * E.m₁ * E.g.η) := by
    rw [← hLogPEq]
    have := mul_le_mul_of_nonneg_right hfR (le_trans (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)) hLogFiveLe)
    linarith
  have hOffsetAddEta : E.bandWidth + E.g.η = E.N₁ * E.g.η := by unfold ZeroDensityData2.bandWidth; ring
  have hErrLe : E.bandWidth ≤ 1 / 50 := by linarith [E.hFiberEstimate]
  have hQuotCardEqExp : (Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) : ℝ) = Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) := by
    rw [hNormPower]; push_cast; rw [hPowExp]
  have hPPowMulEq : ∀ n levelIndex3 : ℕ, ((E.p.1.P : ℕ) : ℝ) ^ n * E.bandScale levelIndex3 =
      E.g.β * Real.exp (E.N₁ * E.g.η * ((levelIndex3 + n * E.m₁ : ℕ) : ℝ)) := by
    intro n levelIndex3
    rw [hPowExp, ZeroDensityData2.bandScale, mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast; ring
  have key : ∀ X Y : ℝ, X - Y ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 →
      E.g.β * Real.exp X * Real.exp E.bandWidth ≤
        Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h2 : Real.exp X * Real.exp E.bandWidth * 2 ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]
      calc Real.exp (X + E.bandWidth) * 2 = Real.exp (X + E.bandWidth + Real.log 2) := by
            rw [Real.exp_add (X + E.bandWidth), Real.exp_log (by norm_num)]
        _ ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η) + Y) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp X * Real.exp E.bandWidth ≤ Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y := by
      linarith
    calc E.g.β * Real.exp X * Real.exp E.bandWidth = E.g.β * (Real.exp X * Real.exp E.bandWidth) := by ring
      _ ≤ E.g.β * (Real.exp (f * (E.N₁ * E.m₁ * E.g.η)) / 2 * Real.exp Y) :=
          mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have hOffsetImp : ∀ X Y : ℝ, X + E.bandWidth ≤ -E.g.η + Y →
      E.g.β * Real.exp X * Real.exp E.bandWidth ≤ Real.exp (-E.g.η) * (E.g.β * Real.exp Y) := by
    intro X Y hXY
    have h3 : Real.exp X * Real.exp E.bandWidth ≤ Real.exp (-E.g.η) * Real.exp Y := by
      rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 hXY
    calc E.g.β * Real.exp X * Real.exp E.bandWidth = E.g.β * (Real.exp X * Real.exp E.bandWidth) := by ring
      _ ≤ E.g.β * (Real.exp (-E.g.η) * Real.exp Y) := mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring
  have hTwiceAbsShiftDiffLe : 2 * |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ (f : ℝ) * E.m₁ := by
    have := hShiftDiffBound; push_cast at this ⊢; exact_mod_cast this
  obtain ⟨hlo, hhi⟩ := abs_le.1 (show |((j₁ + b * E.m₁ : ℕ) : ℝ) - ((j₂ + b' * E.m₁ : ℕ) : ℝ)| ≤ f * E.m₁ / 2 by
    linarith)
  have ha : 0 ≤ (E.N₁ : ℝ) * E.g.η := by positivity
  have hScaledShiftDiffUpper : E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hhi ha]
  have hScaledShiftDiffRevUpper : E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ) - E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ) ≤
      f * (E.N₁ * E.m₁ * E.g.η) / 2 := by
    linarith [mul_le_mul_of_nonneg_left hlo ha]
  have hF0 : 0 ≤ f * (E.N₁ * E.m₁ * E.g.η) / 2 := by positivity
  have hExpProductBound : ∀ levelIndex3 : ℕ, levelIndex3 < E.index7 → E.bandScale levelIndex3 * Real.exp E.bandWidth ≤ E.g.β * E.Z ^ 2 := by
    intro levelIndex3 hIndexLtBound
    have hjj' : (levelIndex3 : ℝ) + 1 ≤ E.index7 := by exact_mod_cast hIndexLtBound
    unfold ZeroDensityData2.bandScale
    rw [mul_assoc, ← Real.exp_add]
    have hle : Real.exp (levelIndex3 * E.N₁ * E.g.η + E.bandWidth) ≤ E.Z := by
      refine le_trans (Real.exp_le_exp.2 ?_) hK
      have := mul_le_mul_of_nonneg_right hjj' ha
      unfold ZeroDensityData2.bandWidth
      linarith
    have hZLeSq : E.Z ≤ E.Z ^ 2 := le_self_pow₀ hOneLeZ (by norm_num)
    exact mul_le_mul_of_nonneg_left (le_trans hle hZLeSq) hβ.le
  refine ⟨b, b', ?_, ?_, ?_, hb, hb', hExpProductBound j₁ hj₁, hExpProductBound j₂ hj₂, hβ.le, hη, ?_, by linarith [E.g.etaLe]⟩
  · intro a
    have hle : b ≤ f * (b + 1) := le_trans (Nat.le_succ b) (Nat.le_mul_of_pos_left (b + 1) hf1)
    refine ⟨E.p.1.ι (τ • a) ^ ((E.p.1.P : ℕ) ^ (f * (b + 1) - b)), ?_, ?_⟩
    · rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
      rw [reduction_pow_eq_of_dvd_sub E normWitness hf1 (τ • a) (e₁ := f * (b + 1)) (e₂ := 0) ⟨-((b : ℤ) + 1), by push_cast; ring⟩,
        pow_zero, pow_one]
    · rw [← pow_mul, ← pow_add, hc', mul_smul, reduction_frobenius_pow]
      refine reduction_pow_eq_of_dvd_sub E normWitness hf1 (τ • a) ?_
      have h := (Int.ModEq.dvd shiftDiff).sub (dvd_mul_right (f : ℤ) ((b : ℤ) + 1))
      convert h using 1
      push_cast [Nat.cast_sub hle]
      ring
  · rw [← mul_assoc, ← mul_assoc, hPPowMulEq, hPPowMulEq, hQuotCardEqExp, mul_min_of_nonneg _ _ (by positivity)]
    refine max_le (le_min (key _ _ (by linarith)) (key _ _ hScaledShiftDiffUpper)) (le_min (key _ _ hScaledShiftDiffRevUpper) (key _ _ (by linarith)))
  · have e1 : ((E.p.1.P : ℕ) : ℝ) ^ b * (E.bandScale j₁ * Real.exp E.bandWidth) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₁ + b * E.m₁ : ℕ) : ℝ)) * Real.exp E.bandWidth := by
      rw [← mul_assoc, hPPowMulEq]
    have e2 : ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.bandScale j₂ * Real.exp E.bandWidth) =
        E.g.β * Real.exp (E.N₁ * E.g.η * ((j₂ + b' * E.m₁ : ℕ) : ℝ)) * Real.exp E.bandWidth := by
      rw [← mul_assoc, hPPowMulEq]
    rw [e1, e2, hPPowMulEq b j₁, hPPowMulEq b' j₂]
    have hne' : ((j₁ + b * E.m₁ : ℕ) : ℝ) ≠ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
      intro h
      have h' : ((j₁ + b * E.m₁ : ℕ) : ℤ) = ((j₂ + b' * E.m₁ : ℕ) : ℤ) := by exact_mod_cast h
      rw [h', sub_self, abs_zero] at hD0
      exact lt_irrefl _ hD0
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · left
      apply hOffsetImp
      have h1 : ((j₁ + b * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₂ + b' * E.m₁ : ℕ) : ℝ) := by
        have : j₁ + b * E.m₁ < j₂ + b' * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
    · right
      apply hOffsetImp
      have h1 : ((j₂ + b' * E.m₁ : ℕ) : ℝ) + 1 ≤ ((j₁ + b * E.m₁ : ℕ) : ℝ) := by
        have : j₂ + b' * E.m₁ < j₁ + b * E.m₁ := by exact_mod_cast hlt
        exact_mod_cast this
      linarith [mul_le_mul_of_nonneg_left h1 ha]
  · have hOneLeLogP : 1 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := by linarith
    have hMOneLeBound : (E.m₁ : ℝ) ≤ E.index7 := by exact_mod_cast E.hFiberRange
    have h1 : 1 ≤ E.N₁ * E.index7 * E.g.η := by
      rw [hLogPEq] at hOneLeLogP
      linarith [mul_le_mul_of_nonneg_right hMOneLeBound ha]
    calc E.g.η⁻¹ ≤ E.g.η⁻¹ * (E.N₁ * E.index7 * E.g.η) := le_mul_of_one_le_right (inv_nonneg.2 hη.le) h1
      _ = E.N₁ * E.index7 := by field_simp
      _ ≤ E.Z := by rw [← hKEqProduct]; exact E.hKLe12

end ZetaTheory.ZeroDensityData2.DualChainSymmetry

end
