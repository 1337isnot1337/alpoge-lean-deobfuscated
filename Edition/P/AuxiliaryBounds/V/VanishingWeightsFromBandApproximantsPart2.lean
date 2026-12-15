/- Reading edition
Derives vanishing weight families from the band approximant hypothesis for decreasing band
constant profiles when the error scale is a power of T, and transfers such families
between scale settings.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusScaleSetup
public import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace VanishingWeightsFromBand

theorem exists_vanishing_weights_of_band (hH : BandApproximantExists L) (a : ℕ) :
    ∃ cF : ℕ, ∀ (w : Setup2 L) (β : L ≃ₐ[ℚ] L) (s : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasWitnessAtScale cF s g s.T →
      (g.β * s.T) ^ cF ≤ s.G → s.e = (s.T ^ a)⁻¹ → s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ → g.β⁻¹ ≤ s.τ →
      ∀ (b : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsDecreasingProfile s.n b → g.IsBandConstant b → (∀ m μ, b m μ ≤ 1) →
        s.Y ^ s.n * (g.β * s.T) ^ cF ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ s.T →
        Nonempty (w.VanishingWeights s β q b) := by
  obtain ⟨cH, hS⟩ := hH a
  refine ⟨cH + 40, ?_⟩
  intro w β s g hW hG he hτ hInvBetaLeTau b q _ hb hOn hle hQlower hq
  have hTGe3 : 100 ≤ s.T := s.hundred_le_T
  have hOneLeT : 1 ≤ s.T := by linarith
  have hTPos22 : 0 < s.T := by linarith
  obtain ⟨⟨-, hKEta, hTPowLeBeta6, hlo, -, -, -, -⟩, hScaleCond, hcLarge⟩ := id hW
  have hOneLtBeta2 : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < s.T) (by omega)).trans_le hTPowLeBeta6
  have hBetaPos5 : 0 < g.β := by linarith
  have hOneLeBetaT10 : 1 < g.β * s.T := by nlinarith
  have hBetaTPos2 : 0 < g.β * s.T := by linarith
  have hBetaTPowLe : (g.β * s.T) ^ cH ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ hOneLeBetaT10.le (by omega)
  have hTPowLe : s.T ^ cH ≤ s.T ^ (cH + 40) := pow_le_pow_right₀ hOneLeT (by omega)
  have hTPowLeBetaTPow : s.T ^ (cH + 40) ≤ (g.β * s.T) ^ (cH + 40) :=
    pow_le_pow_left₀ hTPos22.le (le_mul_of_one_le_left hTPos22.le hOneLtBeta2.le) _
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.reduction8.filtrationScore_le_genericInner
  have hc1 : 1 ≤ w.supportedSet := hOneLeCardD2.trans hdc
  have hCardLeT6 : (Fintype.card w.D : ℝ) ≤ s.T := hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans hcLarge)
  have hQNonneg2 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hLogQNonneg : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hLogQLeT : Real.log q ≤ s.T := le_trans (le_mul_of_one_le_left hLogQNonneg hOneLeCardD2) hq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := s.ω.S) (f := s.ω.w) (by rw [s.ω.weightSum3]; norm_num)
  have hY : 0 ≤ s.Y := le_trans (by positivity) (s.bounded2 P hP).2
  have hW' : w.HasWitnessAtScale cH s g s.T := Setup2.HasWitnessAtScale.mono_exponent w hW hOneLeT (by omega)
  have hYPowMulBetaTPowLeQ2 : s.Y ^ s.n * (g.β * s.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left hBetaTPowLe (pow_nonneg hY _)).trans hQlower
  have hq' : (q : ℝ) ≤ Real.exp s.T := (Real.log_le_iff_le_exp hQNonneg2).1 hLogQLeT
  obtain ⟨J⟩ := hS w β s g hW' b q hb hOn hle hYPowMulBetaTPowLeQ2 hq'
  have hR : s.T ^ cH ≤ s.G := hTPowLe.trans (hTPowLeBetaTPow.trans hG)
  have hB : g.β * s.T ^ cH ≤ s.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ hOneLtBeta2.le (by omega)) hTPowLe (by positivity) (by positivity)
  have hInvTPowLeE : (s.T ^ a)⁻¹ ≤ s.e := he.ge
  obtain ⟨J', -⟩ := Setup2.RationalApproximantFamily.mono w J hR hB hInvTPowLeE hτ hInvTPowLeE
  have hOmegaCond : w.Support2 s.ω := Setup2.HasVanishingLift.supported4 w hScaleCond
  have hsupp : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < s.lo := by
    intro m μ hμ
    obtain ⟨i, hi, hMuMem⟩ : ∃ i < g.K, μ ∈ g.windowBand i := by
      by_contra hNonzero
      push Not at hNonzero
      exact hμ (hOn.2 m μ hNonzero)
    obtain ⟨hMuLeft, hMuRight⟩ := hMuMem
    have hη := g.eta_pos
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := hMuRight
      _ ≤ g.β * s.T := by gcongr; exact e2.trans hKEta
      _ < (g.β * s.T) ^ (cH + 40) := lt_self_pow₀ hOneLeBetaT10 (by omega)
      _ ≤ s.lo := hlo
  have hCardYPowLeTauQ : 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n ≤ s.τ * q := by
    have h2 : (g.β * s.T) ^ 2 ≤ (g.β * s.T) ^ (cH + 40) := pow_le_pow_right₀ hOneLeBetaT10.le (by omega)
    have hTenLe3 : 10 ≤ g.β * s.T := by nlinarith
    have hPowerLowerBound : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * s.T) ^ (cH + 40) := by
      refine le_trans ?_ h2
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * s.T * g.β :=
            mul_le_mul_of_nonneg_right (by linarith) hBetaPos5.le
        _ = 10 * (g.β * s.T) := by ring
        _ ≤ (g.β * s.T) * (g.β * s.T) := mul_le_mul_of_nonneg_right hTenLe3 hBetaTPos2.le
        _ = (g.β * s.T) ^ 2 := by ring
    calc 10 * (Fintype.card w.D : ℝ) * s.Y ^ s.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * s.Y ^ s.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * s.T) ^ (cH + 40) * s.Y ^ s.n := by gcongr
      _ = g.β⁻¹ * (s.Y ^ s.n * (g.β * s.T) ^ (cH + 40)) := by ring
      _ ≤ s.τ * q := mul_le_mul hInvBetaLeTau hQlower (by positivity) s.eps_pos.le
  exact ⟨{ toRationalApproximantFamily := J', supported4 := hOmegaCond, toBoundedStep := hb, le_one := hle, supp := hsupp, «hat» := hCardYPowLeTauQ,
            q_le := hq }⟩

end VanishingWeightsFromBand

namespace CompositeModulusEstimates

open Classical in
theorem exists_compatible_family (hH : BandApproximantExists L) (a : ℕ) :
    ∃ cThreshold4 : ℕ, ∀ {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {targetModulus : κ → ℕ}
      [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus] (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus), cThreshold4 ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s s₁ : InfiniteDepthScaling, isBaseScaleAt D a s → IsDepthOneSpecialization s s₁ →
    ∃ (weightsA : ∀ α, w.VanishingWeights s₁ 1 (targetModulus α) (D.g.bandIndicatorProfile (D.iA α) (D.tA α)))
      (JB : ∀ α, w.VanishingWeights s D.σ commonModulus ((D.hConstants2 α).truncatedDifferenceProfile (D.iA α)))
      (hVanishing11 : ∀ α, w.VanishingWeights s D.σ (targetModulus α) ((D.hConstants2 α).truncatedDifferenceProfile (D.iA α)))
      (_ : ∀ α, w.VanishingWeightsFamily s (D.M α) (fun τ' => (twoConjugateRectangles D.σ (D.g.intervalRect (D.iA α) (D.tA α)) ((D.hConstants2 α).towerRect (D.iA α)) τ').toBoundedStep)),
      (∀ α, (weightsA α).Y = (D.weightsA α).Y) ∧ ∀ α, (JB α).Y = (D.JB α).Y := by
  obtain ⟨cF, hF⟩ := VanishingWeightsFromBand.exists_vanishing_weights_of_band hH a
  refine ⟨cF + 4 * a + 4, ?_⟩
  intro w c c₁ k κ _ _ targetModulus _ commonModulus _ D hCoeffBound hk hc s s₁ hScaleData hAux
  obtain ⟨hω, hn, hlo, hY, hT, hτ, hG, he, -⟩ := hScaleData
  obtain ⟨hn₁, hω₁, hT₁, he₁, hτ₁, hG₁, hScaleExtra, hScaleCompat2⟩ := hAux
  obtain ⟨hInjOmega, hScaleLe, ilo, iY, hTerm, hScaleT, hBetaInvLe, hScaleE, hInjective, hScaleN, hScaleLo, hScaleHi, hScaleCompat⟩ := D.hInnerScale
  have hc1 : 1 ≤ c := le_trans (Nat.le_add_left 1 _) hc
  have hcF : cF ≤ c₁ := by omega
  have ha4 : 4 * a + 4 ≤ c₁ := by omega
  have haLeCone : a ≤ c₁ := by omega
  have hkNeZero : k ≠ 0 := by omega
  have hnNeZero : D.sc.n ≠ 0 := by have := D.sc.one_le_n; omega
  have hTGe3 : (100 : ℝ) ≤ D.sc.T := D.sc.hundred_le_T
  have hTPos22 : 0 < D.sc.T := by linarith
  obtain ⟨⟨-, -, -, hTPowLeBeta6, hLoNonneg, -, -, -, -⟩, -, -, hWidthCond⟩ := D.compat13
  have hOneLtBeta2 : 1 < D.g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < D.sc.T) (by omega)).trans_le hTPowLeBeta6
  have hBetaPos5 : 0 < D.g.β := by linarith
  have hBetaNeZero : D.g.β ≠ 0 := hBetaPos5.ne'
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by
    have h : 0 < Fintype.card w.D := by
      rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
    exact_mod_cast h
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.reduction8.filtrationScore_le_genericInner
  have hCardLeT6 : (Fintype.card w.D : ℝ) ≤ D.sc.T :=
    hdc.trans ((le_self_pow₀ (hOneLeCardD2.trans hdc) (by norm_num)).trans hWidthCond)
  have hOneLeBetaT10 : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have hBetaTPos2 : 0 < D.g.β * D.sc.T := by linarith
  have hTenLe3 : 10 ≤ D.g.β * D.sc.T := by nlinarith
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := D.sc.ω.S) (f := D.sc.ω.w)
    (by rw [D.sc.ω.weightSum3]; norm_num)
  have hOneLeY : 1 ≤ D.sc.Y :=
    ((one_le_pow₀ hOneLeBetaT10).trans hLoNonneg).trans ((D.sc.bounded2 P hP).1.trans (D.sc.bounded2 P hP).2)
  have hYPowNonneg : 0 ≤ D.sc.Y ^ D.sc.n := pow_nonneg (by linarith) _
  have hOneLeBaseT : 1 ≤ D.innerScale.T := by linarith [D.innerScale.hundred_le_T]
  have hBaseTPos : 0 < D.innerScale.T := by linarith
  have hTLeBaseT : D.sc.T ≤ D.innerScale.T := by rw [hTerm]; exact le_self_pow₀ (by linarith) hkNeZero
  have hOneLeBetaBaseT : 1 ≤ D.g.β * D.innerScale.T := one_le_mul_of_one_le_of_one_le hOneLtBeta2.le hOneLeBaseT
  have hELeInvBaseTPow : D.sc.e ≤ (D.innerScale.T ^ a)⁻¹ := by
    have h1 : 1 ≤ D.innerScale.T ^ c₁ := one_le_pow₀ hOneLeBaseT
    calc D.sc.e ≤ D.innerScale.T ^ c₁ * D.sc.e := le_mul_of_one_le_left D.sc.tPowInvPos.le h1
      _ ≤ D.innerScale.e := hScaleN
      _ = (D.innerScale.T ^ c₁)⁻¹ := hInjective
      _ ≤ (D.innerScale.T ^ a)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeBaseT haLeCone)
  have hGLeBaseG : D.sc.G ≤ D.innerScale.G := by
    have h1 : 1 ≤ D.innerScale.T ^ c₁ := one_le_pow₀ hOneLeBaseT
    have hGNonneg : 0 ≤ D.sc.G := by linarith [D.sc.threshold_le_half]
    exact (le_mul_of_one_le_left hGNonneg h1).trans hScaleLo
  have hMBounds : ∀ α, D.N₀ ≤ D.M α ∧ D.M α ≤ targetModulus α ∧ targetModulus α ≤ commonModulus := by
    intro α
    have hModulusNeZero := NeZero.ne (targetModulus α)
    have hQLe := NeZero.ne commonModulus
    have hu : 0 < D.u α := Nat.pos_of_ne_zero fun h => hModulusNeZero (by rw [D.hModulusProduct α, h]; simp)
    have hm0 : 0 < w.m0 := Nat.pos_of_ne_zero fun h => hModulusNeZero (by rw [D.hModulusProduct α, h]; simp)
    have hv₁ : 0 < D.v₁ := Nat.pos_of_ne_zero fun h => hModulusNeZero (by rw [D.hModulusProduct α, h]; simp)
    have hv' : 0 < D.v' α := Nat.pos_of_ne_zero fun h => hQLe (by rw [D.hQFactorization α, h]; simp)
    refine ⟨Nat.le_mul_of_pos_right _ hu, ?_, ?_⟩
    · calc D.M α ≤ w.m0 * D.M α := Nat.le_mul_of_pos_left _ hm0
        _ ≤ w.m0 * D.M α * D.v₁ := Nat.le_mul_of_pos_right _ hv₁
        _ = targetModulus α := by rw [D.hModulusProduct α]; simp only [CompositeModulusData.M, CompositeModulusData.N₀]; ring
    · rw [D.hQFactorization α]; exact Nat.le_mul_of_pos_right _ hv'
  have hCardLogLeBaseT : (Fintype.card w.D : ℝ) * Real.log commonModulus ≤ D.innerScale.T := D.hCardMulLogQLeZ.trans (D.hZLeT5.trans hTLeBaseT)
  have hkMulCFLe : k * cF ≤ c * (D.sc.n + 2) :=
    (Nat.mul_le_mul_left k hcF).trans
      ((le_trans (Nat.le_succ _) hc).trans (Nat.le_mul_of_pos_right c (by omega)))
  have hTwoLeExponent : 2 ≤ c * (D.sc.n + 2) :=
    le_trans (by omega : 2 ≤ 1 * (D.sc.n + 2)) (Nat.mul_le_mul_right _ hc1)
  have hBetaBaseTLeBetaTPow : D.g.β * D.innerScale.T ≤ (D.g.β * D.sc.T) ^ k := by
    rw [hTerm, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLtBeta2.le hkNeZero) (pow_nonneg hTPos22.le _)
  have hBetaBaseTPowLe : (D.g.β * D.innerScale.T) ^ cF ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc (D.g.β * D.innerScale.T) ^ cF ≤ ((D.g.β * D.sc.T) ^ k) ^ cF :=
          pow_le_pow_left₀ (by linarith) hBetaBaseTLeBetaTPow _
      _ = (D.g.β * D.sc.T) ^ (k * cF) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hOneLeBetaT10 hkMulCFLe
  have hPowerLowerBound : 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
    calc 10 * (Fintype.card w.D : ℝ) * D.g.β ≤ 10 * D.sc.T * D.g.β :=
          mul_le_mul_of_nonneg_right (by linarith) hBetaPos5.le
      _ = 10 * (D.g.β * D.sc.T) := by ring
      _ ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) := mul_le_mul_of_nonneg_right hTenLe3 hBetaTPos2.le
      _ = (D.g.β * D.sc.T) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_right₀ hOneLeBetaT10 hTwoLeExponent
  have hN₀ : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (D.N₀ : ℝ) := D.hNZeroLower
  have hPowLe : ∀ q : ℕ, D.N₀ ≤ q → q ≤ commonModulus →
      D.sc.Y ^ D.sc.n * (D.g.β * D.innerScale.T) ^ cF ≤ q ∧
      10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n ≤ D.innerScale.τ * q ∧
      (Fintype.card w.D : ℝ) * Real.log q ≤ D.innerScale.T := by
    intro q h1 h2
    have hYPowMulBetaTPowLeQ : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) ≤ (q : ℝ) :=
      hN₀.trans (by exact_mod_cast h1)
    have hpos : (1 : ℝ) ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeY) (one_le_pow₀ hOneLeBetaT10)
    have hQNonneg2 : (0 : ℝ) < q := by linarith
    refine ⟨(mul_le_mul_of_nonneg_left hBetaBaseTPowLe hYPowNonneg).trans hYPowMulBetaTPowLeQ, ?_, ?_⟩
    · calc 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * D.g.β) * D.sc.Y ^ D.sc.n := by field_simp
        _ ≤ D.g.β⁻¹ * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) * D.sc.Y ^ D.sc.n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowerLowerBound (inv_nonneg.2 hBetaPos5.le)) hYPowNonneg
        _ = D.g.β⁻¹ * (D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2))) := by ring
        _ ≤ D.innerScale.τ * q := mul_le_mul hBetaInvLe hYPowMulBetaTPowLeQ (by linarith) D.innerScale.eps_pos.le
    · have hQLe : (q : ℝ) ≤ commonModulus := by exact_mod_cast h2
      exact (mul_le_mul_of_nonneg_left        (Real.log_le_log hQNonneg2 hQLe) (by linarith)).trans hCardLogLeBaseT
  have hPowLeModulus := fun α : κ => hPowLe (targetModulus α) ((hMBounds α).1.trans (hMBounds α).2.1) (hMBounds α).2.2
  have hPowLeM := fun α : κ => hPowLe (D.M α) (hMBounds α).1 ((hMBounds α).2.1.trans (hMBounds α).2.2)
  have hPowLeUpper := fun α : κ => hPowLe commonModulus ((hMBounds α).1.trans ((hMBounds α).2.1.trans (hMBounds α).2.2)) le_rfl
  have hExistsWeightsSameY : ∀ α, ∃ J' : w.VanishingWeights s₁ 1 (targetModulus α) (D.g.bandIndicatorProfile (D.iA α) (D.tA α)), J'.Y = (D.weightsA α).Y := by
    intro α
    refine Setup2.VanishingWeights.of_le_params w (D.weightsA α) (by rw [hω₁, hω, hInjOmega, D.ω₁]) (by rw [hn₁, D.n₁])
      (by rw [hScaleExtra, hlo, ilo, D.lo₁]) (by rw [hScaleCompat2, hY, iY, D.Y₁]) (by rw [D.T₁, hT₁, hT]; exact hTLeBaseT)
      (by rw [D.e₁, he₁, he]; exact hELeInvBaseTPow) (by rw [D.G₁, hG₁, hG]; exact hGLeBaseG)
      (by rw [hτ₁, hτ, D.τ₁]; exact hScaleT) ?_
    rw [hScaleCompat2, hY, iY, hn₁, hτ₁, hτ, pow_one]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hOneLeY hnNeZero) (by positivity)).trans (hPowLeModulus α).2.1
  have hJB : ∀ α, ∃ J' : w.VanishingWeights s D.σ commonModulus ((D.hConstants2 α).truncatedDifferenceProfile (D.iA α)), J'.Y = (D.JB α).Y := by
    intro α
    refine Setup2.VanishingWeights.of_le_params w (D.JB α) (by rw [hω, hInjOmega]) (by rw [hn, hScaleLe]) (by rw [hlo, ilo])
      (by rw [hY, iY]) (by rw [hT]; exact hTLeBaseT) (by rw [he]; exact hELeInvBaseTPow) (by rw [hG]; exact hGLeBaseG)
      (by rw [hτ]; exact hScaleT) ?_
    rw [hY, iY, hn, hScaleLe, hτ]
    exact (hPowLeUpper α).2.1
  choose weightsA hExistsWeightsSameY using hExistsWeightsSameY
  choose JB hJB using hJB
  have hWs : w.HasWitnessAtScale cF s D.g s.T := by
    obtain ⟨-, hBaseCompat⟩ := hScaleCompat
    have h := Setup2.HasWitnessAtScale.mono_exponent w hBaseCompat hOneLeBaseT hcF
    simpa only [Setup2.HasWitnessAtScale, GridSizeBounds, hω, hlo, hY, hT] using h
  have hBetaTPowLeG : (D.g.β * s.T) ^ cF ≤ s.G := by
    rw [hT, hG]; exact (pow_le_pow_right₀ hOneLeBetaBaseT hcF).trans hScaleHi
  have hEEqInvTPow : s.e = (s.T ^ a)⁻¹ := by rw [hT]; exact he
  have hTauLeInvTPow : s.τ ≤ (s.T ^ (4 * a + 4))⁻¹ := by
    rw [hτ, hT]; exact hScaleE.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeBaseT ha4))
  have hInvBetaLeTau2 : D.g.β⁻¹ ≤ s.τ := by rw [hτ]; exact hBetaInvLe
  have hiALeK : ∀ α, D.iA α ≤ D.g.K := fun α => (D.tiles α).2.1.trans (D.tiles α).2.2
  have hWeightsNonempty : ∀ α, Nonempty (w.VanishingWeights s D.σ (targetModulus α) ((D.hConstants2 α).truncatedDifferenceProfile (D.iA α))) := by
    intro α
    refine hF w D.σ s D.g hWs hBetaTPowLeG hEEqInvTPow hTauLeInvTPow hInvBetaLeTau2 _ (targetModulus α) (by rw [hn, hScaleLe]; exact (D.JB α).toBoundedStep) ?_
      (D.JB α).le_one (by rw [hY, iY, hn, hScaleLe, hT]; exact (hPowLeModulus α).1) (by rw [hT]; exact (hPowLeModulus α).2.2)
    rw [← ZeroEstimates.TowerConstants2.towerRect_toBoundedStep (D.hConstants2 α) (hiALeK α)]
    exact ZeroEstimates.RectangleRepresentation.toBoundedStep_adapted _
  have hMWeightsNonempty : ∀ α τ', Nonempty (w.VanishingWeights s τ' (D.M α)
      ((twoConjugateRectangles D.σ (D.g.intervalRect (D.iA α) (D.tA α)) ((D.hConstants2 α).towerRect (D.iA α)) τ').toBoundedStep)) := by
    intro α τ'
    have hIndexLeN : ∀ i, (D.hConstants2 α).tensorPowBinomTerm i ≤ D.sc.n := fun i =>
      (Nat.sub_le _ _).trans (((D.hConstants2 α).anti (Nat.zero_le i)).trans (D.hTilesNLe2 α))
    have hf : ∀ i, (twoConjugateRectangles D.σ (D.g.intervalRect (D.iA α) (D.tA α)) ((D.hConstants2 α).towerRect (D.iA α)) τ').f i ≤
        s.n := by
      intro i
      rw [hn, hScaleLe]
      have := hIndexLeN i
      simp only [twoConjugateRectangles, ExtendedGridPoint.intervalRect, TowerConstants2.towerRect]
      split_ifs <;> omega
    refine hF w τ' s D.g hWs hBetaTPowLeG hEEqInvTPow hTauLeInvTPow hInvBetaLeTau2 _ (D.M α) (ZeroEstimates.RectangleRepresentation.toBoundedStep_isBounded _ hf)
      (ZeroEstimates.RectangleRepresentation.toBoundedStep_adapted _) (ZeroEstimates.RectangleRepresentation.toBoundedStep_le_one _)
      (by rw [hY, iY, hn, hScaleLe, hT]; exact (hPowLeM α).1) (by rw [hT]; exact (hPowLeM α).2.2)
  exact ⟨weightsA, JB, fun α => (hWeightsNonempty α).some, fun α τ' => (hMWeightsNonempty α τ').some, hExistsWeightsSameY, hJB⟩

end CompositeModulusEstimates
end ZeroEstimates.Field.Quantitative2
