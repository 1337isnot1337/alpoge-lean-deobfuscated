/- Reading edition
Characterizes orbit representatives and their total weight identity, then combines norm
and pairing estimates to bound the distance between the rays of a scaled gathered
fixed-site profile and a weighted reduction sum.
-/

module

public import P.Zeta.F.FixedSitePairingLowerBound
public import P.Zeta.F.FixedSiteGatherNormBound
public import P.Zeta.W.WeightedLowDigitsNormBound
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.FixedSiteApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem representative_eq_self_iff (E : ZeroDensityData2 L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (hj : j < E.index7) :
    E.frobeniusNormalize (τ, j) = (τ, j) ↔ E.index7 - E.m₁ ≤ j := by
  have hm := E.hFiberBound2
  have hFiber5 := E.hFiberRange
  constructor
  · intro h
    have h2 : j + (E.index7 - 1 - j) / E.m₁ * E.m₁ = j := congrArg Prod.snd h
    by_contra hc
    push_neg at hc
    have hpos : 0 < (E.index7 - 1 - j) / E.m₁ := Nat.div_pos (by omega) (by omega)
    have h3 : 0 < (E.index7 - 1 - j) / E.m₁ * E.m₁ := Nat.mul_pos hpos (by omega)
    omega
  · intro h
    have hk : (E.index7 - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by omega)
    show (E.Frame2⁻¹ ^ ((E.index7 - 1 - j) / E.m₁) * τ, j + (E.index7 - 1 - j) / E.m₁ * E.m₁) = (τ, j)
    rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem card_orbit_reps_eq (E : ZeroDensityData2 L) : (E.siteImage.card : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) * E.m₁ := by
  classical
  have hm := E.hFiberBound2
  have hFiber5 := E.hFiberRange
  have ht : E.siteImage = Finset.univ ×ˢ Finset.Ico (E.index7 - E.m₁) E.index7 := by
    ext ⟨τ, j⟩
    simp only [ZeroDensityData2.siteImage, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨τ', j'⟩, hj', he⟩
      have h2 : j' + (E.index7 - 1 - j') / E.m₁ * E.m₁ = j := congrArg Prod.snd he
      have h1 := Nat.mod_add_div (E.index7 - 1 - j') E.m₁
      have h3 := Nat.mod_lt (E.index7 - 1 - j') (by omega : 0 < E.m₁)
      rw [mul_comm] at h1
      simp only at hj'
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨(τ, j), by simpa using h2, (representative_eq_self_iff E τ h2).2 h1⟩
  rw [ht, Finset.card_product, Finset.card_univ, Nat.card_Ico, Nat.cast_mul,
    show E.index7 - (E.index7 - E.m₁) = E.m₁ by omega]

theorem card_aut_eq_card_basis (E : ZeroDensityData2 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
  have h := IsGalois.card_aut_eq_finrank ℚ L
  rw [← Module.finrank_eq_card_basis E.w.b, ← h]
  try simp [Nat.card_eq_fintype_card]

theorem orbit_reps_weight_identity (E : ZeroDensityData2 L) :
    (E.N₁ : ℝ) * (E.bandWidth * (E.siteImage.card : ℝ)) =
      ((E.N₁ : ℝ) - 1) * (Fintype.card E.w.D * Real.log (E.P : ℝ)) := by
  have hD : (Fintype.card E.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
    exact_mod_cast (card_aut_eq_card_basis E).symm
  have hLogPEq : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.clippedFloor
  rw [card_orbit_reps_eq, hD, ← hLogPEq, ZeroDensityData2.bandWidth]
  ring

theorem four_mul_inv_pow_le_sq (E : ZeroDensityData2 L) (k : ℕ) :
    4 * (E.Z ^ (2 * k + 2))⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
  have hHundredLe := E.hundred_le
  have hZPos3 : 0 < E.Z := by linarith
  rw [inv_pow, ← pow_mul, pow_add, mul_inv, mul_comm k 2]
  have h1 : 0 ≤ (E.Z ^ (2 * k))⁻¹ := by positivity
  have h2 : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  nlinarith

end ZetaTheory.ZeroDensityData2.FixedSiteApproximation

namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem trivialAbelianVariety (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : SampleDomain → ResidueVector E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.bandScale (E.index7 - E.m₁)) →
      IsAdmissibleExtension E.w E.sc m q → E.IsAdmissibleModulus3 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → Uniform2 X →
      dist (E.S.nu2 (E.A • E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) q X)) (E.S.nu2 (E.piSuffixProd σ r X)) ≤
        (Real.sqrt E.N₁)⁻¹ * norm2 (E.piSuffixProd σ r X) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₁, h₁⟩ := FixedSiteApproximation.model_integral_pos hH (2 * k + 2)
  obtain ⟨c₂, h₂⟩ := FixedSiteApproximation.norm_sq_fixedSiteProfile_gather_le (L := L) (2 * k + 2)
  obtain ⟨c₃, h₃⟩ := FixedSiteApproximation.weighted_low_digits_norm_sq_le (L := L) (2 * k + 2)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE m r q _ σ X hm hrm hMoment hmn hσ hSigmaAux hr hStep hLow hq hs hqBound hX
  have hELeft := hE.mono (le_max_left _ _)
  have hEMid := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hERight := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have hlo := h₁ E hELeft m r q σ X hm hrm hMoment hmn hσ hSigmaAux hr hStep hLow hq hs hqBound hX
  have hrd := h₂ E hEMid m r q σ X hm hrm hMoment hmn hσ hSigmaAux hr hq hX
  have hpi := h₃ E hERight m r q σ X hσ hSigmaAux hr hq hs hX
  have hEData := FixedSiteApproximation.orbit_reps_weight_identity E
  have hEStep := FixedSiteApproximation.four_mul_inv_pow_le_sq E k
  set scaledGather := E.A • E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (fun _ => σ) r)) q X with hZRight
  set centerPoint := E.piSuffixProd σ r X with hPc
  set e := E.g.β ^ 2 * (E.Z ^ (2 * k + 2))⁻¹ with he
  set S := ∑ j ∈ Finset.range r, σ j ^ 2 with hS
  set dimLog := (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) with hDL
  set Q := E.bandWidth * (E.siteImage.card : ℝ) with hQ
  have hvol : E.S.volume3 (E.S.nu2 centerPoint) = 0 := (E.S.stageFactor.center_properties centerPoint centerPoint).2.1
  have hDistCenter : dist (E.S.nu2 centerPoint) ImportedChain.o = norm2 centerPoint.center2 := E.S.stageFactor.dist_center_origin centerPoint
  have hDistSqBound : dist (E.S.nu2 centerPoint) (E.S.nu2 scaledGather) ^ 2 ≤ norm2 centerPoint.center2 ^ 2 + norm2 scaledGather.center2 ^ 2 - 2 * E.S.b scaledGather (E.S.nu2 centerPoint) := by
    have h := (E.S.stageFactor.inner_le_busemann scaledGather centerPoint).2 (E.S.stageFactor.nu2 centerPoint) hvol
    first
      | (rw [E.S.stageFactor.dist_center_origin centerPoint] at h; exact h)
      | (erw [E.S.place.dist_center_origin centerPoint] at h; exact h)
      | (erw [hDistCenter] at h; exact h)
  have hCenteredNormSqLeft : norm2 centerPoint.center2 ^ 2 ≤ norm2 centerPoint ^ 2 :=
    pow_le_pow_left₀ (normOf_nonneg _) (Filtration2.norm_truncation_le E.S.stageFactor.mass_eq_one centerPoint) 2
  have hCenteredNormSqRight : norm2 scaledGather.center2 ^ 2 ≤ norm2 scaledGather ^ 2 :=
    pow_le_pow_left₀ (normOf_nonneg _) (Filtration2.norm_truncation_le E.S.stageFactor.mass_eq_one scaledGather) 2
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
  have hN1Pos : (0 : ℝ) < E.N₁ := by linarith
  have hZPos3 : 0 < E.Z := by linarith [E.hundred_le]
  have he0 : 0 ≤ e := by
    rw [he]; exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (pow_nonneg hZPos3.le _))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg (σ j)
  have hDistSqLe : dist (E.S.nu2 centerPoint) (E.S.nu2 scaledGather) ^ 2 ≤ norm2 centerPoint ^ 2 - Q * S + 3 * e := by linarith
  have h1 : ((E.N₁ : ℝ) - 1) * (norm2 centerPoint ^ 2 - e) ≤ ((E.N₁ : ℝ) - 1) * (dimLog * S) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hMulLe := mul_le_mul_of_nonneg_left hDistSqLe hN1Pos.le
  have hScaledProductEq : (E.N₁ : ℝ) * (Q * S) = ((E.N₁ : ℝ) - 1) * (dimLog * S) := by
    rw [← mul_assoc, hEData]; ring
  have key : (E.N₁ : ℝ) * dist (E.S.nu2 centerPoint) (E.S.nu2 scaledGather) ^ 2 ≤ norm2 centerPoint ^ 2 + 4 * E.N₁ * e := by
    linarith
  have hDistSqFinal : dist (E.S.nu2 centerPoint) (E.S.nu2 scaledGather) ^ 2 ≤ norm2 centerPoint ^ 2 / E.N₁ + 4 * e := by
    rw [← sub_nonneg]
    have hx : norm2 centerPoint ^ 2 / E.N₁ + 4 * e - dist (E.S.nu2 centerPoint) (E.S.nu2 scaledGather) ^ 2 =
        (norm2 centerPoint ^ 2 + 4 * E.N₁ * e - E.N₁ * dist (E.S.nu2 centerPoint) (E.S.nu2 scaledGather) ^ 2) / E.N₁ := by
      field_simp
    rw [hx]
    exact div_nonneg (by linarith) hN1Pos.le
  rw [dist_comm]
  have hBetaZNonneg : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_nonneg E.g.betaPos.le (inv_nonneg.2 (pow_nonneg hZPos3.le _))
  have ha0 : 0 ≤ (Real.sqrt E.N₁)⁻¹ * norm2 centerPoint := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (normOf_nonneg _)
  refine (pow_le_pow_iff_left₀ dist_nonneg (add_nonneg ha0 hBetaZNonneg) two_ne_zero).1 ?_
  have hSqrtSq : ((Real.sqrt E.N₁)⁻¹ * norm2 centerPoint) ^ 2 = norm2 centerPoint ^ 2 / E.N₁ := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hN1Pos.le]
    ring
  have hb2 : 4 * e ≤ (E.g.β * (E.Z ^ k)⁻¹) ^ 2 := by
    rw [he, mul_pow]
    linarith [mul_le_mul_of_nonneg_left hEStep (sq_nonneg E.g.β)]
  have hab := mul_nonneg ha0 hBetaZNonneg
  rw [add_sq]
  linarith

end ZetaTheory.ZeroDensityData2

end
