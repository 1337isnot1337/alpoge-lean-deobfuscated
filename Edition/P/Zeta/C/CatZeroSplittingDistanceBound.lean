/- Reading edition
In a complete CAT(0) cone, derives closeness of two almost-maximizing points from norm,
barycenter-distance and pairing hypotheses, then applies it to force an approximation
property for a bounded profile.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.D.DistanceFromApproximateGramBounds
public import P.Zeta.S.StabilizerFixedGramDecay
public import P.Zeta.G.GatheredRowAndSumNormBounds
public import P.Zeta.T.TopModulusProfileSizeBounds
public import P.Zeta.D.DigitEquivalenceAndHighDigitReplacement
public import P.Zeta.T.TopDigitAssemblyAndRowStability
public import P.Zeta.H.HighDigitReplacementWitness

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

namespace ExistenceBounds

theorem dist_le_of_almost_maximal {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {x₁ x₂ y₁ y₂ Φ R : X}
    {g Z T M K : ℝ} (hDataZ : 100 ≤ Z) (hK : 1 ≤ K) (hM : 1 ≤ M) (hOneLeT5 : (K ^ 2 * Z ^ 4) ^ 2 ≤ T)
    (hOneLeTSq : K ^ 2 * Z ^ 4 * M * Z ^ 2 ≤ T) (hg : g ≤ Z ^ 3) (hn₁ : norm2 y₁ ^ 2 ≤ g + T⁻¹)
    (hn₂ : norm2 y₂ ^ 2 ≤ g + T⁻¹) (hΦ : dist Φ R ≤ √g + (K ^ 2 * Z ^ 4)⁻¹)
    (hi₁ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ pairing2 Φ x₁) (hi₂ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ pairing2 Φ x₂)
    (hd₁ : dist x₁ y₁ ≤ (T ^ 2)⁻¹) (hd₂ : dist x₂ y₂ ≤ (T ^ 2)⁻¹) (hR : norm2 R ≤ M * (Z * T))
    (hS : pairing2 R (y₁ ⊞₂ y₂) ≤ norm2 (y₁ ⊞₂ y₂) * (K ^ 2 * Z ^ 4)⁻¹) : dist y₁ y₂ ≤ K⁻¹ := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = K ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hW] at hOneLeT5 hOneLeTSq hΦ hi₁ hi₂ hS
  have hOneLeZ : 1 ≤ Z := by linarith
  have hHundredLeZFourth : 100 ≤ Z ^ 4 := hDataZ.trans (le_self_pow₀ hOneLeZ (by norm_num))
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hWLarge : 100 ≤ W := by
    rw [hW]
    have := mul_le_mul hK2 hHundredLeZFourth (by norm_num) (by linarith)
    linarith
  have hWPos : 0 < W := by linarith
  have hTPos : 0 < T := lt_of_lt_of_le (pow_pos hWPos 2) hOneLeT5
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = W⁻¹ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = T⁻¹ := ⟨_, rfl⟩
  rw [← hw] at hΦ hi₁ hi₂ hS
  rw [← ht] at hn₁ hn₂
  have hw0 : 0 < w := by rw [hw]; exact inv_pos.2 hWPos
  have hwLeOneDivHundred : w ≤ 1 / 100 := by
    rw [hw, one_div]
    exact inv_anti₀ (by norm_num) hWLarge
  have htPos : 0 < t := by rw [ht]; exact inv_pos.2 hTPos
  have htLeWSq : t ≤ w ^ 2 := by
    rw [ht, hw, inv_pow]
    exact inv_anti₀ (pow_pos hWPos 2) hOneLeT5
  have hww : w ^ 2 ≤ w / 100 := by
    have := mul_le_mul_of_nonneg_left hwLeOneDivHundred hw0.le
    rw [sq]
    linarith
  have hMZSqMulTLeW : M * Z ^ 2 * t ≤ w := by
    rw [ht, hw, ← div_eq_mul_inv, div_le_iff₀ hTPos, ← div_eq_inv_mul, le_div_iff₀ hWPos]
    linarith
  have hTMulInvEqOne : T * t = 1 := by rw [ht]; exact mul_inv_cancel₀ hTPos.ne'
  have hInvTSqEq : (T ^ 2)⁻¹ = t ^ 2 := by rw [ht, inv_pow]
  rw [hInvTSqEq] at hd₁ hd₂
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √g := ⟨_, rfl⟩
  rw [← hs] at hΦ
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hSLeZSq : s ≤ Z ^ 2 := by
    have hZCubeLeFourth : Z ^ 3 ≤ Z ^ 4 := pow_le_pow_right₀ hOneLeZ (by norm_num)
    calc s = √g := hs
      _ ≤ √((Z ^ 2) ^ 2) := Real.sqrt_le_sqrt (by linarith [show (Z ^ 2) ^ 2 = Z ^ 4 by ring])
      _ = Z ^ 2 := Real.sqrt_sq (by positivity)
  have hgs : g ≤ s ^ 2 ∧ s ^ 2 ≤ g + t := by
    rcases le_or_gt 0 g with hg0 | hg0
    · rw [hs, Real.sq_sqrt hg0]
      exact ⟨le_rfl, by linarith⟩
    · rw [hs, Real.sqrt_eq_zero_of_nonpos hg0.le]
      have := sq_nonneg (norm2 y₁)
      constructor <;> norm_num <;> linarith
  have hy : ∀ y : X, norm2 y ^ 2 ≤ g + t → norm2 y ≤ s + w := by
    intro y hy
    by_contra h
    push_neg at h
    have h1 := mul_self_lt_mul_self (add_nonneg hs0 hw0.le) h
    have h2 : (s + w) * (s + w) = s ^ 2 + w ^ 2 + 2 * (s * w) := by ring
    have h3 : norm2 y * norm2 y = norm2 y ^ 2 := by ring
    have h4 := mul_nonneg hs0 hw0.le
    linarith [hgs.1]
  have hq : ∀ x y : X, pairing2 Φ x - (dist Φ R + norm2 R) * dist x y ≤ pairing2 Φ y := by
    intro x y
    have q := inner_four_point_le Φ R x y
    have a := abs_inner_sub_le_norm_mul_dist R x y
    have e : (dist Φ R + norm2 R) * dist x y = dist Φ R * dist x y + norm2 R * dist x y := by ring
    linarith [le_abs_self (pairing2 R x - pairing2 R y)]
  have hScaledDistLeTwoW : ∀ x y : X, dist x y ≤ t ^ 2 → (dist Φ R + norm2 R) * dist x y ≤ 2 * w := by
    intro x y hxy
    have h0 := dist_nonneg (x := x) (y := y)
    have hNormRNonneg := normOf_nonneg R
    have hb : 0 ≤ Z ^ 2 + 1 + M * (Z * T) :=
      add_nonneg (by positivity) (mul_nonneg (by linarith) (mul_nonneg (by linarith) hTPos.le))
    have h1 : (dist Φ R + norm2 R) * dist x y ≤ (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 :=
      mul_le_mul (by linarith) hxy h0 hb
    have h2 : (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 = (Z ^ 2 + 1) * t * t + M * Z * (T * t) * t := by ring
    rw [hTMulInvEqOne, mul_one] at h2
    have h5 : Z ^ 2 * t ≤ M * Z ^ 2 * t := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg (sq_nonneg Z) htPos.le)
      linarith
    have hZSqAddOneMulT : (Z ^ 2 + 1) * t = Z ^ 2 * t + t := by ring
    have h3 : (Z ^ 2 + 1) * t ≤ 1 := by linarith
    have h7 := mul_le_mul_of_nonneg_right h3 htPos.le
    have hp : 0 ≤ M * Z * t := mul_nonneg (mul_nonneg (by linarith) (by linarith)) htPos.le
    have hMulHundredLeMulZ := mul_le_mul_of_nonneg_left hDataZ hp
    have hMZTMulZEq : M * Z * t * Z = M * Z ^ 2 * t := by ring
    linarith
  have hy₁ := hy y₁ hn₁
  have hy₂ := hy y₂ hn₂
  have hQFirst := hq x₁ y₁
  have hSecondPairBound := hq x₂ y₂
  have he₁ := hScaledDistLeTwoW x₁ y₁ hd₁
  have he₂ := hScaledDistLeTwoW x₂ y₂ hd₂
  have hNormBoxYNonneg := normOf_nonneg (y₁ ⊞₂ y₂)
  have hS' := mul_le_mul_of_nonneg_left (show w ≤ 4 * w by linarith) hNormBoxYNonneg
  have key := dist_sq_le_of_gram_bounds2 (x₁ := y₁) (x₂ := y₂) (Φ := Φ) (R := R) (s := s) (ε := 4 * w) hs0
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [hgs.2]) (by linarith [hgs.2])
    (by linarith)
  have hfin : 8 * (4 * w) * (3 * s + 2 * (4 * w) + 1) ≤ (K⁻¹) ^ 2 := by
    have hZ2 : 10000 ≤ Z ^ 2 := by
      have := mul_le_mul hDataZ hDataZ (by norm_num) (by linarith)
      rw [sq]
      linarith
    have hA : 3 * s + 2 * (4 * w) + 1 ≤ 4 * Z ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 8 * (4 * w))
    have hz : 128 * Z ^ 2 * (Z ^ 4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos (by linarith) 4)]
      have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ Z ^ 2 by linarith) (sq_nonneg Z)
      linarith [show Z ^ 4 = Z ^ 2 * Z ^ 2 by ring]
    have h2 : 128 * Z ^ 2 * w ≤ (K⁻¹) ^ 2 := by
      rw [hw, hW, inv_pow]
      calc 128 * Z ^ 2 * (K ^ 2 * Z ^ 4)⁻¹ = (K ^ 2)⁻¹ * (128 * Z ^ 2 * (Z ^ 4)⁻¹) := by
            rw [mul_inv]; ring
        _ ≤ (K ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = (K ^ 2)⁻¹ := mul_one _
    have e : 8 * (4 * w) * (4 * Z ^ 2) = 128 * Z ^ 2 * w := by ring
    linarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 (by linarith)) two_ne_zero).1 (key.trans hfin)

end ExistenceBounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem descent_of_two_gram_lower_bounds : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (a : GaloisWeightFamily L) {ν : Type} [Fintype ν] [DecidableEq ν] (b : ν → GaloisWeightFamily L) (q : ν → ℕ)
      [∀ i, NeZero (q i)] (coords3 : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r))
      (H₁ H₂ : SampleDomain → ResidueVector E.w.D (E.complementModulus r)) (A₁ A₂ : SampleDomain → ResidueVector E.w.D E.top) (Φ : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → GaloisWeightFamily.On2 E.g m a →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.SizeParams m (b i) (q i)) →
      Uniform2 (fun ω => (Ê ω, H₁ ω, H₂ ω, fun i => coords3 i ω)) → Uniform2 A₁ → Uniform2 A₂ →
      prob (fun ω => E.w.galoisIntegerLift 1 A₁ ω ≠ E.w.galoisIntegerLift 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 H₁ ω) ≤ E.sc.τ / 4 →
      prob (fun ω => E.w.galoisIntegerLift 1 A₂ ω ≠ E.w.galoisIntegerLift 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.galoisIntegerLift 1 H₂ ω) ≤ E.sc.τ / 4 →
      dist Φ (E.S.reduce2 (E.combinedOutput b q coords3)) ≤ Real.sqrt (totalCrossEnergy m a a) + (E.Z ^ k')⁻¹ →
      totalCrossEnergy m a a - (E.Z ^ k')⁻¹ ≤ pairing2 Φ (E.restrictedGather a E.top A₁) →
      totalCrossEnergy m a a - (E.Z ^ k')⁻¹ ≤ pairing2 Φ (E.restrictedGather a E.top A₂) →
      E.highDigitStable m r (E.Z ^ k)⁻¹ a := by
  intro κ k
  obtain ⟨c₁, hS⟩ := ExistenceBounds.gram_gather_sum_fixed_le_norm_mul (L := L) κ (2 * k + 4)
  obtain ⟨c₂, hN⟩ := ExistenceBounds.norm_rows_sq_le_self_pairing_add (L := L)
  obtain ⟨c₃, hThirdBound⟩ := ExistenceBounds.norm_transfer_gather_sum_le_card_mul (L := L)
  obtain ⟨c₄, hG⟩ := ExistenceBounds.profile_self_pairing_le_cube (L := L)
  obtain ⟨cFamily, hF⟩ := ExistenceBounds.size_params_top (L := L)
  obtain ⟨c₆, hA⟩ := ExistenceBounds.dist_rows_le_of_lift_agreement (L := L)
  obtain ⟨cAux, hAuxBound2⟩ := ExistenceBounds.replace_high_digits_assemble (L := L)
  obtain ⟨cUpper, hUp⟩ := ExistenceBounds.nondegenerate_assemble_pair (L := L)
  obtain ⟨cStep, hStepLe⟩ := ExistenceBounds.nondegenerate_assembled_copy (L := L)
  obtain ⟨cFixedBox, hFixed⟩ := ExistenceBounds.fixed_box (L := L)
  obtain ⟨cThreshold2, hT⟩ := ExistenceBounds.replacement_bound_of_witness (L := L)
  refine ⟨2 * k + 4, c₁ + c₂ + c₃ + c₄ + cFamily + c₆ + cAux + cUpper + cStep + cFixedBox + cThreshold2 + (4 * k + κ + 20), ?_⟩
  intro E hE m r a ν _ _ b q _ coords3 Ê H₁ H₂ A₁ A₂ Φ hν hm1 hmBound hmn ha hr hb hU hA₁ hA₂ hp₁ hp₂ hΦ hi₁ hi₂
  have ok : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + cFamily + c₆ + cAux + cUpper + cStep + cFixedBox + cThreshold2 + (4 * k + κ + 20) →
      E.withinBounds c' := fun c' h => ZeroDensityData2.withinBounds.mono h hE
  obtain ⟨hU', hMoment, hFirstCond2, hSecondCond, hUX⟩ := ExistenceBounds.nondegenerate_quad_projections hU
  have hMemAll : E.SizeParams m a E.top := hF E (ok _ (by omega)) m a hm1 hmn hmBound ha
  have hu₁ := hStepLe E (ok _ (by omega)) r Ê H₁ hr hFirstCond2
  have hu₂ := hStepLe E (ok _ (by omega)) r Ê H₂ hr hSecondCond
  have hFirstA := hA E (ok _ (by omega)) m r a Ê H₁ A₁ hMemAll hr hFirstCond2 hA₁ hp₁
  have hSecondA := hA E (ok _ (by omega)) m r a Ê H₂ A₂ hMemAll hr hSecondCond hA₂ hp₂
  have hn₁ := hN E (ok _ (by omega)) m E.top a (E.liftWithHighMod r Ê H₁ E.top) hMemAll hu₁
  have hn₂ := hN E (ok _ (by omega)) m E.top a (E.liftWithHighMod r Ê H₂ E.top) hMemAll hu₂
  have hfix := hFixed E (ok _ (by omega)) m r a Ê H₁ H₂ hMemAll hr hMoment
  have hJointS := hS E (ok _ (by omega)) m b q coords3 (fun ω => (Ê ω, H₁ ω, H₂ ω)) _ hν hb hU' hfix
  have hnR := hThirdBound E (ok _ (by omega)) m b q coords3 hb hUX
  have hMomentG := hG E (ok _ (by omega)) m a ha hmBound
  have hDataZ : 100 ≤ E.Z := E.hundred_le
  have hOneLeZ : 1 ≤ E.Z := by linarith
  have hZPowLeT : E.Z ^ (4 * k + κ + 20) ≤ E.sc.T := (ok _ (by omega)).2.1
  have hZPowSqMulFourth : (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) := by ring
  have hOneLeT5 : ((E.Z ^ k) ^ 2 * E.Z ^ 4) ^ 2 ≤ E.sc.T := by
    rw [hZPowSqMulFourth, ← pow_mul]
    exact (pow_le_pow_right₀ hOneLeZ (by omega)).trans hZPowLeT
  have hOneLeTSq : (E.Z ^ k) ^ 2 * E.Z ^ 4 * E.Z ^ κ * E.Z ^ 2 ≤ E.sc.T := by
    rw [hZPowSqMulFourth, ← pow_add, ← pow_add]
    exact (pow_le_pow_right₀ hOneLeZ (by omega)).trans hZPowLeT
  have hR : norm2 (E.S.reduce2 (E.combinedOutput b q coords3)) ≤ E.Z ^ κ * (E.Z * E.sc.T) :=
    hnR.trans (mul_le_mul_of_nonneg_right hν (mul_nonneg (by linarith) (le_trans (pow_nonneg (by linarith) _) hZPowLeT)))
  rw [← hZPowSqMulFourth] at hΦ hi₁ hi₂ hJointS
  have hCombinedBound := ExistenceBounds.dist_le_of_almost_maximal hDataZ (one_le_pow₀ hOneLeZ) (one_le_pow₀ hOneLeZ) hOneLeT5 hOneLeTSq hMomentG hn₁ hn₂
    hΦ hi₁ hi₂ hFirstA hSecondA hR hJointS
  have hUpperEstimate := hUp E (ok _ (by omega)) r Ê H₁ H₂ hr hMoment
  refine hT E (ok _ (by omega)) m r _ a hMemAll (E.liftWithHighMod r Ê H₁ E.top) H₂ hUpperEstimate ?_
  rw [hAuxBound2 E (ok _ (by omega)) r Ê H₁ H₂ hr]
  exact hCombinedBound

end ZetaTheory.ZeroDensityData2

end
