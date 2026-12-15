/- Reading edition
Studies the exponential grid scale β·exp(iη), proving its multiplicative shift law, and
identifies the bounded step of an interval indicator with the corresponding band profile.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.S.SlotExtensionOfUniformFamilies
public import P.AuxiliaryBounds.G.GaloisRectangleDecrementChains
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.R.ResidueRepresentativesAndFrobenius
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.ZeroEstimates.U.UnramifiedPrimeFactorization

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.BandProfiles
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem grid_value_mono (g : ExtendedGridPoint) {i j : ℕ} (h : i ≤ j) : gridValue g i ≤ gridValue g j := by
  unfold gridValue
  apply mul_le_mul_of_nonneg_left _ g.beta_pos.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.eta_pos.le

theorem gridScale_add (g : ExtendedGridPoint) (i k : ℕ) : gridValue g (i + k) = gridValue g i * Real.exp (k * g.η) := by
  unfold gridValue
  push_cast
  rw [add_mul, Real.exp_add, mul_assoc]

def intervalIndicator3 (i₀ i₁ : ℕ) : ℕ → ℕ := fun i => if i ∈ Finset.Ico i₀ i₁ then 1 else 0

theorem boundedStep_interval_eq_band (g : ExtendedGridPoint) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) :
    (unitWeightRectangle g (intervalIndicator3 i₀ i₁)).toBoundedStep = g.bandIndicatorProfile i₀ i₁ := by
  funext m μ
  simp only [RectangleRepresentation.toBoundedStep, unitWeightRectangle, ExtendedGridPoint.bandIndicatorProfile, one_mul]
  by_cases hm : m = 0
  · subst hm
    simp only [if_true]
    have hsub : Finset.Ico i₀ i₁ ⊆ Finset.range g.K := by
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_range]
      omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro i hi
      simp [intervalIndicator3, hi]
    · intro i _ hi
      simp [intervalIndicator3, hi]
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro i _
    have : ¬ m < intervalIndicator3 i₀ i₁ i := by
      unfold intervalIndicator3
      split_ifs <;> omega
    simp [this]

theorem to_bounded_step_zero (g : ExtendedGridPoint) : (unitWeightRectangle g fun _ => 0).toBoundedStep = 0 := by
  funext m μ
  simp [RectangleRepresentation.toBoundedStep, unitWeightRectangle]

theorem nonempty_interval_dimension_model (K : PrimePowerSetup w c cF sc g cardBound σ p κ) (α₀ : κ) :
    ∃ lo hi : ℝ, g.β ≤ lo ∧ lo ≤ hi ∧ hi ≤ g.β * sc.T ^ 2 ∧
      hi / lo ≤ (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) * (1 - 1 / sc.T) ∧
      singleRectangleChange (g := g) (Setup2.extendProfile (Sum.inl : κ → κ ⊕ Unit) σ fun α => interiorBandProfile g (K.iA α) (residuePrimePower p))
        (.inl α₀) (.inr ()) σ lo hi := by
  classical
  have hβ := g.beta_pos
  have hη := g.eta_pos
  have hEtaLeOne : g.η ≤ 1 := le_trans g.etaLe2 (by norm_num)
  have hBaseLe := K.cardBound_ge_hundred
  have hT := sc.hundred_le_T
  have hP2 : (2 : ℝ) ≤ (underlyingPrime p : ℝ) := by exact_mod_cast p.1.P.2.two_le
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  obtain ⟨hf, hcard⟩ := residueDegree_pos_and_card_quotient (L := L) (P := p.1.P) (RingHom.ker p.1.ι) (natCast_mem_ker p.1.ι)
  have hfd : residueDegree3 p ≤ Fintype.card w.D := by
    rw [w.card_index_eq_finrank2]
    exact (absNorm_eq_pow_and_degree_bounds p).2.2
  have hf' : 0 < residueDegree3 p := hf
  have hq : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) = (underlyingPrime p : ℝ) * residuePrimePower p := by
    rw [hcard]
    unfold residuePrimePower
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hf']
    rfl
  have hOneLePow : 1 ≤ residuePrimePower p := one_le_pow₀ (by linarith)
  have hPowLeCard : residuePrimePower p ≤ cardBound :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega)) K.prime_pow_card_le
  have hExpLeCard : Real.exp (K.iA α₀ * g.η) ≤ cardBound := by
    have := K.hBetaExpLe3 α₀
    exact le_of_mul_le_mul_left this hβ
  have hExpEtaLe : Real.exp g.η ≤ cardBound := by
    have h1 : Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.mpr hEtaLeOne
    have h2 := Real.exp_one_lt_d9
    linarith
  have hBetaCardLe : g.β * cardBound * cardBound ≤ g.β * sc.T ^ 2 := by
    rw [K.T_eq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [← pow_two, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  set a := K.iA α₀ with ha
  set Q := residuePrimePower p with hQ
  set iU := upperBandIndex g a Q with hiU
  have hIULeK : iU ≤ g.K := K.hIndexLeK α₀
  have hSucc : gridValue g (a + 1) = gridValue g a * Real.exp g.η := by
    rw [gridScale_add]; simp
  have hMono : gridValue g a ≤ gridValue g (a + 1) := grid_value_mono g (Nat.le_succ a)
  have hPos : 0 < gridValue g a := by unfold gridValue; positivity
  have hSuccPos : 0 < gridValue g (a + 1) := by unfold gridValue; positivity
  have htop : gridValue g iU ≤ gridValue g a * Q := by
    have h1 : iU ≤ a + ⌊Real.log Q / g.η⌋₊ := by rw [hiU]; unfold upperBandIndex; omega
    refine le_trans (grid_value_mono g h1) ?_
    rw [gridScale_add]
    apply mul_le_mul_of_nonneg_left _ hPos.le
    have hl : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg hOneLePow) hη.le
    have h2 : (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q := by
      have := Nat.floor_le hl
      calc (⌊Real.log Q / g.η⌋₊ : ℝ) * g.η ≤ Real.log Q / g.η * g.η :=
            mul_le_mul_of_nonneg_right this hη.le
        _ = Real.log Q := div_mul_cancel₀ _ hη.ne'
    calc Real.exp (⌊Real.log Q / g.η⌋₊ * g.η) ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr h2
      _ = Q := Real.exp_log (by linarith)
  refine ⟨gridValue g (a + 1), max (gridValue g (a + 1)) (gridValue g a * Q), ?_, le_max_left _ _, ?_, ?_, ?_⟩
  · unfold gridValue
    have : 1 ≤ Real.exp (((a + 1 : ℕ) : ℝ) * g.η) := Real.one_le_exp (by positivity)
    nlinarith
  · apply max_le
    · rw [hSucc]
      calc gridValue g a * Real.exp g.η ≤ g.β * cardBound * cardBound := by
            apply mul_le_mul (K.hBetaExpLe3 α₀) hExpEtaLe (Real.exp_pos _).le (by positivity)
        _ ≤ _ := hBetaCardLe
    · calc gridValue g a * Q ≤ g.β * cardBound * cardBound := by
            apply mul_le_mul (K.hBetaExpLe3 α₀) hPowLeCard (by linarith) (by positivity)
        _ ≤ _ := hBetaCardLe
  · rw [div_le_iff₀ hSuccPos, hq]
    have hHalfLe : (1 : ℝ) / 2 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have hPQ : Q ≤ (underlyingPrime p : ℝ) * Q * (1 - 1 / sc.T) := by
      have : (1 : ℝ) ≤ (underlyingPrime p : ℝ) * (1 - 1 / sc.T) := by nlinarith
      nlinarith
    apply max_le
    · nlinarith
    · calc gridValue g a * Q ≤ gridValue g (a + 1) * Q := mul_le_mul_of_nonneg_right hMono (by linarith)
        _ ≤ gridValue g (a + 1) * ((underlyingPrime p : ℝ) * Q * (1 - 1 / sc.T)) :=
            mul_le_mul_of_nonneg_left hPQ hSuccPos.le
        _ = _ := by ring
  · refine ⟨fun τ' => if τ' = σ then unitWeightRectangle g (intervalIndicator3 (a + 1) iU) else unitWeightRectangle g fun _ => 0,
      fun _ => unitWeightRectangle g fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ'
      by_cases h : τ' = σ
      · subst h
        simp only [Setup2.extendProfile, if_true]
        rw [Sum.inl_injective.extend_apply, boundedStep_interval_eq_band g hIULeK]
        rfl
      · simp only [Setup2.extendProfile, h, if_false, to_bounded_step_zero]
    · intro τ'
      simp only [Setup2.extendProfile, to_bounded_step_zero]
      split_ifs
      · rw [Function.extend_apply']
        · rfl
        · rintro ⟨b, hb⟩; cases hb
      · rfl
    · intro τ' h
      simp [h]
    · intro i
      simp [unitWeightRectangle]
    · intro i
      simp only [if_true, unitWeightRectangle]
      refine ⟨?_, ?_, ?_, ?_⟩
      · first | trivial | rfl
      · first | trivial | exact Nat.zero_le _
      · unfold intervalIndicator3; split_ifs <;> omega
      · intro hiRange
        have hi : i ∈ Finset.Ico (a + 1) iU := by
          by_contra hc; exact hiRange (by simp [intervalIndicator3, hc])
        rw [Finset.mem_Ico] at hi
        refine ⟨grid_value_mono g hi.1, ?_⟩
        exact le_trans (grid_value_mono g hi.2) (le_trans htop (le_max_right _ _))

end ZeroEstimates.Field.Quantitative2.LowerBound.BandProfiles
