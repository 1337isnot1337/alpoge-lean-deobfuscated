/- Reading edition
Derives stability across admissible moduli from stability at the top modulus, allowing a
stronger inverse power error hypothesis.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.T.TopModulusTransferStability
public import P.Zeta.T.TopModulusLiftApproximation
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem top_stability_mono_error {E : ZeroDensityData2 L} {m r : ℕ} {δ δ' : ℝ} {a : GaloisWeightFamily L} (hδ : δ ≤ δ')
    (h : E.highDigitStable m r δ a) : E.highDigitStable m r δ' a :=
  fun hs X H hHPremise => (h hs X H hHPremise).trans hδ

private theorem admissible_modulus_top {E : ZeroDensityData2 L} {m r q : ℕ} (h : E.AdmissibleModulus m r q) : E.AdmissibleModulus m r E.top := by
  have hq : q ≤ E.top := by
    rcases h.2.2 with h3 | h3
    · have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      exact le_trans (Nat.le_mul_of_pos_right q hOneLeUpsilon) h3
    · exact h3.le
  exact ⟨h.1.trans (by exact_mod_cast hq), h.2.1.trans hq, Or.inr rfl⟩

private theorem inv_pow_antitone {Z : ℝ} (hDataZ : 1 ≤ Z) {k k' : ℕ} (h : k ≤ k') : (Z ^ k')⁻¹ ≤ (Z ^ k)⁻¹ :=
  inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hDataZ) _) (pow_le_pow_right₀ hDataZ h)

theorem profile_stability_of_top_stability : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (a : GaloisWeightFamily L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → GaloisWeightFamily.On2 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.highDigitStable m r (E.Z ^ k')⁻¹ a → E.liftStable m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨c₁, h₁⟩ := LiftToTopModulus.top_modulus_transfer_dist_le (L := L) (k + 3)
  obtain ⟨k₂, c₂, h₂⟩ := LiftToTopModulus.exists_top_lift_close_gathered (L := L) (k + 3)
  refine ⟨max k₂ (k + 3), max c₁ c₂, ?_⟩
  intro E hE m r a hm hMAux hmn ha hr hT q q' _ _ X X' hq hq' hX hX' hres
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hτ : 0 < E.sc.τ := E.sc.tauPos
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hT₂ : E.highDigitStable m r (E.Z ^ k₂)⁻¹ a :=
    top_stability_mono_error (inv_pow_antitone hOneLeZ (le_max_left _ _)) hT
  have hT₃ : E.highDigitStable m r ε a := top_stability_mono_error (inv_pow_antitone hOneLeZ (le_max_right _ _)) hT
  have lift : ∀ (q₀ : ℕ) [NeZero q₀] (X₀ : SampleDomain → ResidueVector E.w.D q₀), E.AdmissibleModulus m r q₀ → Uniform2 X₀ →
      ∃ Y : SampleDomain → ResidueVector E.w.D E.top, Uniform2 Y ∧ prob (fun o => E.upper_companion r Y o ≠ E.upper_companion r X₀ o) ≤ E.sc.τ / 16 ∧
        dist (E.restrictedGather a q₀ X₀) (E.restrictedGather a E.top Y) ≤ ε := by
    intro q₀ _ X₀ hq₀ hXZero
    rcases hq₀.2.2 with hqt | hqt
    · exact h₂ E (hE.mono (le_max_right _ _)) m r a hm hMAux hmn ha hr hT₂ q₀ X₀ hq₀ hqt hXZero
    · subst hqt
      refine ⟨X₀, hXZero, ?_, ?_⟩
      · rw [TowerApproximation.prob_eq_zero_of_impossible (fun o h => h rfl)]
        positivity
      · exact le_of_eq_of_le (dist_eq_zero.mpr rfl) hε0
  obtain ⟨Y, hY, hLiftAux, hLiftSpec⟩ := lift q X hq hX
  obtain ⟨Y', hY', hLiftAux2, hLiftPrimeSpec⟩ := lift q' X' hq' hX'
  have hDisagreeLeQuarterTau : prob (fun o => E.upper_companion r Y o ≠ E.upper_companion r Y' o) ≤ E.sc.τ / 4 := by
    have h12 : prob (fun o => E.upper_companion r Y o ≠ E.upper_companion r X' o) ≤ E.sc.τ / 16 + E.sc.τ / 8 :=
      TowerApproximation.event_measure_le_add_of_imp_or hLiftAux hres (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2)))
    have hDisagreeLeSum : prob (fun o => E.upper_companion r Y o ≠ E.upper_companion r Y' o) ≤ (E.sc.τ / 16 + E.sc.τ / 8) + E.sc.τ / 16 :=
      TowerApproximation.event_measure_le_add_of_imp_or h12 hLiftAux2 (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2).symm))
    linarith
  have hmid := h₁ E (hE.mono (le_max_left _ _)) m r a hm hMAux hmn ha hr (admissible_modulus_top hq) ε hT₃ Y Y' hY hY' hDisagreeLeQuarterTau
  have hFiveEpsLeInvZPow : 5 * ε ≤ (E.Z ^ k)⁻¹ := by
    have hFiveLeZCube : (5 : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by norm_num) (le_trans E.hundred_le (le_self_pow₀ hOneLeZ (by norm_num)))
    have hpos : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos hOneLeZ) _
    rw [hε, pow_add, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    calc (E.Z ^ k)⁻¹ * (5 * (E.Z ^ 3)⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  calc dist (E.restrictedGather a q X) (E.restrictedGather a q' X')
      ≤ dist (E.restrictedGather a q X) (E.restrictedGather a E.top Y) + dist (E.restrictedGather a E.top Y) (E.restrictedGather a E.top Y') +
          dist (E.restrictedGather a E.top Y') (E.restrictedGather a q' X') := dist_triangle4 _ _ _ _
    _ ≤ ε + (2 * ε + ε) + ε := by
          rw [dist_comm (E.restrictedGather a E.top Y')]
          gcongr
    _ = 5 * ε := by ring
    _ ≤ (E.Z ^ k)⁻¹ := hFiveEpsLeInvZPow

end ZetaTheory.ZeroDensityData2

end
