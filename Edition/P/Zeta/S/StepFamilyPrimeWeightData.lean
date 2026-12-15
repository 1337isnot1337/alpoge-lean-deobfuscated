/- Reading edition
Establishes upper and support bounds for weights dominated by the rounding excess, proves
low-frequency vanishing of band-supported step functions, and constructs prime-level
weight data for a step family.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.R.RampProfileLayerConstruction
public import P.Zeta.P.PrimeAdmissibilityBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.RampTable

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams ZetaTheory.LayerDecomposition

theorem weight_bounds_of_le_rounding_excess {r : ℕ} {η : ℝ} {k₀ : ℤ} (hr : 1 ≤ r) {ω : WeightSystem} {i : ℕ}
    (hle : ∀ j k, ω j k ≤ DefectVanishesOn.extendedProfile3 r η k₀ i j k) : (∀ j k, ω j k ≤ 1) ∧ ∀ j k, r ≤ j → ω j k = 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun j k hj => ?_⟩
  · refine (hle j k).trans ?_
    unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr0]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have hNotLt : ¬ j < r := by omega
    unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
    split_ifs <;> simp_all

theorem to_bounded_step_zero_of_lt_lower {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {T : WeightSystem}
    (hT : ∀ j k, ¬ DefectVanishesOn.insideCentralWindow η k → T j k = 0) {μ : ℝ} (hμ : μ < 6 / 5 * h) (j : ℕ) :
    T.toBoundedStep h η j μ = 0 := by
  unfold WeightSystem.toBoundedStep
  split_ifs with h0
  · apply hT
    intro hB
    have hk : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) < Real.log (μ / h) / η := by
      push_cast
      linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).mp hk
    have h2 : Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < μ / h := by
      calc Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < Real.exp (Real.log (μ / h)) :=
            Real.exp_lt_exp.mpr h1
        _ = μ / h := Real.exp_log (div_pos h0 hh)
    have h3 : μ / h < 6 / 5 := by
      rw [div_lt_iff₀ hh]
      linarith
    linarith [hB.1]
  · rfl

theorem exists_step_family_weight_datum : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {stepFamily : Φ × Fin (r + 1) → WeightSystem},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    (∀ α j k, (stepFamily α j k : ℝ) ≤ r * ((stepFamily α j k : ℝ) - stepFamily α (j + 1) k)) →
    (∀ α j k, stepFamily α j k ≤ DefectVanishesOn.extendedProfile3 r η k₀ α.2 j k) → (∀ α j k, ¬ DefectVanishesOn.insideCentralWindow η k → stepFamily α j k = 0) →
    ∀ P ∈ sc.ω.S, ∀ α : Φ × Fin (r + 1), ∃ L : LayerData (P : ℕ) sc.n, (L.a : ℝ) = scaledHeight2 h ∧
      L.b = (stepFamily α).toBoundedStep h η ∧ L.c = WeightSystem.toBoundedStep (fun j k => (r : ℝ≥0) * stepFamily α j k) h η ∧
      ∀ j μ, μ ∉ highRange (L.a : ℝ) → L.b j μ = 0 ∧ L.c j μ = 0 := by
  obtain ⟨c, hc⟩ := exists_prime_admissibility_bounds
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc stepFamily hN hR hst hle hb P hP α
  obtain ⟨hRangeLo, hRangeHi⟩ := weight_bounds_of_le_rounding_excess hN.one_le_r (hle α)
  obtain ⟨_, hp2, h2, hConeMeasurable, -⟩ := hc hN hR P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hh := hN.h_pos
  have hη := hN.etaPos
  have hKEtaNonpos : (k₀ : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hN.hKZeroNonpos) hη.le
  have hExpMulLe : h * Real.exp (k₀ * η) ≤ h := mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr hKEtaNonpos)
  obtain ⟨L, ha, -, -, hbL, hLSpec⟩ := exists_layer_for_step hN (p := (P : ℕ)) (n := sc.n) (lo := 2) le_rfl hp2 hR.r_le
    (by linarith) (fun μ h1 h3 => hConeMeasurable μ (by linarith) (by linarith)) (hst α) hRangeLo hRangeHi (hb α)
  refine ⟨L, ha, hbL, hLSpec, fun j μ hμ => ?_⟩
  have hμ' : μ < 6 / 5 * h := by
    simp only [highRange, Set.mem_setOf_eq, not_le] at hμ
    rw [ha] at hμ
    unfold scaledHeight2 at hμ
    norm_num at hμ
    linarith
  refine ⟨?_, ?_⟩
  · rw [hbL]
    exact to_bounded_step_zero_of_lt_lower hh hη (hb α) hμ' j
  · rw [hLSpec]
    exact to_bounded_step_zero_of_lt_lower hh hη (fun j k hk => by simp [hb α j k hk]) hμ' j

end ZetaTheory.SieveParams.RampTable
