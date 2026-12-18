/- Reading edition
Defines `roundDownToMultiple`, `roundProfile`, and `quantizedProfileIndices`.
`roundDownToMultiple` rounds a nonnegative real down to a multiple of `ε`. `roundProfile`
applies it pointwise to a profile of type `GaloisWeightFamily L`. `quantizedProfileIndices`
records capped floor codes sampled at `point2`. Proves `on_round_profile`: rounding preserves
`GaloisWeightFamily.On2`. Proves `round_profile_eq_of_code_eq`: equal codes give equal rounded
profiles when both profiles satisfy `GaloisWeightFamily.On2`, both depths are at most `n`, and
`⌊ε⁻¹⌋₊ ≤ N`. Proves `round_profile_energy_error_le`: when `GaloisWeightFamily.On2` holds and `0
< ε`, `energyDistanceSq` between the profile and its rounding is at most `Fintype.card (L ≃ₐ[ℚ]
L) * m * (ε : ℝ) ^ 2 * (g.K * g.η)`. Also proves `grid_cell_subset_window` and
`point_to_model_spec` for cells `g.schemeTensor i`. Assumes the imported
`GaloisWeightFamily.On2`, `energyDistanceSq`, and
`LogWeightedIntegrals.weighted_sq_diff_le_log`. Warning: `schemeTensor` is a shell interval set,
not a tensor. `point_to_model_spec` only proves `point2 g i ∈ g.schemeTensor i`; it states no
model specification.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.L.LogWeightedIntegrals

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.GridProfileQuantization
open ZeroEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def roundDownToMultiple (ε x : ℝ≥0) : ℝ≥0 := ε * (⌊x / ε⌋₊ : ℝ≥0)

theorem round_down_le {ε : ℝ≥0} (x : ℝ≥0) : roundDownToMultiple ε x ≤ x := by
  unfold roundDownToMultiple
  rcases eq_or_ne ε 0 with h | h
  · simp [h]
  · calc ε * (⌊x / ε⌋₊ : ℝ≥0) ≤ ε * (x / ε) := by gcongr; exact Nat.floor_le bot_le
      _ = x := by field_simp

theorem sub_round_down_le {ε : ℝ≥0} (hε : 0 < ε) (x : ℝ≥0) : (x : ℝ) - roundDownToMultiple ε x ≤ ε := by
  have h1 : x / ε < ⌊x / ε⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2 : x < roundDownToMultiple ε x + ε := by
    calc x = ε * (x / ε) := by field_simp
      _ < ε * (⌊x / ε⌋₊ + 1) := mul_lt_mul_of_pos_left h1 hε
      _ = roundDownToMultiple ε x + ε := by unfold roundDownToMultiple; ring
  have : (x : ℝ) < (roundDownToMultiple ε x : ℝ) + ε := by exact_mod_cast h2
  linarith

theorem round_down_monotone (ε : ℝ≥0) : Monotone (roundDownToMultiple ε) := fun x y h => by
  unfold roundDownToMultiple
  gcongr

theorem round_down_zero (ε : ℝ≥0) : roundDownToMultiple ε 0 = 0 := by simp [roundDownToMultiple]

theorem measurable_round_down {f : ℝ → ℝ≥0} (hf : Measurable f) (ε : ℝ≥0) : Measurable fun μ => roundDownToMultiple ε (f μ) := by
  unfold roundDownToMultiple
  exact measurable_const.mul (measurable_from_nat.comp (hf.div_const ε).nat_floor)

def roundProfile (ε : ℝ≥0) (a : GaloisWeightFamily L) : GaloisWeightFamily L := fun τ k μ => roundDownToMultiple ε (a τ k μ)

theorem on_round_profile {g : ExtendedGridPoint} {m : ℕ} {a : GaloisWeightFamily L} (ε : ℝ≥0) (ha : GaloisWeightFamily.On2 g m a) : GaloisWeightFamily.On2 g m (roundProfile ε a) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, hanti, hz⟩, ⟨hc, h0⟩, h1⟩ := ha τ
  refine ⟨⟨fun k => measurable_round_down (hm k) ε, ⟨B, fun k μ => (round_down_le _).trans (hB k μ)⟩,
    fun k μ => round_down_monotone ε (hanti k μ), fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    fun k μ => (round_down_le _).trans (h1 k μ)⟩
  · funext μ
    simp [roundProfile, hz k hk, round_down_zero]
  · simp only [roundProfile]
    rw [hc k i hi μ hμ μ' hμ']
  · simp only [roundProfile]
    rw [h0 k μ hμ, round_down_zero]

theorem grid_cell_subset_window {g : ExtendedGridPoint} {i : ℕ} (hi : i < g.K) {μ : ℝ} (h : μ ∈ g.schemeTensor i) :
    μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
  obtain ⟨h1, h2⟩ := h
  have hη := g.etaPos
  refine ⟨?_, h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) g.betaPos.le)⟩
  · have : g.β ≤ g.β * Real.exp (i * g.η) :=
      le_mul_of_one_le_right g.betaPos.le (Real.one_le_exp (by positivity))
    linarith
  · have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
    nlinarith

def point2 (g : ExtendedGridPoint) (i : ℕ) : ℝ := g.β * Real.exp ((i + 1) * g.η)

theorem point_to_model_spec (g : ExtendedGridPoint) (i : ℕ) : point2 g i ∈ g.schemeTensor i := by
  refine ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.betaPos, le_rfl⟩
  nlinarith [g.etaPos]

def quantizedProfileIndices (g : ExtendedGridPoint) (n N : ℕ) (ε : ℝ≥0) (a : GaloisWeightFamily L) : (L ≃ₐ[ℚ] L) → Fin n → Fin g.K → Fin (N + 1) :=
  fun τ k i => ⟨min N ⌊a τ k (point2 g i) / ε⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem floor_div_le_of_le_one {ε : ℝ≥0} {N : ℕ} (hN : ⌊ε⁻¹⌋₊ ≤ N) {x : ℝ≥0} (hx : x ≤ 1) : ⌊x / ε⌋₊ ≤ N := by
  refine (Nat.floor_mono ?_).trans hN
  simpa [one_div] using div_le_div_of_nonneg_right hx (bot_le : (0 : ℝ≥0) ≤ ε)

theorem round_profile_eq_of_code_eq {g : ExtendedGridPoint} {n N : ℕ} {ε : ℝ≥0} (hN : ⌊ε⁻¹⌋₊ ≤ N) {m m' : ℕ} {a b : GaloisWeightFamily L}
    (ha : GaloisWeightFamily.On2 g m a) (hb : GaloisWeightFamily.On2 g m' b) (hm : m ≤ n) (hm' : m' ≤ n)
    (h : quantizedProfileIndices g n N ε a = quantizedProfileIndices g n N ε b) : roundProfile ε a = roundProfile ε b := by
  funext τ k μ
  simp only [roundProfile]
  by_cases hk : k < n
  · by_cases hμ : ∃ i < g.K, μ ∈ g.schemeTensor i
    · obtain ⟨i, hi, hMuAtI⟩ := hμ
      have hp := point_to_model_spec g i
      rw [(ha τ).2.1.1 k i hi μ hMuAtI _ hp, (hb τ).2.1.1 k i hi μ hMuAtI _ hp]
      have hc := congrArg Fin.val (congrFun (congrFun (congrFun h τ) ⟨k, hk⟩) ⟨i, hi⟩)
      simp only [quantizedProfileIndices] at hc
      rw [min_eq_right (floor_div_le_of_le_one hN ((ha τ).2.2 k _)),
        min_eq_right (floor_div_le_of_le_one hN ((hb τ).2.2 k _))] at hc
      simp only [roundDownToMultiple, hc]
    · push_neg at hμ
      rw [(ha τ).2.1.2 k μ hμ, (hb τ).2.1.2 k μ hμ]
  · push_neg at hk
    rw [(ha τ).1.2.2.2 k (hm.trans hk), (hb τ).1.2.2.2 k (hm'.trans hk)]

theorem round_profile_energy_error_le {g : ExtendedGridPoint} {m : ℕ} {a : GaloisWeightFamily L} (ha : GaloisWeightFamily.On2 g m a) {ε : ℝ≥0} (hε : 0 < ε) :
    energyDistanceSq m a (roundProfile ε a) ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
  have key : ∀ τ k, (∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * a τ k μ / μ) +
      (∫ μ in Set.Ioi (0 : ℝ), (roundProfile ε a τ k μ : ℝ) * roundProfile ε a τ k μ / μ) -
      2 * ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) * roundProfile ε a τ k μ / μ ≤ (ε : ℝ) ^ 2 * (g.K * g.η) := by
    intro τ k
    have hsupp : ∀ μ, a τ k μ ≠ 0 → μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
      intro μ hμ
      by_contra hn
      refine hμ ((ha τ).2.1.2 k μ fun i hi hmem => hn (grid_cell_subset_window hi hmem))
    have hLogRatioEq : Real.log (g.β * Real.exp (g.K * g.η) / g.β) = g.K * g.η := by
      rw [mul_div_cancel_left₀ _ g.betaPos.ne', Real.log_exp]
    rw [← hLogRatioEq]
    refine LogWeightedIntegrals.weighted_sq_diff_le_log ((ha τ).1.1 k) (measurable_round_down ((ha τ).1.1 k) ε) ((ha τ).2.2 k)
      (fun μ => (round_down_le _).trans ((ha τ).2.2 k μ)) g.betaPos ?_ hsupp ?_ ?_
    · exact le_mul_of_one_le_right g.betaPos.le (Real.one_le_exp (by have := g.etaPos; positivity))
    · intro μ hμ
      refine hsupp μ fun h0 => hμ ?_
      simp [roundProfile, h0, round_down_zero]
    · intro μ
      have h1 : ((roundDownToMultiple ε (a τ k μ) : ℝ≥0) : ℝ) ≤ a τ k μ := by exact_mod_cast round_down_le _
      have h2 : 0 ≤ (a τ k μ : ℝ) - (roundDownToMultiple ε (a τ k μ) : ℝ) := by linarith
      rw [abs_of_nonneg h2]
      exact sub_round_down_le hε _
  unfold energyDistanceSq totalCrossEnergy crossEnergy
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ sigma : L ≃ₐ[ℚ] L, ∑ _k ∈ Finset.range m, (ε : ℝ) ^ 2 * (g.K * g.η) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun k _ => key τ k
    _ = Fintype.card (L ≃ₐ[ℚ] L) * m * (ε : ℝ) ^ 2 * (g.K * g.η) := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

end ZetaTheory.RealizationSystem.GridProfileQuantization
