/- Reading edition
Proves sum, absolute-value, square, and affine-square identities and bounds for
`ProjectiveLineShells.rho2`. Bounds `scaledTentWeight` and shows
`ZeroEstimates.Cone.scaledNormalizedWeight` is at most `max 1 (scaledTentWeight …)`
under the stated window and size hypotheses. Integrates
`pointwise_square_sum_le_high` in `integrated_energy_le_high_gram` to bound the sum of
`nodeEnergyBound` terms by `tableGram` of `highWeightTable` with itself plus
`logPrimeErrorBound`. No germ object is defined in this module.
Warnings: `toGerm_nonneg`, `toGerm_le_three_mul`, and `scaledWeight_le_max_one_germ`
concern `scaledTentWeight`, not a germ. `abs_rho_le_half2` proves `|rho2 r i| ≤ r / 2`,
not a bound by one half. `pointwise_square_sum_le_high` adds a sum of `rho2` squares
to the high-table square sum. `integrated_energy_le_high_gram` adds the
`logPrimeErrorBound` error term.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.O.OddNearestDensityBounds
public import P.Zeta.H.HighWeightTableBounds
public import P.ZeroEstimates.R.RecombinedProfileStabilityAndEnergy
public import P.ZeroEstimates.L.LogMeasureTotalMass

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.HighWeightBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem rho_sum_eq_zero (r : ℕ) : ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i = 0 := by
  have key : ∀ m : ℕ, (∑ i ∈ Finset.range m, (i : ℝ)) * 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring
  have h2 : ∑ i : Fin (r + 1), ((i : ℕ) : ℝ) = ∑ i ∈ Finset.range (r + 1), (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)) (r + 1)
  unfold ProjectiveLineShells.rho2
  rw [Finset.sum_sub_distrib, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 := key (r + 1)
  push_cast at h3 ⊢
  linear_combination (-1 / 2 : ℝ) * h3

theorem abs_rho_le_half2 (i : Fin (r + 1)) : |ProjectiveLineShells.rho2 r i| ≤ r / 2 := by
  unfold ProjectiveLineShells.rho2
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem sum_rho_sq_le (r : ℕ) : ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i ^ 2 ≤ (r + 1) * r ^ 2 := by
  have h : ∀ i : Fin (r + 1), ProjectiveLineShells.rho2 r i ^ 2 ≤ (r : ℝ) ^ 2 := by
    intro i
    have hi := abs_rho_le_half2 i
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [abs_le] at hi
    nlinarith [mul_nonneg (sub_nonneg.2 hi.2) (by linarith [hi.1] : (0 : ℝ) ≤ r / 2 + ProjectiveLineShells.rho2 r i)]
  calc ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i ^ 2 ≤ ∑ _i : Fin (r + 1), (r : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => h i
    _ = (r + 1) * r ^ 2 := by simp

theorem sum_affine_rho_sq_eq (x A : ℝ) :
    ∑ i : Fin (r + 1), (x * ProjectiveLineShells.rho2 r i + A) ^ 2 =
      (r + 1) * A ^ 2 + x ^ 2 * ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i ^ 2 := by
  have e : ∀ i : Fin (r + 1), (x * ProjectiveLineShells.rho2 r i + A) ^ 2 =
      x ^ 2 * ProjectiveLineShells.rho2 r i ^ 2 + 2 * x * A * ProjectiveLineShells.rho2 r i + A ^ 2 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, rho_sum_eq_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem toGerm_nonneg (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ scaledTentWeight a b j μ := le_max_left _ _

theorem toGerm_le_three_mul {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : scaledTentWeight a b j μ ≤ 3 * a * b j μ := by
  unfold scaledTentWeight
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem scaledWeight_le_max_one_germ (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (a : ℝ≥0)
    (b : ℕ → ℝ → ℝ≥0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleWindow p) (hab : 0.76 * ((a : ℝ) * b j μ) ≤ μ) :
    (ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => a • b) j μ : ℝ) ≤ max 1 (scaledTentWeight a b j μ) := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [admissibleWindow, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have hp' : (7 : ℝ) ≤ p := by exact_mod_cast hp
  have hABNonneg : 0 ≤ (a : ℝ) * b j μ := mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have ht : (a : ℝ) * b j μ ≤ 2 * μ := by norm_num at hab; linarith
  have hx : (((a • b) j μ / μ.toNNReal : ℝ≥0) : ℝ) = (a : ℝ) * b j μ / μ := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  have h3 : 3 * ((((a • b) j μ / μ.toNNReal : ℝ≥0)) : ℝ) ≤ 2 * p := by
    rw [hx]
    have : (a : ℝ) * b j μ / μ ≤ 2 := by rw [div_le_iff₀ hμ0]; linarith
    linarith
  obtain ⟨e, he, hd⟩ := exists_odd_density_bound hp hN h3
  have hg : (ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => a • b) j μ : ℝ) =
      μ * (uniformLimitDensity N ((a • b) j μ / μ.toNNReal) : ℝ) := by
    show ((μ.toNNReal * uniformLimitDensity N ((a • b) j μ / μ.toNNReal) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  rw [hg]
  rw [hx] at hd
  have hmul : μ * |(a : ℝ) * b j μ / μ - e| = |(a : ℝ) * b j μ - e * μ| := by
    have h := abs_mul μ ((a : ℝ) * b j μ / μ - e)
    rw [abs_of_pos hμ0] at h
    rw [← h]
    congr 1
    field_simp
  have hle := mul_le_mul_of_nonneg_left hd hμ0.le
  rw [mul_max_of_nonneg _ _ hμ0.le] at hle
  refine hle.trans (max_le ?_ ?_)
  · refine le_max_of_le_left ?_
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    linarith [hμ'.2]
  · have hScaledAbsEq : μ * (1 - 3 * |(a : ℝ) * b j μ / μ - e|) = μ - 3 * |(a : ℝ) * b j μ - e * μ| := by
      rw [← hmul]; ring
    rw [hScaledAbsEq]
    obtain ⟨k, rfl⟩ := he
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      refine le_max_of_le_right ?_
      unfold scaledTentWeight
      refine le_max_of_le_right ?_
      push_cast
      rcases le_total ((a : ℝ) * b j μ) μ with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
    · refine le_max_of_le_left ?_
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have habs : ((2 * k + 1 : ℕ) : ℝ) * μ - (a : ℝ) * b j μ ≤ |(a : ℝ) * b j μ - ((2 * k + 1 : ℕ) : ℝ) * μ| := by
        rw [abs_sub_comm]; exact le_abs_self _
      push_cast at habs ⊢
      nlinarith [mul_le_mul_of_nonneg_right hk' hμ0.le]

theorem pointwise_square_sum_le_high (hp : 7 ≤ p) (L : LayerData p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ highRange L.a → L.b j μ = 0 ∧ L.c j μ = 0) (j : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleWindow p) :
    ∑ i : Fin (r + 1), ((ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => L.a • L.b) j μ : ℝ) * ProjectiveLineShells.rho2 r i +
        ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2)) ^ 2 ≤
      ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 + ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i ^ 2 := by
  have hμ' : 1 < μ ∧ μ < (p : ℝ) := by simpa [admissibleWindow, Set.mem_Ioo] using hμ
  have hμ0 : 0 < μ := by linarith [hμ'.1]
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
  have hBNonneg : (0 : ℝ) ≤ L.b j μ := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hA : ∑ v ∈ N, (((L.a • L.c) j μ : ℝ) + r * ((L.a • L.b) j μ : ℝ) / 2) =
      3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
    rw [Finset.sum_const, hN, nsmul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    push_cast
    ring
  rw [hA, sum_affine_rho_sq_eq]
  have hg0 : (0 : ℝ) ≤ ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => L.a • L.b) j μ := NNReal.coe_nonneg _
  have hWeightNonneg := toGerm_nonneg (L.a : ℝ) L.b j μ
  have hWeightUpper := toGerm_le_three_mul ha L.b j μ
  by_cases hh : μ ∈ highRange (L.a : ℝ)
  · have hScaledALeMu : 0.76 * (L.a : ℝ) ≤ μ := hh
    have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.bLeOne j μ
    have hEval := scaledWeight_le_max_one_germ hp hN L.a L.b j hμ (by nlinarith [mul_le_mul_of_nonneg_left hb1 ha])
    have hk : ∀ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) =
        scaledTentWeight L.a L.b j μ * ProjectiveLineShells.rho2 r i + 3 * L.a * ((L.c j μ : ℝ) + r * (L.b j μ : ℝ) / 2) := by
      intro i
      simp only [highWeightTable, Set.indicator_of_mem hh]
      have hi := abs_rho_le_half2 (r := r) i
      rw [abs_le] at hi
      rw [Real.coe_toNNReal]
      · ring
      · nlinarith [mul_nonneg hWeightNonneg (by linarith [hi.1] : (0 : ℝ) ≤ ProjectiveLineShells.rho2 r i + r / 2),
          mul_nonneg (sub_nonneg.2 hWeightUpper) (by linarith : (0 : ℝ) ≤ r / 2), mul_nonneg ha hc0]
    simp only [hk]
    rw [sum_affine_rho_sq_eq]
    have hg2 : (ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ scaledTentWeight L.a L.b j μ ^ 2 + 1 := by
      rcases le_max_iff.1 hEval with h1 | h1
      · nlinarith
      · nlinarith [mul_le_mul h1 h1 hg0 (hg0.trans h1)]
    nlinarith [mul_le_mul_of_nonneg_right hg2 hS0]
  · obtain ⟨hb, hc⟩ := hhi j μ hh
    have hEval := scaledWeight_le_max_one_germ hp hN L.a L.b j hμ (by rw [hb]; simp; linarith)
    have hWeightZero : scaledTentWeight L.a L.b j μ = 0 := le_antisymm (by rw [hb] at hWeightUpper; simpa using hWeightUpper) hWeightNonneg
    rw [hWeightZero] at hEval
    have hg1 : (ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => L.a • L.b) j μ : ℝ) ≤ 1 := by
      simpa using hEval
    have hG : 0 ≤ ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hb, hc]
    simp only [NNReal.coe_zero, mul_zero, zero_div, add_zero, ne_eq]
    nlinarith [mul_le_mul_of_nonneg_right (show (ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => L.a • L.b) j μ : ℝ) ^ 2 ≤ 1 by nlinarith) hS0]

theorem integrated_energy_le_high_gram (hp : 7 ≤ p) (L : LayerData p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (hhi : ∀ j μ, μ ∉ highRange L.a → L.b j μ = 0 ∧ L.c j μ = 0) :
    ∑ j ∈ Finset.range n, nodeEnergyBound p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      tableGram p n (highWeightTable r L.a L.b L.c) (highWeightTable r L.a L.b L.c) + logPrimeErrorBound p r n := by
  haveI : IsFiniteMeasure (logMeasure p) := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure
  have hWindowMeasurable : MeasurableSet (admissibleWindow p) := by unfold admissibleWindow; exact measurableSet_Ioo
  have hS0 : 0 ≤ ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hRAux := sum_rho_sq_le r
  have hWindowMeasureLeLogP : (logMeasure p).real (admissibleWindow p) ≤ Real.log p := by
    rw [← ZeroEstimates.WeightSum.logMeasure_real_univ]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  have hLogPNonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hLAux7 := highWeightTable_bounded (r := r) L
  have hint : ∀ (i : Fin (r + 1)) (j : ℕ),
      Integrable (fun μ => (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2) ((logMeasure p).restrict (admissibleWindow p)) := by
    intro i j
    obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hLAux7 i
    refine Integrable.mono' (integrable_const ((B : ℝ) ^ 2))
      (((hm j).coe_nnreal_real.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2
  have hSumSqIntegrable : ∀ j : ℕ, Integrable (fun μ => ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2)
      ((logMeasure p).restrict (admissibleWindow p)) := fun j => integrable_finset_sum _ fun i _ => hint i j
  have hSelfPairingEqSum : tableGram p n (highWeightTable r L.a L.b L.c) (highWeightTable r L.a L.b L.c) = ∑ j ∈ Finset.range n,
      ∫ μ in admissibleWindow p, ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 ∂logMeasure p := by
    unfold tableGram ZeroEstimates.Cone.blockMinGram
    simp only [ZeroEstimates.Cone.WindowEstimates2.window_self_pairing_eq_integral_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ fun i _ => hint i j]
  have hBoundEqSum : logPrimeErrorBound p r n = ∑ j ∈ Finset.range n, ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    simp only [logPrimeErrorBound, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hSelfPairingEqSum, hBoundEqSum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold nodeEnergyBound
  have hMeasureMulSumSqLe : (logMeasure p).real (admissibleWindow p) * ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i ^ 2 ≤
      ((r : ℝ) + 1) * r ^ 2 * Real.log p := by
    have := mul_le_mul hWindowMeasureLeLogP hRAux hS0 hLogPNonneg
    linarith
  calc _ ≤ ∫ μ in admissibleWindow p, (∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i ^ 2) ∂logMeasure p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => ?_)
          ((hSumSqIntegrable j).add (integrable_const _)) ?_
        · exact Finset.sum_nonneg fun i _ => sq_nonneg _
        · exact ae_restrict_of_forall_mem hWindowMeasurable fun μ hμ => pointwise_square_sum_le_high hp L hN hhi j hμ
    _ = ∫ μ in admissibleWindow p, ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 ∂logMeasure p +
          (logMeasure p).real (admissibleWindow p) * ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i ^ 2 := by
        rw [integral_add (hSumSqIntegrable j) (integrable_const _), setIntegral_const, smul_eq_mul]
    _ ≤ _ := by linarith

end ZetaTheory.LayerDecomposition.HighWeightBounds
