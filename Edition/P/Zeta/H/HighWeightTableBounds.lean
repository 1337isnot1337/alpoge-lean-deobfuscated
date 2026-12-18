/- Reading edition
Proves two properties of `highWeightTable r L.a L.b L.c` for `L : LayerData p n`.
`highWeightTable_bounded` shows `IsDecreasingTable n (highWeightTable r L.a L.b L.c)`.
`highWeightTable_dominated` shows `isInterlaced p (highWeightTable r L.a L.b L.c)`, an interlacing
statement, not a domination relation. The proofs use bounds on `scaledTentWeight` and on
`ProjectiveLineShells.rho2`. Auxiliary lemmas scale a decreasing profile by a constant and bound
`scaledTentWeight` and its variation. Warnings: `hDistConeLe` is alternately `a * x ≤ μ` and `μ ≤
a * x`, with no distance or cone. `hCa` is a bound value, not a proof.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.HighWeightBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem isDecreasingProfile_smul3 {weightDepth : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : ZeroEstimates.IsDecreasingProfile weightDepth b) (hDomLeN : weightDepth ≤ n) (t : ℝ≥0) :
    ZeroEstimates.IsDecreasingProfile n (t • b) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := hb
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) zero_le'
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ha m μ) zero_le'
  · simp only [Pi.smul_apply]
    rw [hz m (hDomLeN.trans hm'), _root_.smul_zero]

theorem scaled_tent_weight_nonneg (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ scaledTentWeight a b j μ := le_max_left _ _

theorem scaled_tent_weight_le_three_mul {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : scaledTentWeight a b j μ ≤ 3 * a * b j μ := by
  unfold scaledTentWeight
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

theorem abs_sub_tent_weight_le {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
    |max 0 (6 * min (a * x) μ - 3 * a * x - 2 * μ) - max 0 (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have hMinExprDiffBound : |(6 * min (a * x) μ - 3 * a * x - 2 * μ) - (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
    rw [abs_le]
    rcases min_cases (a * x) μ with ⟨h1, hDistConeLe⟩ | ⟨h1, hDistConeLe⟩ <;>
      rcases min_cases (a * y) μ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith
  calc _ = |max (6 * min (a * x) μ - 3 * a * x - 2 * μ) 0 - max (6 * min (a * y) μ - 3 * a * y - 2 * μ) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := hMinExprDiffBound

theorem weighted_tent_sum_mono {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
    (hρ : |ρ| ≤ r / 2) :
    3 * a * r * (b j' μ : ℝ) / 2 + scaledTentWeight a b j' μ * ρ ≤ 3 * a * r * (b j μ : ℝ) / 2 + scaledTentWeight a b j μ * ρ := by
  have hb' : (b j' μ : ℝ) ≤ b j μ := by exact_mod_cast hb
  have h := abs_sub_tent_weight_le ha hb' μ
  have hpos : 0 ≤ 3 * a * ((b j μ : ℝ) - b j' μ) := mul_nonneg (by positivity) (by linarith)
  have hm : (scaledTentWeight a b j' μ - scaledTentWeight a b j μ) * ρ ≤ 3 * a * ((b j μ : ℝ) - b j' μ) * (r / 2) := by
    calc _ ≤ |(scaledTentWeight a b j' μ - scaledTentWeight a b j μ) * ρ| := le_abs_self _
      _ = |scaledTentWeight a b j' μ - scaledTentWeight a b j μ| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul h hρ (abs_nonneg _) hpos
  nlinarith

theorem abs_rho_le_half (i : Fin (r + 1)) : |ProjectiveLineShells.rho2 r i| ≤ r / 2 := by
  unfold ProjectiveLineShells.rho2
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

theorem rho_succ_eq_cast_succ_sub_one (i : Fin r) : ProjectiveLineShells.rho2 r i.succ = ProjectiveLineShells.rho2 r i.castSucc - 1 := by
  unfold ProjectiveLineShells.rho2
  simp only [Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

theorem highWeightTable_bounded (L : LayerData p n) : IsDecreasingTable n (highWeightTable r L.a L.b L.c) := by
  obtain ⟨bWitness, ⟨bBoundValue, hBb⟩, hba, hbz⟩ := L.bBounded
  obtain ⟨cWitness, ⟨hCa, hBc⟩, hca, hcz⟩ := L.cBounded
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (hCa + r / 2) + 6 * L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := bWitness m
    have hc := cWitness m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * (L.a : ℝ))))
    unfold scaledTentWeight
    fun_prop
  · simp only [highWeightTable, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ hCa := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.bLeOne m μ
      have hNonneg6 : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have hg0 := scaled_tent_weight_nonneg (L.a : ℝ) L.b m μ
      have hg := scaled_tent_weight_le_three_mul ha L.b m μ
      have hρ := (abs_le.mp (abs_rho_le_half (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : scaledTentWeight L.a L.b m μ * ProjectiveLineShells.rho2 r i ≤ scaledTentWeight L.a L.b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : scaledTentWeight L.a L.b m μ * (r / 2) ≤ 3 * L.a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * hCa := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
  · simp only [highWeightTable, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hcf : (L.b m μ : ℝ) + L.c (m + 1) μ ≤ L.c m μ := by exact_mod_cast L.bAddNextCLe m μ
      have hNonneg6 : (0 : ℝ) ≤ L.b m μ := NNReal.coe_nonneg _
      have h := weighted_tent_sum_mono (r := r) ha L.b (hba m μ) (abs_rho_le_half i)
      nlinarith
    · exact le_refl _
  · funext μ
    have hNonneg6 : L.b m μ = 0 := by simp [hbz m (L.rankLeN.trans hm)]
    have hc0 : L.c m μ = 0 := by simp [hcz m (L.rankLeN.trans hm)]
    have hg : scaledTentWeight L.a L.b m μ = 0 := by
      unfold scaledTentWeight
      rw [hNonneg6]
      simp only [NNReal.coe_zero, mul_zero, sub_zero]
      apply max_eq_left
      have := min_le_left (0 : ℝ) μ
      have := min_le_right (0 : ℝ) μ
      linarith
    simp only [highWeightTable, Set.indicator, Pi.zero_apply]
    rw [hg, hNonneg6, hc0]
    simp

theorem highWeightTable_dominated (L : LayerData p n) : isInterlaced p (highWeightTable r L.a L.b L.c) := by
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [highWeightTable, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [rho_succ_eq_cast_succ_sub_one]
      have := scaled_tent_weight_nonneg (L.a : ℝ) L.b j μ
      nlinarith
    · exact le_refl _
  · simp only [highWeightTable, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      rw [rho_succ_eq_cast_succ_sub_one]
      have hcf : (L.b j μ : ℝ) + L.c (j + 1) μ ≤ L.c j μ := by exact_mod_cast L.bAddNextCLe j μ
      have hb := L.bBounded.2.2.1 j μ
      have h := weighted_tent_sum_mono (r := r) ha L.b hb (abs_rho_le_half i.castSucc)
      have hg := scaled_tent_weight_le_three_mul ha L.b j μ
      have h3 : 3 * (L.a : ℝ) * ((L.b j μ : ℝ) + L.c (j + 1) μ) ≤ 3 * L.a * L.c j μ :=
        mul_le_mul_of_nonneg_left hcf (by positivity)
      nlinarith
    · exact le_refl _

end ZetaTheory.LayerDecomposition.HighWeightBounds
