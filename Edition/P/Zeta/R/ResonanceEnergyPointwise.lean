/- Reading edition
Proves the centered coefficients sum to zero and are bounded by r/2, expresses table
energies as integrals, and establishes a pointwise energy inequality for odd-resonance
tables plus measurability and boundedness.
-/

module

public import P.Zeta.R.ResonanceCoordinateSplit
public import P.ZeroEstimates.R.RecombinedProfileStabilityAndEnergy
public import P.ZeroEstimates.L.LogMeasureTotalMass

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

namespace ResonanceEnergy

theorem sum_rho_eq_zero (r : ℕ) : ∑ i : Fin (r + 1), ProjectiveLineShells.rho2 r i = 0 := by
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

theorem abs_rho_le_half3 {r : ℕ} (i : Fin (r + 1)) : |ProjectiveLineShells.rho2 r i| ≤ r / 2 := by
  unfold ProjectiveLineShells.rho2
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith


theorem logInner_cutOut_eq_integral (f g : ℝ → ℝ≥0) :
    logInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p g) = ∫ μ in admissibleWindow p, (f μ : ℝ) * g μ ∂logMeasure p := by
  unfold logInner ZeroEstimates.cut2
  rw [← integral_indicator ZeroEstimates.Cone.WindowEstimates2.measurableSet_admissibleWindow2]
  congr 1
  funext μ
  by_cases h : μ ∈ admissibleWindow p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem sum_sq_le_of_sum_eq_zero_and_slope_le {ι : Type} (s : Finset ι) (ρ : ι → ℝ) (hρ : ∑ i ∈ s, ρ i = 0) {A a g M D : ℝ} (hg : 0 ≤ g)
    (hGZeroOrLe : g = 0 ∨ g ≤ 2 * M - 3 * a - D) :
    ∑ i ∈ s, (A + g * ρ i) ^ 2 ≤
      ∑ i ∈ s, (A + g * ρ i) * (A - 3 * a * ρ i + 2 * ρ i * M) - D * ∑ i ∈ s, ρ i * (A + g * ρ i) := by
  have hS : 0 ≤ ∑ i ∈ s, ρ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : ∑ i ∈ s, (A + g * ρ i) * (A - 3 * a * ρ i + 2 * ρ i * M) - D * ∑ i ∈ s, ρ i * (A + g * ρ i) -
      ∑ i ∈ s, (A + g * ρ i) ^ 2 = (2 * M - 3 * a - D - g) * (A * ∑ i ∈ s, ρ i + g * ∑ i ∈ s, ρ i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hρ, mul_zero, zero_add] at key
  rcases hGZeroOrLe with h0 | hle
  · subst h0
    simp only [zero_mul, add_zero] at key ⊢
    nlinarith [key]
  · have : 0 ≤ (2 * M - 3 * a - D - g) * (g * ∑ i ∈ s, ρ i ^ 2) :=
      mul_nonneg (by linarith) (mul_nonneg hg hS)
    linarith

theorem sum_add_weighted_sum_comm {ι κ : Type} (N : Finset κ) (s : Finset ι) (Y otherTerm : κ → ι → ℝ) (K : ι → ℝ) :
    ∑ v ∈ N, (∑ i ∈ s, Y v i * K i + ∑ i ∈ s, otherTerm v i * K i) = ∑ i ∈ s, K i * ∑ v ∈ N, (Y v i + otherTerm v i) := by
  calc ∑ v ∈ N, (∑ i ∈ s, Y v i * K i + ∑ i ∈ s, otherTerm v i * K i)
      = ∑ v ∈ N, ∑ i ∈ s, (Y v i + otherTerm v i) * K i := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i ∈ s, ∑ v ∈ N, (Y v i + otherTerm v i) * K i := Finset.sum_comm
    _ = ∑ i ∈ s, K i * ∑ v ∈ N, (Y v i + otherTerm v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring

theorem min_sub_le_min_natSub {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (e c : ℕ) :
    min a (e * μ) - c * μ ≤ min a (((e - c : ℕ) : ℝ) * μ) := by
  rcases le_total c e with hce | hce
  · rw [Nat.cast_sub hce]
    rcases le_total a ((e - c) * μ) with h | h
    · rw [min_eq_left h]
      have := min_le_left a (e * μ)
      have : 0 ≤ (c : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hμ
      linarith
    · rw [min_eq_right h]
      have := min_le_right a (e * μ)
      nlinarith
  · rw [Nat.sub_eq_zero_of_le hce, Nat.cast_zero, zero_mul, min_eq_right ha]
    have h1 := min_le_right a (e * μ)
    have h2 : (e : ℝ) * μ ≤ c * μ := mul_le_mul_of_nonneg_right (by exact_mod_cast hce) hμ
    linarith

theorem resonance_pointwise_energy_le (L : LayerData p n) {B : Set ℝ} (hB : isIndicatorOn L B) {r : ℕ} {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (hSumAddDeltaLe : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) (j : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleWindow p) :
    ∑ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 ≤
      ∑ v ∈ N, (∑ i : Fin (r + 1), (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) *
            (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) +
          ∑ i : Fin (r + 1), (complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ) *
            (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ)) -
        δ * ∑ i : Fin (r + 1), 2 * rho2 r i * ((oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) * μ) := by
  have hμ1 : 1 < μ := by
    have : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    exact this.1
  have hμ0 : 0 < μ := by linarith
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  by_cases hU : μ ∈ nearMultipleSet L.a B e ∧ j < L.weightDepth
  · obtain ⟨hMuSpec, hj⟩ := hU
    have hMuMemB : μ ∈ B := hMuSpec.1.1
    have hMuNotMem : μ ∉ highRange L.a := hMuSpec.1.2
    have hAbsDiffLtMuThird : |(L.a : ℝ) - e * μ| < μ / 3 := hMuSpec.2
    have hMuUpper : μ < 0.76 * L.a := by
      have : ¬ (0.76 * (L.a : ℝ) ≤ μ) := hMuNotMem
      linarith
    have hb : (L.b j μ : ℝ) = 1 := by
      rw [hB.2 j μ hMuNotMem, if_pos ⟨hj, hMuMemB⟩]
      rfl
    set A : ℝ := 3 * L.a * ((L.c j μ : ℝ) + r / 2) with hADef3
    set g : ℝ := multipleTentWeight L.a e μ with hgDef3
    have hg0 : 0 ≤ g := le_max_left _ _
    have hMuBound4 : g ≤ μ := by
      refine max_le hμ0.le ?_
      have := abs_nonneg ((L.a : ℝ) - e * μ)
      linarith
    have hc0 : (0 : ℝ) ≤ L.c j μ := NNReal.coe_nonneg _
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hAffineEq : ∀ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) = A + g * rho2 r i := by
      intro i
      simp only [oddResonanceTable, Set.indicator_of_mem hMuSpec, if_pos hj]
      rw [Real.coe_toNNReal]
      have hi := (abs_le.1 (abs_rho_le_half3 (r := r) i))
      have h1 : -(g * (r / 2)) ≤ g * rho2 r i := by nlinarith
      have h2 : g * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : (0 : ℝ) ≤ 3 * L.a * L.c j μ := by positivity
      nlinarith
    have hm : ∀ v, (indicatorCappedWeight L.a (nearMultipleSet L.a B e) (e - c v) μ : ℝ) = min (L.a : ℝ) (((e - c v : ℕ) : ℝ) * μ) := by
      intro v
      simp only [indicatorCappedWeight, Set.indicator_of_mem hMuSpec]
      rw [Real.coe_toNNReal]
      exact le_min ha (mul_nonneg (Nat.cast_nonneg _) hμ0.le)
    have hShiftLeA : ∀ v, indicatorCappedWeight L.a (nearMultipleSet L.a B e) (e - c v) μ ≤ L.a := by
      intro v
      rw [← NNReal.coe_le_coe, hm v]
      exact min_le_left _ _
    set m : OnePoint (ZMod p) → ℝ := fun v => min (L.a : ℝ) (((e - c v : ℕ) : ℝ) * μ) with hmDef2
    have hy : ∀ v (i : Fin (r + 1)), (cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) = (r - i : ℝ) * m v := by
      intro v i
      simp only [cappedMonomialTable, NNReal.coe_mul, NNReal.coe_natCast, hm v, hb, mul_one]
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 i.2)]
    have hy0 : ∀ v (i : Fin (r + 1)), (complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ) =
        (i : ℝ) * (L.a - m v) + L.a * L.c j μ := by
      intro v i
      simp only [complementCoord, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sub (hShiftLeA v), hm v, hb,
        mul_one, Fin.val_rev]
      have : r - (r + 1 - ((i : ℕ) + 1)) = (i : ℕ) := by have := i.2; omega
      rw [this]
    have hSumOverN : ∀ i : Fin (r + 1), ∑ v ∈ N, ((cappedMonomialTable r L.a (nearMultipleSet L.a B e) (e - c v) L.b i j μ : ℝ) +
        (complementCoord r L.a (nearMultipleSet L.a B e) (e - c v) L.b L.c (Fin.rev i) j μ : ℝ)) =
          A - 3 * L.a * rho2 r i + 2 * rho2 r i * ∑ v ∈ N, m v := by
      intro i
      simp only [hy, hy0]
      have e1 : ∀ v ∈ N, (r - i : ℝ) * m v + ((i : ℝ) * (L.a - m v) + L.a * L.c j μ) =
          (r - 2 * i : ℝ) * m v + ((i : ℝ) * L.a + L.a * L.c j μ) := fun v _ => by ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hN, nsmul_eq_mul]
      simp only [hADef3, ProjectiveLineShells.rho2]
      push_cast
      ring
    rw [sum_add_weighted_sum_comm]
    simp only [hSumOverN, hAffineEq]
    have hδ : (δ : ℝ) * ∑ i : Fin (r + 1), 2 * rho2 r i * ((A + g * rho2 r i) * μ) =
        (2 * δ * μ) * ∑ i : Fin (r + 1), rho2 r i * (A + g * rho2 r i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hδ]
    have hρ : ∑ i : Fin (r + 1), rho2 r i = 0 := sum_rho_eq_zero r
    have hsq : ∀ i : Fin (r + 1), (A + g * rho2 r i) * (A - 3 * L.a * rho2 r i + 2 * rho2 r i * ∑ v ∈ N, m v) =
        (A + g * rho2 r i) * (A - 3 * L.a * rho2 r i + 2 * rho2 r i * ∑ v ∈ N, m v) := fun i => rfl
    refine ResonanceEnergy.sum_sq_le_of_sum_eq_zero_and_slope_le Finset.univ (rho2 r) hρ hg0 ?_
    by_cases hpos : μ - 3 * |(L.a : ℝ) - e * μ| ≤ 0
    · left
      exact max_eq_left hpos
    · right
      push_neg at hpos
      have hGEq : g = μ - 3 * |(L.a : ℝ) - e * μ| := max_eq_right hpos.le
      have hM : 3 * min (L.a : ℝ) (e * μ) - μ * ∑ v ∈ N, (c v : ℝ) ≤ ∑ v ∈ N, m v := by
        have h1 : ∑ v ∈ N, (min (L.a : ℝ) (e * μ) - c v * μ) ≤ ∑ v ∈ N, m v :=
          Finset.sum_le_sum fun v _ => min_sub_le_min_natSub ha hμ0.le e (c v)
        rw [Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, ← Finset.sum_mul] at h1
        push_cast at h1
        linarith
      have hSumBound9 : 2 * ((∑ v ∈ N, (c v : ℝ)) + δ) ≤ 3 * e - 1 := by
        have h1 : 2 * (∑ v ∈ N, c v + δ) ≤ 3 * e - 1 :=
          le_trans (Nat.mul_le_mul_left 2 hSumAddDeltaLe) (Nat.mul_div_le (3 * e - 1) 2)
        have he1 : 1 ≤ 3 * e := by obtain ⟨k, hk⟩ := he; omega
        have h2 : ((2 * (∑ v ∈ N, c v + δ) : ℕ) : ℝ) ≤ ((3 * e - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast [Nat.cast_sub he1] at h2
        linarith
      have hTwoMinEq : 2 * min (L.a : ℝ) (e * μ) = L.a + e * μ - |(L.a : ℝ) - e * μ| := by
        rcases le_total (L.a : ℝ) (e * μ) with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]
          ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]
          ring
      nlinarith
  · have hz : ∀ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) = 0 := by
      intro i
      simp only [oddResonanceTable]
      by_cases h1 : μ ∈ nearMultipleSet L.a B e
      · rw [Set.indicator_of_mem h1, if_neg (fun hj => hU ⟨h1, hj⟩)]
        rfl
      · rw [Set.indicator_of_notMem h1]
        rfl
    simp [hz]

theorem integrable_bounded_product {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {fBound gBound3 : ℝ}
    (hCf : ∀ μ ∈ admissibleWindow p, (f μ : ℝ) ≤ fBound) (hCg2 : ∀ μ ∈ admissibleWindow p, (g μ : ℝ) ≤ gBound3) :
    Integrable (fun μ => (f μ : ℝ) * g μ) ((logMeasure p).restrict (admissibleWindow p)) :=
  ZeroEstimates.Cone.WindowEstimates2.integrable_on_of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real) (fBound * gBound3)
    fun μ hμ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hCf μ hμ) (hCg2 μ hμ) (NNReal.coe_nonneg _) (le_trans (NNReal.coe_nonneg _) (hCf μ hμ))

theorem tableEnergy_eq_sum_integral {r : ℕ} (a b : ProfileFamily r) (ha : ∀ i j, Measurable (a i j)) (hb : ∀ i j, Measurable (b i j))
    (hABounded2 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ admissibleWindow p, (a i j μ : ℝ) ≤ C) (hBBounded2 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ admissibleWindow p, (b i j μ : ℝ) ≤ C) :
    tableGram p n a b = ∑ j ∈ Finset.range n, ∫ μ in admissibleWindow p, ∑ i : Fin (r + 1), (a i j μ : ℝ) * b i j μ ∂logMeasure p := by
  unfold tableGram ZeroEstimates.Cone.blockMinGram
  simp only [logInner_cutOut_eq_integral]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun i _ => ?_]
  obtain ⟨coeffA, hCoeffASpec⟩ := hABounded2 i j
  obtain ⟨Cb, hCoeffBSpec⟩ := hBBounded2 i j
  exact integrable_bounded_product (ha i j) (hb i j) hCoeffASpec hCoeffBSpec

theorem measurableSet_resonanceBand {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) : MeasurableSet (nearMultipleSet a B e) := by
  unfold nearMultipleSet highRange
  refine (hB.diff (measurableSet_le measurable_const measurable_id)).inter ?_
  exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem measurable_oddResonanceTable (L : LayerData p n) {B : Set ℝ} (hB : MeasurableSet B) (r e : ℕ) (i : Fin (r + 1)) (j : ℕ) :
    Measurable (oddResonanceTable r L.a L.c L.weightDepth B e i j) := by
  have hc := L.cBounded.1 j
  unfold oddResonanceTable
  refine Measurable.indicator ?_ (measurableSet_resonanceBand hB e)
  by_cases hj : j < L.weightDepth
  · simp only [if_pos hj]
    unfold multipleTentWeight
    fun_prop
  · simp only [if_neg hj]
    exact measurable_const

theorem oddResonanceTable_bounded2 (L : LayerData p n) {B : Set ℝ} (r e : ℕ) (i : Fin (r + 1)) (j : ℕ) :
    ∃ C : ℝ, ∀ μ ∈ admissibleWindow p, (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ≤ C := by
  obtain ⟨-, ⟨hBa, hBc⟩, -, -⟩ := L.cBounded
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  refine ⟨3 * L.a * (hBa + r / 2) + p * (r / 2), fun μ hμ => ?_⟩
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hr : (0 : ℝ) ≤ r / 2 := by positivity
  have hB0 : (0 : ℝ) ≤ hBa := NNReal.coe_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hWeightedSumNonneg : 0 ≤ 3 * (L.a : ℝ) * (hBa + r / 2) + p * (r / 2) := by positivity
  unfold oddResonanceTable
  by_cases hU : μ ∈ nearMultipleSet L.a B e
  · rw [Set.indicator_of_mem hU]
    by_cases hj : j < L.weightDepth
    · rw [if_pos hj, Real.coe_toNNReal']
      refine max_le ?_ hWeightedSumNonneg
      have hc : (L.c j μ : ℝ) ≤ hBa := by exact_mod_cast hBc j μ
      have hg0 : 0 ≤ multipleTentWeight L.a e μ := le_max_left _ _
      have hMuBound4 : multipleTentWeight L.a e μ ≤ p := by
        refine max_le hp0 ?_
        have := abs_nonneg ((L.a : ℝ) - e * μ)
        linarith [hμ'.2]
      have hρ := (abs_le.1 (abs_rho_le_half3 (r := r) i)).2
      have h1 : multipleTentWeight L.a e μ * rho2 r i ≤ p * (r / 2) := by
        calc multipleTentWeight L.a e μ * rho2 r i ≤ multipleTentWeight L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
          _ ≤ p * (r / 2) := mul_le_mul_of_nonneg_right hMuBound4 hr
      have h2 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (hBa + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · rw [if_neg hj]
      exact hWeightedSumNonneg
  · rw [Set.indicator_of_notMem hU]
    exact hWeightedSumNonneg

end ResonanceEnergy

end ZetaTheory.LayerDecomposition
