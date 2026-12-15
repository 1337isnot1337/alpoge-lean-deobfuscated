/- Reading edition
Verifies each of the high, resonance and remainder tables is dominated by the matching
restriction of a larger table, then absorbs a shift into the three-part layer with fibre
term.
-/

module
public import P.Zeta.T.ThreePartDecompositionBounds
public import P.Zeta.B.BandTableMeasurability
public import P.Zeta.B.BandRestrictedTables
public import P.Zeta.S.ShearShiftAbsorption
public import P.Zeta.T.ThreePartBoxRegrouping
public import P.PrimeCoordinates.P.PairShearRenamingAndReflection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.MonomialConstruction2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem high_le_restrict_high (L : LayerData p n) {SquareMatrix : ProfileFamily r}
    (hMUpper2 : ∀ i j μ, μ ∈ highRange L.a → highWeightTable r L.a L.b L.c i j μ ≤ SquareMatrix i j μ) :
    ∀ i j, ∀ μ ∈ admissibleWindow p, highWeightTable r L.a L.b L.c i j μ ≤ restrictTable (highRange L.a) SquareMatrix i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ highRange (L.a : ℝ)
  · simpa [restrictTable, Set.indicator_of_mem hμ] using hMUpper2 i j μ hμ
  · simp [highWeightTable, Set.indicator_apply, hμ]

theorem c_zero_ne_zero_of_band (L : LayerData p n) {B : Set ℝ} (hB : isIndicatorOn L B) {j : ℕ} {μ : ℝ} (hMuExcl : μ ∉ highRange L.a)
    (hμB : μ ∈ B) (hj : j < L.weightDepth) : L.c 0 μ ≠ 0 := by
  intro h0
  have hb : L.b 0 μ = 1 := by rw [hB.2 0 μ hMuExcl, if_pos ⟨by omega, hμB⟩]
  have h := L.bAddNextCLe 0 μ
  rw [hb, h0] at h
  exact absurd h (not_le.2 (zero_lt_one.trans_le le_self_add))

theorem oddResonance_le_restrict (L : LayerData p n) {B : Set ℝ} (hB : isIndicatorOn L B) {SquareMatrix : ProfileFamily r}
    (hEqFirstOutsideSupport : ∀ i j μ, μ ∉ highRange L.a → SquareMatrix i j μ = SquareMatrix 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (hMLower2 : ∀ j μ, μ ∉ highRange L.a → j < L.weightDepth → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ SquareMatrix 0 j μ)
    (e : ℕ) : ∀ i j, ∀ μ ∈ admissibleWindow p, oddResonanceTable r L.a L.c L.weightDepth B e i j μ ≤ restrictTable (nearMultipleSet L.a B e) SquareMatrix i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ nearMultipleSet (L.a : ℝ) B e
  · have hμB : μ ∈ B := hμ.1.1
    have hMuExcl : μ ∉ highRange (L.a : ℝ) := hμ.1.2
    have hlt : |(L.a : ℝ) - e * μ| < μ / 3 := hμ.2
    have hpos : 0 < μ := by linarith [abs_nonneg ((L.a : ℝ) - e * μ)]
    simp only [oddResonanceTable, restrictTable, Set.indicator_of_mem hμ]
    split_ifs with hj
    · rw [Real.toNNReal_le_iff_le_coe, hEqFirstOutsideSupport i j μ hMuExcl]
      have hM := hMLower2 j μ hMuExcl hj (c_zero_ne_zero_of_band L hB hMuExcl hμB hj)
      have hg0 : 0 ≤ multipleTentWeight L.a e μ := le_max_left _ _
      have hTermLeMu : multipleTentWeight L.a e μ ≤ μ :=
        max_le hpos.le (by linarith [abs_nonneg ((L.a : ℝ) - e * μ)])
      have hRhoLeHalf : ProjectiveLineShells.rho2 r i ≤ r / 2 := by
        simp only [ProjectiveLineShells.rho2]
        have : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hgr : multipleTentWeight L.a e μ * ProjectiveLineShells.rho2 r i ≤ μ * r / 2 := by
        calc multipleTentWeight L.a e μ * ProjectiveLineShells.rho2 r i ≤ multipleTentWeight L.a e μ * (r / 2) := mul_le_mul_of_nonneg_left hRhoLeHalf hg0
          _ ≤ μ * (r / 2) := mul_le_mul_of_nonneg_right hTermLeMu (by positivity)
          _ = μ * r / 2 := by ring
      have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
      linarith
    · exact zero_le
  · simp [oddResonanceTable, Set.indicator_apply, hμ]

theorem remainder_le_restrict (L : LayerData p n) {B : Set ℝ} {SquareMatrix : ProfileFamily r}
    (hEqFirstOutsideSupport : ∀ i j μ, μ ∉ highRange L.a → SquareMatrix i j μ = SquareMatrix 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (hMLower2 : ∀ j μ, μ ∉ highRange L.a → j < L.weightDepth → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ SquareMatrix 0 j μ) :
    ∀ i j, ∀ μ ∈ admissibleWindow p, remainderTable r L.a L.lo L.b L.c B i j μ ≤ restrictTable (remainderRange L.a L.lo B) SquareMatrix i j μ := by
  intro i j μ _
  by_cases hμ : μ ∈ remainderRange (L.a : ℝ) L.lo B
  · have hMuExcl : μ ∉ highRange (L.a : ℝ) := fun h => hμ (Set.mem_union_left _ h)
    simp only [remainderTable, restrictTable, Set.indicator_of_mem hμ]
    have hBZeroOfCZero : ∀ {m}, L.c m μ = 0 → L.b m μ = 0 := fun {m} h =>
      le_antisymm ((le_self_add.trans (L.bAddNextCLe m μ)).trans_eq h) zero_le
    by_cases hc : L.c 0 μ = 0
    · have hanti : L.c j μ ≤ L.c 0 μ :=
        antitone_nat_of_succ_le (f := fun m => L.c m μ) (fun m => L.cBounded.2.2.1 m μ) (Nat.zero_le j)
      have hcj : L.c j μ = 0 := le_antisymm (hanti.trans_eq hc) zero_le
      simp [hcj, hBZeroOfCZero hcj]
    · by_cases hj : j < L.weightDepth
      · rw [Real.toNNReal_le_iff_le_coe, hEqFirstOutsideSupport i j μ hMuExcl]
        have hM := hMLower2 j μ hMuExcl hj hc
        have hpos : 0 < μ := by linarith [L.twoLeLo, (L.cSupport 0 μ hc).1]
        have hb1 : (L.b j μ : ℝ) ≤ 1 := by exact_mod_cast L.bLeOne j μ
        have hRMulBLeR : (r : ℝ) * L.b j μ ≤ r := mul_le_of_le_one_right (Nat.cast_nonneg r) hb1
        have h1 : 3 * (L.a : ℝ) * ((L.c j μ : ℝ) + r * L.b j μ / 2) ≤ 3 * L.a * (c₀ + r / 2) :=
          mul_le_mul_of_nonneg_left (by linarith [hc₀ j μ]) (by positivity)
        have h2 : 0 ≤ μ * r / 2 := by positivity
        linarith
      · have hcj : L.c j μ = 0 := by rw [L.cBounded.2.2.2 j (by omega)]; rfl
        simp [hcj, hBZeroOfCZero hcj]
  · simp [remainderTable, Set.indicator_apply, hμ]

end ZetaTheory.LayerDecomposition.MonomialConstruction2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem threePart_shift_absorb (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : LayerData p n)
    {N : Finset (OnePoint (ZMod p))} {Z₁ : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hZAux5 : Uniform2 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : isIndicatorOn L B) {SquareMatrix : ProfileFamily r}
    (hTableValid : IsDecreasingTable n SquareMatrix) (hMUpper2 : ∀ i j μ, μ ∈ highRange L.a → highWeightTable r L.a L.b L.c i j μ ≤ SquareMatrix i j μ)
    (hEqFirstOutsideSupport : ∀ i j μ, μ ∉ highRange L.a → SquareMatrix i j μ = SquareMatrix 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (hMLower2 : ∀ j μ, μ ∉ highRange L.a → j < L.weightDepth → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ SquareMatrix 0 j μ)
    (s : IntegralProjectivePoint) (u : ℕ → IntegralProjectivePoint) :
    (threePartDecomposition S L B Z s u ⊞₂ fibreInterp p N (fun _ => (0 : W.M.F)) (s.weightLevelSet p)) ⊞₂ nodeShellPoint S n SquareMatrix Z₁ s =
      (threePartDecomposition S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ fibreInterp p N (fun _ => (0 : W.M.F)) (s.weightLevelSet p)) ⊞₂ nodeShellPoint S n SquareMatrix Z₁ s := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hBMeasurable : MeasurableSet B := hB.1
  have hZ' : Uniform2 fun ω => (Z ω + Z₁ ω, Z₁ ω) := ShearSymmetry.nondegenerate_update_unimodular (A := Z) (B := Z₁) hZAux5
  have hSumOnIndices : ∀ e ∈ oddMultiples L.a L.lo,
      nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) Z (u e) ⊞₂ nodeShellPoint S n (MonomialConstruction2.restrictTable (nearMultipleSet L.a B e) SquareMatrix) Z₁ (u e) =
        nodeShellPoint S n (oddResonanceTable r L.a L.c L.weightDepth B e) (fun ω => Z ω + Z₁ ω) (u e) ⊞₂
          nodeShellPoint S n (MonomialConstruction2.restrictTable (nearMultipleSet L.a B e) SquareMatrix) Z₁ (u e) := fun e _ =>
    MonomialConstruction2.layer_box_shift_absorb S (HighLayerGram.oddResonanceTable_bounded L hBMeasurable e)
      (MonomialConstruction2.restrictTable_bounded (MonomialConstruction2.measurableSet_resonanceBand hBMeasurable e) hTableValid)
      (MonomialConstruction2.oddResonance_le_restrict L hB hEqFirstOutsideSupport hc₀ hMLower2 e) hZAux5 (u e)
  rw [ImportedGap.forty_sigma_le_two_hundred_sq, MetricCone.box_zero, MetricCone.box_zero,
    MonomialConstruction2.threePart_box_regroup S hW hn L hB hTableValid hEqFirstOutsideSupport hZAux5 s u,
    MonomialConstruction2.threePart_box_regroup S hW hn L hB hTableValid hEqFirstOutsideSupport hZ' s u,
    MonomialConstruction2.layer_box_shift_absorb S (HighLayerGram.highTable_bounded_reexport L)
      (MonomialConstruction2.restrictTable_bounded (MonomialConstruction2.measurableSet_highRange _) hTableValid) (MonomialConstruction2.high_le_restrict_high L hMUpper2) hZAux5 s,
    MonomialConstruction2.layer_box_shift_absorb S (HighLayerGram.remainderTable_bounded L hBMeasurable)
      (MonomialConstruction2.restrictTable_bounded (MonomialConstruction2.measurableSet_remainderRange hBMeasurable) hTableValid)
      (MonomialConstruction2.remainder_le_restrict L hEqFirstOutsideSupport hc₀ hMLower2) hZAux5 s,
    finsetBoxSum_congr hSumOnIndices]

end ZetaTheory.LayerDecomposition
