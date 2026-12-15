/- Reading edition
Constructs a chain reducing two Galois-indexed rectangle contributions to zero in three
stages and bounds the grid locations and support of an auxiliary band profile.
-/

module
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations
public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons
public import P.AuxiliaryBounds.B.BandIndicatorProfileIdentities
public import P.AuxiliaryBounds.L.LogBandWindowLeafProfiles
public import P.AuxiliaryBounds.R.RegimeParameterConsequences

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open ZeroEstimates

variable {g : ExtendedGridPoint}

def gridValue (g : ExtendedGridPoint) (i : ℕ) : ℝ := g.β * Real.exp (i * g.η)

def IsUnitDecrementOnBand (A B : RectangleRepresentation g) (lo hi : ℝ) : Prop :=
  ∀ i, A.φ i = B.φ i ∧ B.f i ≤ A.f i ∧ A.f i ≤ B.f i + 1 ∧
    (A.f i ≠ B.f i → lo ≤ gridValue g i ∧ gridValue g (i + 1) ≤ hi)

def unitWeightRectangle (g : ExtendedGridPoint) (f : ℕ → ℕ) : RectangleRepresentation g where
  φ := fun _ => 1
  f := f
  mono_le := fun _ => le_rfl
  φ_one := fun _ _ => rfl

def lowerGridIndex (g : ExtendedGridPoint) (iA P : ℕ) : ℕ := iA - ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊

def stagedDecrementHeight (n iL : ℕ) (f : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if j ≤ n then (if i < iL then f i - j else f i) else (if i < iL then 0 else f i - (j - (n + 1)))

def identityStageRectangle (g : ExtendedGridPoint) (n iA tA j : ℕ) : RectangleRepresentation g :=
  if j ≤ n then g.intervalRect iA tA else unitWeightRectangle g fun _ => 0

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def rectangleFamily (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (n iA tA iL : ℕ) (S : RectangleRepresentation g) (j : ℕ) : (L ≃ₐ[ℚ] L) → RectangleRepresentation g :=
  twoConjugateRectangles σ (identityStageRectangle g n iA tA j) (unitWeightRectangle g (stagedDecrementHeight n iL S.f j))

namespace RectangleDecrementChain

theorem rectangle_ext {A B : RectangleRepresentation g} (hφ : A.φ = B.φ) (hf : A.f = B.f) : A = B := by
  cases A
  cases B
  simp only [RectangleRepresentation.mk.injEq]
  exact ⟨hφ, hf⟩

theorem grid_value_mono (g : ExtendedGridPoint) {i k : ℕ} (h : i ≤ k) : gridValue g i ≤ gridValue g k :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.eta_pos.le)) g.beta_pos.le

theorem beta_le_grid_value (g : ExtendedGridPoint) (i : ℕ) : g.β ≤ gridValue g i :=
  le_mul_of_one_le_right g.beta_pos.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.eta_pos.le))

theorem identity_stage_rectangle_height (g : ExtendedGridPoint) (n iA tA j i : ℕ) :
    (identityStageRectangle g n iA tA j).f i = if j ≤ n then (if iA ≤ i ∧ i < tA then 1 else 0) else 0 := by
  unfold identityStageRectangle
  by_cases hj : j ≤ n
  · rw [if_pos hj, if_pos hj]; rfl
  · rw [if_neg hj, if_neg hj]; rfl

open Classical in
theorem translated_copies_height (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (n iA tA iL : ℕ) (S : RectangleRepresentation g) (j : ℕ) (τ' : L ≃ₐ[ℚ] L)
    (i : ℕ) : (rectangleFamily g σ n iA tA iL S j τ').f i =
      (if τ' = 1 then (identityStageRectangle g n iA tA j).f i else 0) + (if τ' = σ then stagedDecrementHeight n iL S.f j i else 0) :=
  rfl

theorem translated_copies_height_at_sigma {g : ExtendedGridPoint} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA tA iL : ℕ} {S : RectangleRepresentation g} {j i : ℕ} :
    (rectangleFamily g σ n iA tA iL S j σ).f i = stagedDecrementHeight n iL S.f j i := by
  rw [translated_copies_height, if_neg hσ, if_pos (rfl : σ = σ), zero_add]

theorem translated_copies_height_at_one {g : ExtendedGridPoint} {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) {n iA tA iL : ℕ} {S : RectangleRepresentation g} {j i : ℕ} :
    (rectangleFamily g σ n iA tA iL S j 1).f i = (identityStageRectangle g n iA tA j).f i := by
  rw [translated_copies_height, if_pos (rfl : (1 : L ≃ₐ[ℚ] L) = 1), if_neg (Ne.symm hσ), add_zero]

theorem translated_copies_height_elsewhere {g : ExtendedGridPoint} {σ τ' : L ≃ₐ[ℚ] L} (h1 : τ' ≠ 1) (h2 : τ' ≠ σ) {n iA tA iL : ℕ}
    {S : RectangleRepresentation g} {j i : ℕ} : (rectangleFamily g σ n iA tA iL S j τ').f i = 0 := by
  rw [translated_copies_height, if_neg h1, if_neg h2, add_zero]

end RectangleDecrementChain

theorem translated_copies_initial (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (n iA tA iL : ℕ) (S : RectangleRepresentation g) :
    rectangleFamily g σ n iA tA iL S 0 = twoConjugateRectangles σ (g.intervalRect iA tA) S := by
  funext τ'
  have h1 : identityStageRectangle g n iA tA 0 = g.intervalRect iA tA := if_pos (Nat.zero_le n)
  have hd : ∀ i, stagedDecrementHeight n iL S.f 0 i = S.f i := fun i => by
    unfold stagedDecrementHeight
    rw [if_pos (Nat.zero_le n)]
    split_ifs <;> rfl
  refine RectangleDecrementChain.rectangle_ext rfl (funext fun i => ?_)
  rw [RectangleDecrementChain.translated_copies_height, h1, hd]
  rfl

theorem translated_copies_final_height_zero (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (n iA tA iL : ℕ) (S : RectangleRepresentation g) (hS : ∀ i, S.f i ≤ n)
    (τ' : L ≃ₐ[ℚ] L) (i : ℕ) : (rectangleFamily g σ n iA tA iL S (2 * n + 1) τ').f i = 0 := by
  have hn : ¬ 2 * n + 1 ≤ n := by omega
  have hd : stagedDecrementHeight n iL S.f (2 * n + 1) i = 0 := by
    have := hS i
    unfold stagedDecrementHeight
    rw [if_neg hn]
    split_ifs <;> omega
  rw [RectangleDecrementChain.translated_copies_height, RectangleDecrementChain.identity_stage_rectangle_height, if_neg hn, hd]
  simp

theorem translated_copies_lower_band_step (g : ExtendedGridPoint) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tA iL : ℕ) (S : RectangleRepresentation g) {j : ℕ} (hj : j < n) :
    (∀ τ', τ' ≠ σ → rectangleFamily g σ n iA tA iL S (j + 1) τ' = rectangleFamily g σ n iA tA iL S j τ') ∧
      IsUnitDecrementOnBand (rectangleFamily g σ n iA tA iL S j σ) (rectangleFamily g σ n iA tA iL S (j + 1) σ) g.β (gridValue g iL) := by
  have hj1 : j ≤ n := hj.le
  have hj2 : j + 1 ≤ n := hj
  refine ⟨fun τ' hτ' => RectangleDecrementChain.rectangle_ext rfl (funext fun i => ?_), ?_⟩
  · rw [RectangleDecrementChain.translated_copies_height, RectangleDecrementChain.translated_copies_height, if_neg hτ', if_neg hτ', RectangleDecrementChain.identity_stage_rectangle_height,
      RectangleDecrementChain.identity_stage_rectangle_height, if_pos hj1, if_pos hj2]
  · intro i
    rw [RectangleDecrementChain.translated_copies_height_at_sigma hσ, RectangleDecrementChain.translated_copies_height_at_sigma hσ]
    unfold stagedDecrementHeight
    rw [if_pos hj1, if_pos hj2]
    refine ⟨rfl, ?_, ?_, fun hNonzero => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · exact ⟨RectangleDecrementChain.beta_le_grid_value g i, RectangleDecrementChain.grid_value_mono g hi⟩
      · rw [if_neg hi, if_neg hi] at hNonzero
        exact absurd rfl hNonzero

theorem translated_copies_identity_step (g : ExtendedGridPoint) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tA iL : ℕ) (S : RectangleRepresentation g)
    (hS : ∀ i, S.f i ≤ n) :
    (∀ τ', τ' ≠ 1 → rectangleFamily g σ n iA tA iL S (n + 1) τ' = rectangleFamily g σ n iA tA iL S n τ') ∧
      IsUnitDecrementOnBand (rectangleFamily g σ n iA tA iL S n 1) (rectangleFamily g σ n iA tA iL S (n + 1) 1) (gridValue g iA) (gridValue g tA) := by
  have hn1 : ¬ n + 1 ≤ n := by omega
  refine ⟨fun τ' hτ' => RectangleDecrementChain.rectangle_ext rfl (funext fun i => ?_), ?_⟩
  · by_cases h2 : τ' = σ
    · rw [h2, RectangleDecrementChain.translated_copies_height_at_sigma hσ, RectangleDecrementChain.translated_copies_height_at_sigma hσ]
      have := hS i
      unfold stagedDecrementHeight
      rw [if_pos (le_refl n), if_neg hn1]
      split_ifs <;> omega
    · rw [RectangleDecrementChain.translated_copies_height_elsewhere hτ' h2, RectangleDecrementChain.translated_copies_height_elsewhere hτ' h2]
  · intro i
    rw [RectangleDecrementChain.translated_copies_height_at_one hσ, RectangleDecrementChain.translated_copies_height_at_one hσ, RectangleDecrementChain.identity_stage_rectangle_height,
      RectangleDecrementChain.identity_stage_rectangle_height, if_pos (le_refl n), if_neg hn1]
    refine ⟨rfl, Nat.zero_le _, ?_, fun hNonzero => ?_⟩
    · split_ifs <;> omega
    · by_cases hi : iA ≤ i ∧ i < tA
      · exact ⟨RectangleDecrementChain.grid_value_mono g hi.1, RectangleDecrementChain.grid_value_mono g hi.2⟩
      · rw [if_neg hi] at hNonzero
        exact absurd rfl hNonzero

theorem translated_copies_upper_band_step (g : ExtendedGridPoint) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tA iL : ℕ) (S : RectangleRepresentation g)
    (hS0 : ∀ i, iA ≤ i → S.f i = 0) {r : ℕ} (hr : r < n) :
    (∀ τ', τ' ≠ σ → rectangleFamily g σ n iA tA iL S (n + 2 + r) τ' = rectangleFamily g σ n iA tA iL S (n + 1 + r) τ') ∧
      IsUnitDecrementOnBand (rectangleFamily g σ n iA tA iL S (n + 1 + r) σ) (rectangleFamily g σ n iA tA iL S (n + 2 + r) σ)
        (gridValue g iL) (gridValue g iA) := by
  have h1 : ¬ n + 1 + r ≤ n := by omega
  have h2 : ¬ n + 2 + r ≤ n := by omega
  refine ⟨fun τ' hτ' => RectangleDecrementChain.rectangle_ext rfl (funext fun i => ?_), ?_⟩
  · by_cases h3 : τ' = 1
    · rw [h3, RectangleDecrementChain.translated_copies_height_at_one hσ, RectangleDecrementChain.translated_copies_height_at_one hσ, RectangleDecrementChain.identity_stage_rectangle_height,
        RectangleDecrementChain.identity_stage_rectangle_height, if_neg h1, if_neg h2]
    · rw [RectangleDecrementChain.translated_copies_height_elsewhere h3 hτ', RectangleDecrementChain.translated_copies_height_elsewhere h3 hτ']
  · intro i
    rw [RectangleDecrementChain.translated_copies_height_at_sigma hσ, RectangleDecrementChain.translated_copies_height_at_sigma hσ]
    unfold stagedDecrementHeight
    rw [if_neg h1, if_neg h2]
    refine ⟨rfl, ?_, ?_, fun hNonzero => ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · by_cases hi : i < iL
      · rw [if_pos hi, if_pos hi] at hNonzero
        exact absurd rfl hNonzero
      · rw [if_neg hi, if_neg hi] at hNonzero
        have hiLtIA : i < iA := by
          by_contra hc
          have := hS0 i (by omega)
          omega
        exact ⟨RectangleDecrementChain.grid_value_mono g (by omega), RectangleDecrementChain.grid_value_mono g hiLtIA⟩

theorem translated_copies_height_bounds (g : ExtendedGridPoint) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n iA tA iL : ℕ) (S : RectangleRepresentation g)
    (hS : ∀ i, S.f i ≤ n) (j i : ℕ) :
    (rectangleFamily g σ n iA tA iL S j σ).f i ≤ n ∧ (rectangleFamily g σ n iA tA iL S j 1).f i ≤ 1 ∧
      ∀ τ', τ' ≠ 1 → τ' ≠ σ → (rectangleFamily g σ n iA tA iL S j τ').f i = 0 := by
  rw [RectangleDecrementChain.translated_copies_height_at_sigma hσ, RectangleDecrementChain.translated_copies_height_at_one hσ, RectangleDecrementChain.identity_stage_rectangle_height]
  refine ⟨?_, ?_, fun τ' h1 h2 => RectangleDecrementChain.translated_copies_height_elsewhere h1 h2⟩
  · have := hS i
    unfold stagedDecrementHeight
    split_ifs <;> omega
  · split_ifs <;> omega

theorem lower_grid_value_bounds (g : ExtendedGridPoint) (iA P : ℕ) (hP : 4 ≤ P) :
    4 * gridValue g iA / P ≤ gridValue g (lowerGridIndex g iA P) ∧
      (0 < lowerGridIndex g iA P → gridValue g (lowerGridIndex g iA P) ≤ 5 * gridValue g iA / P) := by
  have hβ := g.beta_pos
  have hη := g.eta_pos
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hFourLeP : (4 : ℝ) ≤ P := by exact_mod_cast hP
  have hQPos9 : (0 : ℝ) < (P : ℝ) / 4 := by positivity
  have hLogPDivFourNonneg : 0 ≤ Real.log ((P : ℝ) / 4) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hy0 : 0 ≤ Real.log ((P : ℝ) / 4) / g.η := div_nonneg hLogPDivFourNonneg hη.le
  unfold lowerGridIndex gridValue
  set k := ⌊Real.log ((P : ℝ) / 4) / g.η⌋₊ with hk
  have hkEtaLeLog : (k : ℝ) * g.η ≤ Real.log ((P : ℝ) / 4) := (le_div_iff₀ hη).mp (Nat.floor_le hy0)
  have hLogLtKSuccEta : Real.log ((P : ℝ) / 4) < ((k : ℝ) + 1) * g.η :=
    (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have hX1 : Real.exp ((k : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
    (Real.exp_le_exp.mpr hkEtaLeLog).trans (Real.exp_log hQPos9).le
  have hX2 : (P : ℝ) / 4 < Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by
    calc (P : ℝ) / 4 = Real.exp (Real.log ((P : ℝ) / 4)) := (Real.exp_log hQPos9).symm
      _ < Real.exp (((k : ℝ) + 1) * g.η) := Real.exp_lt_exp.mpr hLogLtKSuccEta
      _ = Real.exp ((k : ℝ) * g.η) * Real.exp g.η := by rw [← Real.exp_add]; congr 1; ring
  have he : Real.exp g.η ≤ 5 / 4 := (exp_eta_le g).trans (by norm_num)
  have hExpKEtaPos := Real.exp_pos ((k : ℝ) * g.η)
  have hE := Real.exp_pos ((iA : ℝ) * g.η)
  have hBetaExpNonneg : 0 ≤ g.β * Real.exp ((iA : ℝ) * g.η) := (mul_pos hβ hE).le
  by_cases hki : k ≤ iA
  · have hc : ((iA - k : ℕ) : ℝ) = (iA : ℝ) - k := Nat.cast_sub hki
    have hsplit : Real.exp (((iA - k : ℕ) : ℝ) * g.η) =
        Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)) := by
      rw [hc, ← Real.exp_add]; congr 1; ring
    have hFourDivPLeExpNeg : 4 / (P : ℝ) ≤ Real.exp (-((k : ℝ) * g.η)) := by
      rw [Real.exp_neg, div_le_iff₀ hP0, inv_mul_eq_div, le_div_iff₀ hExpKEtaPos]
      linarith
    have hZ2 : Real.exp (-((k : ℝ) * g.η)) ≤ 5 / (P : ℝ) := by
      rw [Real.exp_neg, le_div_iff₀ hP0, inv_mul_eq_div, div_le_iff₀ hExpKEtaPos]
      linarith [mul_le_mul_of_nonneg_left he hExpKEtaPos.le]
    rw [hsplit]
    refine ⟨?_, fun _ => ?_⟩
    · calc 4 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P = (g.β * Real.exp ((iA : ℝ) * g.η)) * (4 / P) := by
            ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) :=
            mul_le_mul_of_nonneg_left hFourDivPLeExpNeg hBetaExpNonneg
        _ = g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η))) := by ring
    · calc g.β * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-((k : ℝ) * g.η)))
            = (g.β * Real.exp ((iA : ℝ) * g.η)) * Real.exp (-((k : ℝ) * g.η)) := by ring
        _ ≤ (g.β * Real.exp ((iA : ℝ) * g.η)) * (5 / P) := mul_le_mul_of_nonneg_left hZ2 hBetaExpNonneg
        _ = 5 * (g.β * Real.exp ((iA : ℝ) * g.η)) / P := by ring
  · have h0 : iA - k = 0 := by omega
    rw [h0]
    refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
    have hExpIALePDivFour : Real.exp ((iA : ℝ) * g.η) ≤ (P : ℝ) / 4 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : iA ≤ k)) hη.le)).trans hX1
    rw [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one, div_le_iff₀ hP0]
    linarith [mul_le_mul_of_nonneg_left hExpIALePDivFour hβ.le]

def upperBandIndex (g : ExtendedGridPoint) (iA : ℕ) (Q : ℝ) : ℕ := iA + ⌊Real.log Q / g.η⌋₊ - 1

def interiorBandProfile (g : ExtendedGridPoint) (iA : ℕ) (Q : ℝ) : ℕ → ℝ → ℝ≥0 := g.bandIndicatorProfile (iA + 1) (upperBandIndex g iA Q)

theorem interior_band_profile_bounds (g : ExtendedGridPoint) (iA : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    Real.log Q - 3 * g.η ≤ totalWeight5 1 (interiorBandProfile g iA Q) ∧ IsDecreasingProfile 1 (interiorBandProfile g iA Q) ∧
      (∀ m μ, interiorBandProfile g iA Q m μ ≤ 1) ∧
      (∀ m μ, interiorBandProfile g iA Q m μ ≠ 0 → gridValue g (iA + 1) < μ ∧ μ ≤ gridValue g iA * Q * Real.exp (-g.η)) := by
  have hβ := g.beta_pos
  have hη := g.eta_pos
  have hQPos9 : 0 < Q := lt_of_lt_of_le one_pos hQ
  have hx0 : 0 ≤ Real.log Q / g.η := div_nonneg (Real.log_nonneg hQ) hη.le
  set m := ⌊Real.log Q / g.η⌋₊ with hm
  have hm1 : (m : ℝ) * g.η ≤ Real.log Q := (le_div_iff₀ hη).mp (Nat.floor_le hx0)
  have hLogQLtMSuccEta : Real.log Q < ((m : ℝ) + 1) * g.η := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
  have htop : upperBandIndex g iA Q = iA + m - 1 := rfl
  have hoff : ∀ j μ, j ≠ 0 → interiorBandProfile g iA Q j μ = 0 := fun j μ hj => by
    simp [interiorBandProfile, ExtendedGridPoint.bandIndicatorProfile, hj]
  have hemp : ¬ iA + 1 ≤ upperBandIndex g iA Q → ∀ μ, interiorBandProfile g iA Q 0 μ = 0 := fun hI μ => by
    have : Finset.Ico (iA + 1) (upperBandIndex g iA Q) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [interiorBandProfile, ExtendedGridPoint.bandIndicatorProfile, this]
  have hcast : iA + 1 ≤ upperBandIndex g iA Q → ((upperBandIndex g iA Q : ℕ) : ℝ) + 1 = iA + m := fun hI => by
    have : upperBandIndex g iA Q + 1 = iA + m := by rw [htop] at hI ⊢; omega
    exact_mod_cast this
  have hValLeOne : ∀ j μ, interiorBandProfile g iA Q j μ ≤ 1 := by
    intro j μ
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ upperBandIndex g iA Q
      · rw [← NNReal.coe_le_coe, NNReal.coe_one, interiorBandProfile, BandIndicatorLemmas.le_floor_log_iff g hI]
        unfold Set.indicator
        split_ifs <;> norm_num
      · rw [hemp hI μ]; exact zero_le_one
    · rw [hoff j μ hj]; exact zero_le_one
  have hsupp : ∀ j μ, interiorBandProfile g iA Q j μ ≠ 0 → iA + 1 ≤ upperBandIndex g iA Q ∧
      μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
        (g.β * Real.exp ((upperBandIndex g iA Q : ℝ) * g.η)) := by
    intro j μ h
    by_cases hj : j = 0
    · subst hj
      by_cases hI : iA + 1 ≤ upperBandIndex g iA Q
      · refine ⟨hI, ?_⟩
        have h' : ((interiorBandProfile g iA Q 0 μ : ℝ≥0) : ℝ) ≠ 0 := by exact_mod_cast h
        rw [interiorBandProfile, BandIndicatorLemmas.le_floor_log_iff g hI] at h'
        by_contra hc
        exact h' (by rw [Set.indicator_apply, if_neg hc])
      · exact absurd (hemp hI μ) h
    · exact absurd (hoff j μ hj) h
  have hst : IsDecreasingProfile 1 (interiorBandProfile g iA Q) := by
    unfold IsDecreasingProfile
    refine ⟨fun j => LogBandWindow.measurable_bandIndicatorProfile g _ _ j, ⟨1, hValLeOne⟩, fun j μ => ?_,
      fun j hj => funext fun μ => hoff j μ (by omega)⟩
    rw [hoff (j + 1) μ (Nat.succ_ne_zero j)]
    positivity
  refine ⟨?_, hst, hValLeOne, fun j μ h => ?_⟩
  · simp only [totalWeight5, Finset.sum_range_one]
    by_cases hI : iA + 1 ≤ upperBandIndex g iA Q
    · have hc := hcast hI
      have hBetaExpSuccPos : 0 < g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_pos hβ (Real.exp_pos _)
      have hBetaExpSuccLe : g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) ≤
          g.β * Real.exp ((upperBandIndex g iA Q : ℝ) * g.η) := RectangleDecrementChain.grid_value_mono g hI
      have hsub : Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((upperBandIndex g iA Q : ℝ) * g.η)) ⊆ Set.Ioi 0 := fun μ hμ => lt_trans hBetaExpSuccPos hμ.1
      have hDivMuEq : ∀ μ : ℝ, ((interiorBandProfile g iA Q 0 μ : ℝ≥0) : ℝ) / μ =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((upperBandIndex g iA Q : ℝ) * g.η))).indicator (fun μ => μ⁻¹) μ := fun μ => by
        rw [interiorBandProfile, BandIndicatorLemmas.le_floor_log_iff g hI]
        by_cases hμ : μ ∈ Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((upperBandIndex g iA Q : ℝ) * g.η))
        · simp only [Set.indicator_apply, if_pos hμ, one_div]
        · simp only [Set.indicator_apply, if_neg hμ, zero_div]
      simp_rw [hDivMuEq]
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
        ← intervalIntegral.integral_of_le hBetaExpSuccLe, integral_inv_of_pos hBetaExpSuccPos (hBetaExpSuccPos.trans_le hBetaExpSuccLe),
        mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, Real.log_exp]
      have e1 : (upperBandIndex g iA Q : ℝ) * g.η - ((iA + 1 : ℕ) : ℝ) * g.η = (m : ℝ) * g.η - 2 * g.η := by
        push_cast
        rw [show (upperBandIndex g iA Q : ℝ) = iA + m - 1 by linarith]
        ring
      have e2 : ((m : ℝ) + 1) * g.η = (m : ℝ) * g.η + g.η := by ring
      linarith
    · simp only [hemp hI, NNReal.coe_zero, zero_div, MeasureTheory.integral_zero]
      have hmLeOne : m ≤ 1 := by rw [htop] at hI; omega
      have hmAddOneLeTwo : (m : ℝ) + 1 ≤ 2 := by
        have : (m : ℝ) ≤ 1 := by exact_mod_cast hmLeOne
        linarith
      have := mul_le_mul_of_nonneg_right hmAddOneLeTwo hη.le
      linarith
  · obtain ⟨hI, h1, h2⟩ := hsupp j μ h
    have hc := hcast hI
    refine ⟨h1, h2.trans ?_⟩
    have hR : gridValue g iA * Q * Real.exp (-g.η) = g.β * Real.exp ((iA : ℝ) * g.η + Real.log Q - g.η) := by
      unfold gridValue
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hQPos9]
      ring
    rw [hR]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hβ.le
    have e1 : (upperBandIndex g iA Q : ℝ) * g.η = ((iA : ℝ) + m) * g.η - g.η := by rw [← hc]; ring
    have e2 : ((iA : ℝ) + m) * g.η = (iA : ℝ) * g.η + (m : ℝ) * g.η := by ring
    linarith

end ZeroEstimates.Field.Quantitative2.LowerBound
