/- Reading edition
Derives, from adapted section finiteness, that frame value height bounds and tower span
bounds hold for all sufficiently large thresholds of the relevant canonical class.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.G.GenericFiberHeightBound
public import P.AuxiliaryBounds.A.AdaptedSectionFiniteness
public import P.AuxiliaryBounds.E.ExpansionMatrixEventualBound
public import P.AuxiliaryBounds.E.ExpansionDataRightTranslation
public import P.AuxiliaryBounds.H.HeightLogAndSL2Bounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem exists_frameValueHeightBound : ∃ c : ℝ, ∀ supportedSet ≥ c, h.frameValueHeightBound supportedSet := by
  obtain ⟨c₀, hc₀⟩ := AdaptedSectionFiniteness.height_generic_fiber_le_sum2 h
  have hc0 : 0 ≤ max c₀ 0 := le_max_right _ _
  refine ⟨3 * max c₀ 0, fun supportedSet hCond => ?_⟩
  have base : ∀ {k : ℕ} (E : h.ExpansionData k), E.IsAdapted (0, 1) → h.negativeDegreeIntegral (E.eval2 (0, 1)) ≤
      ∑ v, h.negativeDegreeIntegral (E.z v) + max c₀ 0 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * (E.degree2 + 1)) := by
    intro k E hE
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    have hl : 0 ≤ Real.log (2 * E.H * (E.degree2 + 1)) := Real.log_nonneg (by nlinarith [E.degree2.cast_nonneg (α := ℝ)])
    have := hc₀ E hE
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c₀ 0) (sq_nonneg (E.degree2 : ℝ))) hl
    linarith
  intro k E
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hRadiusNonneg : (0 : ℝ) ≤ E.degree2 := E.degree2.cast_nonneg
  have hsq : (0 : ℝ) ≤ (E.degree2 : ℝ) ^ 2 := sq_nonneg _
  refine ⟨fun s hs => ⟨AdaptedSectionFiniteness.finite_basic_data_fiber h E hs, ?_⟩, fun p hp hoff => ⟨AdaptedSectionFiniteness.finite_basic_data_fiber h E hoff, ?_⟩⟩
  ·
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with hGammaDef2
    have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
    set hs' := NumberField.house (s : L)
    have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
    have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
    have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
    have hHouseLe6 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
    have hProdHouseLe2 : ∀ v i j, NumberField.house (((E.mappedLift v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (1 + hs') := by
      intro v i j
      have e : (((E.mappedLift v * γ) i j : 𝓞 L) : L) = ((E.mappedLift v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.mappedLift v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := hHouseLe6 0 j
      have g2 := hHouseLe6 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have hHouseNonneg3 := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.mappedLift v i 0 : 𝓞 L) : L)
      have hLiftHouseNonneg := NumberField.house_nonneg ((E.mappedLift v i 1 : 𝓞 L) : L)
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 hHouseNonneg3 (by linarith)]
    set H' := ⌈2 * (E.H : ℝ) * (1 + hs')⌉₊
    have hHPos5 : 0 < H' := Nat.lt_ceil.mpr (by push_cast; positivity)
    have hb : ∀ v i j, NumberField.house (((E.mappedLift v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (hProdHouseLe2 v i j).trans (Nat.le_ceil _)
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
    have hAdaptedCol : E.IsAdapted (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hs
    have key := base (AdaptedSectionFiniteness.move h E γ hγ H' hHPos5 hb) (AdaptedSectionFiniteness.isAdapted_move_zero_one2 E γ hγ H' hHPos5 hb hAdaptedCol)
    rw [AdaptedSectionFiniteness.move_genericFiber_eq E γ hγ H' hHPos5 hb hAdaptedCol, hcol, AdaptedSectionFiniteness.move_z, AdaptedSectionFiniteness.move_totalRadius,
      AdaptedSectionFiniteness.move_height_eq2] at key
    have hLogBound28 := AdaptedSectionFiniteness.log_bound_of_height (H' := (H' : ℝ)) (b := (E.degree2 : ℝ) + 1) hH hs0
      (by linarith) (by have := Nat.ceil_lt_add_one (a := 2 * (E.H : ℝ) * (1 + hs')) (by positivity); linarith)
      (by exact_mod_cast hHPos5)
    have hl : 0 ≤ Real.log (2 * ((E.H : ℝ) + hs') * ((E.degree2 : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have t1 := mul_le_mul_of_nonneg_left hLogBound28 (mul_nonneg hc0 hsq)
    have t2 : 3 * max c₀ 0 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.degree2 : ℝ) + 1)) ≤
        supportedSet * (E.degree2 : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.degree2 : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCond hsq) hl
    nlinarith
  ·
    obtain ⟨witness, hBase, hAux, hStep, hBound⟩ := AdaptedSectionFiniteness.exists_sl2_completion hp
    set M : ℕ := max p.1.natAbs p.2.natAbs
    have hM1 : 1 ≤ M := by
      by_contra hM
      push_neg at hM
      have ha : p.1 = 0 := by omega
      have hpSndZero : p.2 = 0 := by omega
      rw [ha, hpSndZero] at hp
      exact not_isCoprime_zero_zero hp
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := witness.map (Int.castRingHom (𝓞 L))
    have hγ : γ.det = 1 := by
      rw [show γ = (Int.castRingHom (𝓞 L)).mapMatrix witness from rfl, ← RingHom.map_det, hStep, map_one]
    have hHouseLe6 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ (M : ℝ) + 1 := by
      intro i j
      have := hBound i j
      have e : ((γ i j : 𝓞 L) : L) = ((witness i j : ℤ) : L) := by simp [γ]
      rw [e, NumberField.house_intCast]
      exact_mod_cast this
    have hProdHouseLe2 : ∀ v i j, NumberField.house (((E.mappedLift v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (M + 1) := by
      intro v i j
      have e : (((E.mappedLift v * γ) i j : 𝓞 L) : L) = ((E.mappedLift v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.mappedLift v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := hHouseLe6 0 j
      have g2 := hHouseLe6 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have hHouseNonneg3 := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.mappedLift v i 0 : 𝓞 L) : L)
      have hMNonneg : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 hHouseNonneg3 (by linarith)]
    set H' : ℕ := 2 * E.H * (M + 1)
    have hHPos5 : 1 ≤ H' := by
      have := E.one_le
      simp only [H']; nlinarith
    have hb : ∀ v i j, NumberField.house (((E.mappedLift v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (hProdHouseLe2 v i j).trans (by simp [H'])
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((p.1 : L), (p.2 : L)) := by
      simp [γ, hBase, hAux]
    have hAdaptedCol : E.IsAdapted (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
    have key := base (AdaptedSectionFiniteness.move h E γ hγ H' hHPos5 hb) (AdaptedSectionFiniteness.isAdapted_move_zero_one2 E γ hγ H' hHPos5 hb hAdaptedCol)
    rw [AdaptedSectionFiniteness.move_genericFiber_eq E γ hγ H' hHPos5 hb hAdaptedCol, hcol, AdaptedSectionFiniteness.move_z, AdaptedSectionFiniteness.move_totalRadius,
      AdaptedSectionFiniteness.move_height_eq2] at key
    have hOneLeM : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hLogBound28 := AdaptedSectionFiniteness.log_bound_mul2 (b := (E.degree2 : ℝ) + 1) hH hOneLeM (by linarith)
    have hHtEqLogM : AuxiliaryTheory.ht p = Real.log M := by simp [AuxiliaryTheory.ht, M]
    have hcast : ((H' : ℕ) : ℝ) = 2 * (E.H : ℝ) * ((M : ℝ) + 1) := by simp [H']
    rw [hcast] at key
    have hl : 0 ≤ Real.log (2 * (E.H : ℝ) * ((E.degree2 : ℝ) + 1)) + Real.log M :=
      add_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_nonneg hOneLeM)
    have t1 := mul_le_mul_of_nonneg_left hLogBound28 (mul_nonneg hc0 hsq)
    have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCond hsq) hl
    rw [hHtEqLogM]
    nlinarith

theorem exists_towerSpanBound : ∃ c : ℝ, ∀ supportedSet ≥ c, h.towerSpanBound supportedSet :=
  AdaptedSectionFiniteness.exists_towerSpanBound h

end LocalExpansionData

end ZeroEstimates.Field
