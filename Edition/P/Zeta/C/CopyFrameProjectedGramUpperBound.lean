/- Reading edition
Proves an inverse-power-of-Z upper bound on the Gram pairing between a copy frame gathered
box sum and a projected weighted top-modulus family matching its shifted coordinates.
-/

module
public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.B.BandApproximationProfileEstimates
public import P.Zeta.F.FixedPolarBoxSumOrthogonality

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameBounds2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem trace_zero_on_real_span (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → SampleDomain → ResidueVector E.w.D E.top, E.jointlyNondegenerate W →
    (∀ i, prob (fun ω => E.upper_companion (2 * F.r) (W i) ω ≠ E.matrixCombine (augmentedMatrix6 (Fin F.M)) (2 * F.r) F.digitsOf i ω) ≤
      E.sc.τ / 16) →
    ∀ (a₀ a₁ : GaloisWeightFamily L) (w : Fin F.M → ℝ≥0), GaloisWeightFamily.On2 E.g F.m a₀ → GaloisWeightFamily.On2 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      pairing2 (E.S.reduce2 (E.ℛ.evalOrZero a₀ F.q F.X ⊞₂ coneSum Finset.univ fun k => E.ℛ.evalOrZero a₁ F.q₁ (F.coords3 k)))
        (E.S.reduce2 (E.combinedOutput (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := gram_le_of_matrix_agreement hH (κ + 1) k
  obtain ⟨c₂, h₂⟩ := exists_const_size_conditions (L := L)
  obtain ⟨c₃, h₃⟩ := depth_and_layout_bounds (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM W hW hres a₀ a₁ w ha₀ ha₁ hWin hle₁ hw => ?_⟩
  have hEcOne : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hESecond : E.withinBounds c₂ := hE.mono (le_max_of_le_right (le_max_left _ _))
  have hEcThree : E.withinBounds c₃ := hE.mono (le_max_of_le_right (le_max_right _ _))
  obtain ⟨hMemAll, hMemAux, -, -⟩ := h₂ E hESecond F
  obtain ⟨hMonoEq, hSeparation, htSpec, hts', hDegree, hfm, hgm⟩ := h₃ E hEcThree F
  have hSizeQ : E.SizeParams F.m F.y F.q := hMemAll F.y (by simp) F.q (by simp)
  have hSizeQOne : E.SizeParams F.m F.y F.q₁ := hMemAll F.y (by simp) F.q₁ (by simp)
  have hSizeTop : E.SizeParams F.m F.c E.top := hMemAll F.c (by simp) E.top (by simp)
  let a : Option (Fin F.M) → GaloisWeightFamily L := fun i => i.elim a₀ fun _ => a₁
  let cc : Option (Fin F.M) → GaloisWeightFamily L := fun i => i.elim 0 fun j => w j • F.c
  have hSizeAll : ∀ i, E.SizeParams F.m (a i) (F.modulusOf i) := by
    intro i
    cases i with
    | none =>
      unfold ZeroDensityData2.SizeParams
      exact ⟨hSizeQ.1, hSizeQ.2.1, hSizeQ.2.2.1, ha₀, hSizeQ.2.2.2.2⟩
    | some _ =>
      unfold ZeroDensityData2.SizeParams
      exact ⟨hSizeQOne.1, hSizeQOne.2.1, hSizeQOne.2.2.1, ha₁, hSizeQOne.2.2.2.2⟩
  have hfc : ∀ i, E.SizeParams F.m (cc i) E.top := by
    intro i
    cases i with
    | none =>
      have h0 : ((0 : ℝ≥0) • F.c) = 0 := zero_smul _ _
      have hon : GaloisWeightFamily.On2 E.g F.m (0 : GaloisWeightFamily L) := h0 ▸ on_smul_of_le_one hSizeTop.2.2.2.1 zero_le_one
      unfold ZeroDensityData2.SizeParams
      exact ⟨hSizeTop.1, hSizeTop.2.1, hSizeTop.2.2.1, hon, hSizeTop.2.2.2.2⟩
    | some j =>
      unfold ZeroDensityData2.SizeParams
      exact ⟨hSizeTop.1, hSizeTop.2.1, hSizeTop.2.2.1, on_smul_of_le_one hSizeTop.2.2.2.1 (hw j), hSizeTop.2.2.2.2⟩
  have hac : ∀ i τ j μ', a i τ j μ' ≤ E.weightLevelSet F.pairDepths τ j μ' := by
    intro i τ j μ'
    cases i with
    | none => exact hWin τ j μ'
    | some _ => exact hle₁ τ j μ'
  have hcc : ∀ i τ j μ', cc i τ j μ' ≤ E.weightLevelSet F.fixedSlotDepths τ j μ' := by
    intro i τ j' μ'
    cases i with
    | none =>
      show (0 : ℝ≥0) ≤ _
      exact zero_le
    | some j =>
      show w j • F.c τ j' μ' ≤ _
      rw [smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le (hw j)).trans (hMonoEq τ j' μ')
  have hWellFormed : ∀ i, E.AdmissibleModulus F.m (2 * F.r) (F.modulusOf i) := by
    intro i
    cases i with
    | none => exact hMemAux F.q (by simp)
    | some _ => exact hMemAux F.q₁ (by simp)
  have hTopValid : ∀ _ : Option (Fin F.M), E.AdmissibleModulus F.m (2 * F.r) E.top := fun _ => hMemAux E.top (by simp)
  have hProp : E.jointlyNondegenerate F.digitsOf := (nondegenerate_digit_families F).2.2.2
  have hcard : (Fintype.card (Option (Fin F.M)) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_option, Fintype.card_fin, pow_succ]
    have hHundredLe := E.hundred_le
    have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.hOneLeM7
    have hZPowNonneg : (0 : ℝ) ≤ E.Z ^ κ := le_trans (by positivity) hM
    have := mul_le_mul_of_nonneg_left hHundredLe hZPowNonneg
    push_cast
    linarith
  have hX' := nondegenerate_family_iff.1 hProp
  have hxo : ∀ i, InFixedPolar (E.ℛ.evalOrZero (a i) (F.modulusOf i) (F.digitsOf i)) ∧ Invariant2 (F.digitsOf i) (E.ℛ.evalOrZero (a i) (F.modulusOf i) (F.digitsOf i)) := by
    intro i
    have hT : ShiftChainCondition E.w E.sc E.depth6 E.B F.m (a i) :=
      ⟨(hSizeAll i).1, (hSizeAll i).2.1, E.g, E.width_params_exist, E.hAdmit, (hSizeAll i).2.2.2.1⟩
    exact ⟨E.ℛ.outputNode (F.digitsOf i) hT (hSizeAll i).2.2.2.2 (hX'.1 i), E.ℛ.fix (F.digitsOf i) hT (hSizeAll i).2.2.2.2 (hX'.1 i)⟩
  have hsum : E.combinedOutput a F.modulusOf F.digitsOf =
      E.ℛ.evalOrZero a₀ F.q F.X ⊞₂ coneSum Finset.univ fun k => E.ℛ.evalOrZero a₁ F.q₁ (F.coords3 k) :=
    FixedPolarOrthogonality.finset_box_sum_option_of_flat hProp (fun i => E.ℛ.evalOrZero (a i) (F.modulusOf i) (F.digitsOf i)) (fun i => (hxo i).1)
      (fun i => (hxo i).2)
  have key := h₁ E hEcOne F.m (2 * F.r) F.pairDepths F.fixedSlotDepths a cc (augmentedMatrix6 (Fin F.M)) F.modulusOf (fun _ => E.top) F.digitsOf W
    (Or.inr rfl) hcard F.hOneLeM6 F.m_le_Z F.m_le_n hfm hgm hSeparation hDegree htSpec hts' hSizeAll hfc hac hcc hWellFormed hTopValid
    hProp hW hres
  rw [hsum] at key
  exact key

end ZetaTheory.ZeroDensityData2.CopyFrameBounds2

end
