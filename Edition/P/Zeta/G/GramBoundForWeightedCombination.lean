/- Reading edition
Combines a telescoping inverse-power estimate with earlier flatness bounds to show the
Gram pairing between two gathered profiles dominated by the configuration's profile and
any weighted column combination is tiny.
-/

module
public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.C.CopyFrameTopModulusShiftLift
public import P.Zeta.C.CopyFrameProjectionApproximation
public import P.Zeta.C.CopyFrameProjectedGramUpperBound
public import P.Zeta.C.CopyFrameProjectedNormBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem CopyFrameBounds2.graded_piece_map_le (E : ZeroDensityData2 L) (k κ' : ℕ) :
    (E.Z ^ (k + 1))⁻¹ + E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have h1 : E.Z ^ κ' * (E.Z ^ (k + κ' + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ' + 1 = κ' + (k + 1) by omega, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos hZPos κ').ne', one_mul]
  have h2 : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by rw [pow_succ, mul_inv]
  have h3 : E.Z⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hHundredLeZ
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos hZPos k)
  rw [h1, h2]
  nlinarith

theorem gram_gather_combination_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (a₀ a₁ : GaloisWeightFamily L) (w : Fin F.M → ℝ≥0), GaloisWeightFamily.On2 E.g F.m a₀ → GaloisWeightFamily.On2 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      pairing2 (E.S.reduce2 (E.ℛ.evalOrZero a₀ F.q F.X ⊞₂ coneSum Finset.univ fun k => E.ℛ.evalOrZero a₁ F.q₁ (F.coords3 k)))
        (E.S.reduce2 (F.weightedCopySum w)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨topConst, hT⟩ := CopyFrameBounds2.top (L := L)
  obtain ⟨cN, hN⟩ := CopyFrameBounds2.norm (L := L) κ
  obtain ⟨orthConst, hO⟩ := CopyFrameBounds2.trace_zero_on_real_span hH κ (k + 1)
  obtain ⟨compatConst, hD⟩ := CopyFrameBounds2.dist_reduce_weightedCopySum_combinedOutput_le hH κ (k + (κ + 3) + 1)
  refine ⟨topConst + cN + orthConst + compatConst, fun E hE F hM a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw => ?_⟩
  have hMono : ∀ c', c' ≤ topConst + cN + orthConst + compatConst → E.withinBounds c' := fun _ h => hE.mono h
  obtain ⟨W, hWMem, hWProp, hWAux10⟩ := hT E (hMono topConst (by omega)) F
  have h1 := hO E (hMono orthConst (by omega)) F hM W hWMem hWProp a₀ a₁ w ha₀ ha₁ hs₀ hs₁ hw
  have h2 := hD E (hMono compatConst (by omega)) F hM W hWMem hWAux10 w hw
  have h3 := hN E (hMono cN (by omega)) F hM a₀ a₁ ha₀ ha₁ hs₀ hs₁
  have h4 := (abs_le.1 (MetricCone.abs_inner_sub_le_norm_mul_dist
    (E.S.reduce2 (E.ℛ.evalOrZero a₀ F.q F.X ⊞₂ coneSum Finset.univ fun k => E.ℛ.evalOrZero a₁ F.q₁ (F.coords3 k)))
    (E.S.reduce2 (F.weightedCopySum w))
    (E.S.reduce2 (E.combinedOutput (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)))).2
  have h5 := mul_le_mul h3 h2 dist_nonneg (pow_nonneg (le_trans (by norm_num) E.hundred_le) _)
  have hBound := CopyFrameBounds2.graded_piece_map_le E k (κ + 3)
  linarith

end ZetaTheory.ZeroDensityData2

end
