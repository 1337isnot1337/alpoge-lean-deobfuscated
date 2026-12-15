/- Reading edition
Proves integer log height is subadditive, boundedness of an ordinary cotangent realization
is monotone in its bound, and derives a realization bound from base form and level
hypotheses.
-/

module

public import P.AbelianHeights.E.EffectiveNullstellensatzAndHeightPipeline
import P.AbelianHeights.H.HeightAndWeightFiltrationLemmas
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem int_log_height_mul_le (x y : ℤ) : ArithmeticCore.integerLogHeight (x * y) ≤ ArithmeticCore.integerLogHeight x + ArithmeticCore.integerLogHeight y := by
  unfold ArithmeticCore.integerLogHeight
  have h1 : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have h3 : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have h4 : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (by nlinarith) (mul_le_mul h3 h4 (abs_nonneg _) (by linarith))

private theorem is_bounded_mono4 {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : JacobianPresentation ι} {s s' : ℕ} (h : V.HasComplexityAtMost s) (hs : s ≤ s') : V.HasComplexityAtMost s' := by
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  exact ⟨h.1.trans hs, fun i => ⟨(h.2.1 i).1.trans hs, fun a => ((h.2.1 i).2 a).trans hz⟩,
    h.2.2.1.trans hs, fun a => (h.2.2.2 a).trans hz⟩

theorem cotangent_realization_bound_of_inputs : polyFamilyHeightBoundAssembly := by
  intro baseForm J₀ hT hL ι κ _ _ _ ρ D N k n hρ hDWeight hNBound hk hkLe J z τ u γ M hBound hz hRhoBound hzu hγ hM
    hDAux6 hLogHeight H
  have hDz : eval z D ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hDAux6
    exact hM hDAux6
  obtain ⟨V, hVs, hPreimageEq, hDeltaNe, hLift⟩ := hT ι κ ρ D N hρ hDWeight hNBound z hRhoBound hDz
  set s := baseForm N with hs
  have hVStep : V.HasComplexityAtMost (s + N + 1) := is_bounded_mono4 hVs (by omega)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hJEq : (polyFamilyHeightThreshold baseForm J₀ N n : ℝ) = J₀ (s + N + 1) n + 8 * ((s : ℝ) + 1) ^ 2 := by
    simp [polyFamilyHeightThreshold, hs]
  have hJBaseNonneg : (0 : ℝ) ≤ J₀ (s + N + 1) n := Nat.cast_nonneg _
  have hJ₀ : (J₀ (s + N + 1) n : ℝ) ≤ J := by
    have : (0 : ℝ) ≤ 8 * ((s : ℝ) + 1) ^ 2 := by positivity
    linarith
  have hJLower : 8 * ((s : ℝ) + 1) ^ 2 ≤ J := by linarith
  have hJNonneg : 0 ≤ J := le_trans (by positivity) hJLower
  have hzJ : ∀ l, ArithmeticCore.integerLogHeight (z l) ≤ J / 8 := fun l => by
    have := mul_le_mul_of_nonneg_right (hz l).2.2 hJNonneg
    linarith [(hz l).1]
  have hDeltaHeight : ArithmeticCore.integerLogHeight (eval z V.Δ) ≤ s * J := by
    have h := HeightWeightLemmas.integer_log_height_eval_le2 V.Δ z (J / 8) (by linarith) hzJ
    have hDeltaBound := HeightWeightLemmas.log_coeff_sum_le_of_bounded2 V.Δ s hVs.1 hVs.2.2.1 hVs.2.2.2
    have hDegLe : (V.Δ.totalDegree : ℝ) ≤ s := by exact_mod_cast hVs.2.2.1
    have e1 : (V.Δ.totalDegree : ℝ) * (J / 8) ≤ s * (J / 8) :=
      mul_le_mul_of_nonneg_right hDegLe (by linarith)
    have e2 : (s : ℝ) * (s + 1) ≤ s * (J / 8) := by
      apply mul_le_mul_of_nonneg_left _ hs0
      nlinarith
    nlinarith
  set k' := k + s with hk'
  set M' := M * eval z V.Δ with hM'
  have hkCast : (k' : ℝ) = k + s := by rw [hk']; push_cast; ring
  have hMHeight : ArithmeticCore.integerLogHeight M' ≤ (k' : ℝ) * J := by
    have := int_log_height_mul_le M (eval z V.Δ)
    rw [hkCast]
    nlinarith
  have hτ : ∀ l, ArithmeticCore.integerLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l =>
    ⟨(hz l).1, (hz l).2.1, (hz l).2.2.trans (by norm_num)⟩
  refine hL ι V (s + N + 1) k' n hVStep (by omega) (by omega) J z τ u γ M' hJ₀ hτ hPreimageEq hzu hγ
    (mul_ne_zero hM hDeltaNe) (dvd_mul_left _ _) hMHeight ?_
  intro p _ hp hpLarge
  have hkp : k < p := lt_of_le_of_lt (by omega) hp
  have hNotDvd : ¬ (p : ℤ) ∣ M := fun h => hpLarge (Dvd.dvd.mul_right h _)
  obtain ⟨P, R, hP1, hR1, hPRSpec, hPz, hPR⟩ := H p hkp hNotDvd
  have hkLeCast : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  refine ⟨P, R, HeightWeightLemmas.mem_weight_at_most_mono8 hkLeCast hP1, HeightWeightLemmas.mem_weight_at_most_mono8 hkLeCast hR1, hPRSpec, hPz,
    ?_⟩
  intro S _ _ x hx
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
  obtain ⟨hxMem, hxu⟩ := hx
  have hDeltaUnit : IsUnit (aeval x V.Δ) := WittVector.isUnit_of_coeff_zero_ne_zero _ hxu.ne_zero
  obtain ⟨liftWitness, hLiftSpec⟩ := hLift (WittVector p S) x hxMem hDeltaUnit
  exact hPR S x liftWitness (hLiftSpec.map (WittVector.constantCoeff (p := p) (R := S)))

end ArithmeticCore.AbelianHeights2
