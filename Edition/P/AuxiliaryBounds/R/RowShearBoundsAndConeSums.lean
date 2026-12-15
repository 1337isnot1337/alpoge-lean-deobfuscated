/- Reading edition
Defines a shear equivalence on coordinate vectors, shows integer lift bounds survive a row
shear with controlled tolerance loss, and expresses the cone sum via the core shift
increment.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.S.ShiftIncrementCommutation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def coordinateShearEquiv {σ : Type} [DecidableEq σ] {m : ℕ} (i j : σ) (hij : i ≠ j) (s : ZMod m) :
    (σ → ZMod m) ≃ (σ → ZMod m) where
  toFun f := Function.update f i (f i + s * f j)
  invFun f := Function.update f i (f i - s * f j)
  left_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]
  right_inv f := by
    funext α
    by_cases h : α = i
    · subst h; simp [Function.update_of_ne hij.symm]
    · simp [Function.update_of_ne h]

theorem bounds_rowShear {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ τ₀ τ' : ℝ}
    {E : σ → SampleDomain → ZMod m} {V V' : σ → SampleDomain → ℤ} (hE : Bounds5 τ E V) {i j : σ} (hij : i ≠ j) (u : ℤ)
    (hDensityLe2 : prob (fun ω => V' i ω ≠ V i ω + u * V j ω) ≤ τ₀) (hV' : ∀ α, α ≠ i → V' α = V α)
    (hτ : 2 * τ + τ₀ ≤ τ') (hTauLower : 0 ≤ τ) : Bounds5 τ' (rowShear2 E i j (u : ZMod m)) V' := by
  obtain ⟨hU, hpr⟩ := hE
  have hTauZeroNonneg : 0 ≤ τ₀ := le_trans (Locality.prob_nonneg _) hDensityLe2
  refine ⟨?_, fun α => ?_⟩
  · have h := Locality.nondegenerate_comp_equiv hU (coordinateShearEquiv i j hij (u : ZMod m))
    convert h using 1
    funext ω α
    by_cases hα : α = i
    · subst hα; simp [rowShear2, coordinateShearEquiv]
    · simp [rowShear2, coordinateShearEquiv, Function.update_of_ne hα]
  · by_cases hα : α = i
    · subst hα
      have hsub : {ω | rowShear2 E α j (u : ZMod m) α ω ≠ project2 m (V' α) ω} ⊆
          ({ω | E α ω ≠ project2 m (V α) ω} ∪ {ω | E j ω ≠ project2 m (V j) ω}) ∪
            {ω | V' α ω ≠ V α ω + u * V j ω} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply hω
        simp only [rowShear2, Function.update_self, project2] at h1 h2 ⊢
        rw [h1, h2, h3]
        push_cast
        ring
      calc prob (fun ω => rowShear2 E α j (u : ZMod m) α ω ≠ project2 m (V' α) ω)
          ≤ pairConsistencyIndicator.real (({ω | E α ω ≠ project2 m (V α) ω} ∪ {ω | E j ω ≠ project2 m (V j) ω}) ∪
              {ω | V' α ω ≠ V α ω + u * V j ω}) := MeasureTheory.measureReal_mono hsub
        _ ≤ pairConsistencyIndicator.real ({ω | E α ω ≠ project2 m (V α) ω} ∪ {ω | E j ω ≠ project2 m (V j) ω}) +
              pairConsistencyIndicator.real {ω | V' α ω ≠ V α ω + u * V j ω} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (pairConsistencyIndicator.real {ω | E α ω ≠ project2 m (V α) ω} + pairConsistencyIndicator.real {ω | E j ω ≠ project2 m (V j) ω}) +
              pairConsistencyIndicator.real {ω | V' α ω ≠ V α ω + u * V j ω} := by
            gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
            gcongr
            · exact hpr α
            · exact hpr j
            · exact hDensityLe2
        _ ≤ τ' := by linarith
    · have h1 : rowShear2 E i j (u : ZMod m) α = E α := by
        simp [rowShear2, Function.update_of_ne hα]
      rw [h1, hV' α hα]
      exact (hpr α).trans (by linarith)

theorem Setup2.coneSum_eq_shiftIncrement (w : Setup2) (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} [Fintype σ]
    (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) :
    w.coneSum2 P n a E = (w.core P).shiftIncrement (Cone.coneSum2 (w.sys P h) n a fun ω α => E α ω) := by
  simp only [Setup2.coneSum2, Setup2.cone2, dite_eq_left, h, Cone.coneSum2]
  rw [shift_increment_finset_box_sum]

end ZeroEstimates
