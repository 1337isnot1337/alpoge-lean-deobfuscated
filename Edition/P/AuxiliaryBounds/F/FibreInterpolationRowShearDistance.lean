/- Reading edition
Bounds the distance between a fibre interpolation of reduced points and the reduction of a
scaled point by k·e1 + 2BT + k·e, using decreasing weight profiles and a row-shear error
hypothesis.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.AuxiliaryBounds.I.InterpolatedReductionDistanceBound
public import P.AuxiliaryBounds.R.ReindexedShearInterpolation
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem dist_fibreInterp_rowShear_le (w : Setup2 L) (P : Nat.Primes) (hP : P ∈ w.SubFamily) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T scale12 e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (component2 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsDecreasingProfile n (b i)) (hOneLeScale9 : 1 ≤ scale12)
    (hLowerBound17 : ∀ i m μ, (b i m μ : ℝ) ≤ scale12) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), component2) m μ ≤ b (none, component2) m μ ∧
      b (none, component2) (m + 1) μ ≤ b (some (.inr j), component2) m μ) {k : ℕ} (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ≠ 0 → μ ≤ scale12 ∧
      2 * μ / k ≤ (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ∧
      (b (none, component2) m μ : ℝ) - b (some (.inr j), component2) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (hCover18 : ∀ v, dist (w.reduce2 P (z v))
      (w.toBase5.coneSum2 P n b (rowShear2 E (none, component2) (some (.inr j), component2) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (s : ℤ) (x : w.W.M.F)
    (hx : dist (w.reduce2 P x)
      (w.toBase5.coneSum2 P n b (rowShear2 E (none, component2) (some (.inr j), component2) (s : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (hDataZ (P : ℕ) c (fun v => w.reduce2 P (z v)) s) (w.reduce2 P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * scale12 * T + k * e := by
  classical
  have := (w.core P).dense
  have hkPos : 0 < k := by omega
  have hij : ((none, component2) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), component2) := by simp
  set x' : ℤ → (w.core P).W'.M.F := shearedFieldElement (w.sys P h7) n b E (none, component2) (some (.inr j), component2) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have hInftyNotMem : OnePoint.infty ∉ N := by
    simp [hN]
  have hWPos : 0 < scale12 := by linarith
  have hw := shear_interpolation_estimate_reindex (w.sys P h7) b N w.uniform_zilber_pink_of_reduction hT hn hij hcard hb hLowerBound17 hsupp hint hInftyNotMem (hNcard ▸ hk)
    (fun m μ hd => ⟨(hEval13 m μ hd).1, by rw [hNcard]; exact (hEval13 m μ hd).2.1, (hEval13 m μ hd).2.2⟩) hWPos E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, hAuxProperty⟩ := hw
  have hInjective : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have hEvalEq : ∀ t : ℤ, w.toBase5.coneSum2 P n b (rowShear2 E (none, component2) (some (.inr j), component2) (t : ZMod ((P : ℕ) ^ n))) =
      (w.core P).shiftIncrement (x' t) := by
    intro t
    rw [ZeroEstimates.Setup2.coneSum_eq_shiftIncrement w.toBase5 P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (hCover18 ⟨0, hkPos⟩)
  have e1 : dist (hDataZ (P : ℕ) c (fun v => w.reduce2 P (z v)) s)
      (hDataZ (P : ℕ) c (fun v => (w.core P).shiftIncrement (x' (c v))) s) ≤ k * e₁ := by
    unfold hDataZ
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v hvMem
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvMem
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← hEvalEq]
          exact hCover18 _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (hDataZ (P : ℕ) c (fun v => (w.core P).shiftIncrement (x' (c v))) s)
      ((w.core P).shiftIncrement ((k : ℝ≥0) • x' s)) ≤ 2 * scale12 * T := by
    rw [← shift_increment_fibre_interp_int (w.core P) c hInjective, (w.core P).isometry_shift_increment.dist_eq,
      fibre_interp_int_eq_fibre_interp c hc (fun v => x' (c v)) x' hcong (fun v => rfl) s]
    have h := hAuxProperty s
    rwa [hNcard] at h
  have hDistLe : dist ((w.core P).shiftIncrement ((k : ℝ≥0) • x' s)) (w.reduce2 P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).shiftIncrement ((k : ℝ≥0) • x' s) = (k : ℝ≥0) • (w.core P).shiftIncrement (x' s) := by
      simp only [Core.shiftIncrement]
      exact FiniteRankModel.isoTransfer_smul _ _ _ _
    rw [hi, Setup2.prime_reduction_smul, MetricCone.dist_smul_smul, dist_comm, ← hEvalEq]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (hDataZ (P : ℕ) c (fun v => w.reduce2 P (z v)) s) (hDataZ (P : ℕ) c (fun v => (w.core P).shiftIncrement (x' (c v))) s) +
        dist (hDataZ (P : ℕ) c (fun v => (w.core P).shiftIncrement (x' (c v))) s) ((w.core P).shiftIncrement ((k : ℝ≥0) • x' s)) +
        dist ((w.core P).shiftIncrement ((k : ℝ≥0) • x' s)) (w.reduce2 P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * scale12 * T + k * e := by linarith

end ZeroEstimates.Field.Quantitative2
