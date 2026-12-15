/- Reading edition
Relates integer interpolation to fibre interpolation and bounds the distance between
interpolated reductions and the reduction of a scaled point by k·e1 + 2·w·T + k·e under
profile and cone hypotheses.
-/

module

public import P.AuxiliaryBounds.R.RowShearBoundsAndConeSums
public import P.AuxiliaryBounds.S.ShearEstimatesWithWindowedGaps
public import P.ZeroEstimates.U.UnipotentShearMatrix

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

open Classical in
theorem fibre_interp_int_eq_fibre_interp {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (z : Fin k → W.M.F) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') (hz : ∀ v, z v = x (c v)) (u : ℤ) :
    hDataZ p c z u = fibreInterp p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (extendByZeroAtInfinity2 x)
      ((u : ZMod p) : OnePoint (ZMod p)) := by
  have hInjective26 : Function.Injective (algebraMap (ZMod p) (PrimeFieldClosure p)) := (algebraMap (ZMod p) (PrimeFieldClosure p)).injective
  have hcast : ∀ n : ℤ, embed2 (K := PrimeFieldClosure p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    intro n
    simp [embed2, map_intCast]
  unfold hDataZ fibreInterp
  rw [hcast u]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (embed2 (K := PrimeFieldClosure p) p) =
      Finset.univ.image fun v => ((c v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply supportFiberLimit_congr
  intro v hWitness
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hWitness
  have hex : ∃ i', ((c i' : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : PrimeFieldClosure p)) = (c i : PrimeFieldClosure p) := OnePoint.coe_injective hex.choose_spec
    apply hInjective26
    simpa [map_intCast] using h2
  rw [hi, hz i]
  have hinv : Function.invFun (embed2 (K := PrimeFieldClosure p) p) ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (embed2 (K := PrimeFieldClosure p) p).injective _
  simp only [hinv, extendByZeroAtInfinity2, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem dist_fibreInterp_reduce_le (w : Setup2) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {T scale12 e₁ e : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hOneLeScale9 : 1 ≤ scale12) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) {k : ℕ}
    (hk : 3 ≤ k) (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ scale12 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun ω α => E α ω) (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.A.M.F)
    (hCover18 : ∀ v, dist (w.A.restrictValue P (z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : ℤ) (x : w.A.M.F)
    (hx : dist (w.A.restrictValue P x) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (u : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (hDataZ (P : ℕ) c (fun v => w.A.restrictValue P (z v)) u) (w.A.restrictValue P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * scale12 * T + k * e := by
  classical
  have := (w.core P).dense
  have hKPos : 0 < k := by omega
  set x' : ℤ → (w.core P).W'.M.F := shearedFieldElement (w.sys P h7) n b E none (some (.inr j)) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have hInftyNotMem : OnePoint.infty ∉ N := by
    simp [hN]
  have hDiffSupportLower : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → 1 ≤ μ := by
    intro m μ hd
    by_cases h0 : b none m μ = 0
    · have h1 : b (some (.inr j)) m μ ≠ 0 := by
        intro h1
        apply hd
        simp [h0, h1]
      exact (hsupp _ m μ h1).1.le
    · exact (hsupp _ m μ h0).1.le
  have hw := shear_estimate_of_windowed_gap (w.sys P h7) j b N w.uniform_zilber_pink_of_reduction hT hn hcard hb hLowerBound17 hsupp hint hInftyNotMem (hNcard ▸ hk)
    (lo := 1) (hi := scale12) (fun m μ hd => ⟨⟨hDiffSupportLower m μ hd, (hEval13 m μ hd).1⟩, by rw [hNcard]; exact (hEval13 m μ hd).2.1,
      (hEval13 m μ hd).2.2⟩) one_pos hOneLeScale9 le_rfl E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, hAuxProperty⟩ := hw
  have hInjective26 : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have hShiftedEvalEq : ∀ s : ℤ, w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).shiftIncrement (x' s) := by
    intro s
    rw [Setup2.coneSum_eq_shiftIncrement w P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (hCover18 ⟨0, hKPos⟩)
  have e1 : dist (hDataZ (P : ℕ) c (fun v => w.A.restrictValue P (z v)) u)
      (hDataZ (P : ℕ) c (fun v => (w.core P).shiftIncrement (x' (c v))) u) ≤ k * e₁ := by
    unfold hDataZ
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v hWitness
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hWitness
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← hShiftedEvalEq]
          exact hCover18 _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (hDataZ (P : ℕ) c (fun v => (w.core P).shiftIncrement (x' (c v))) u)
      ((w.core P).shiftIncrement ((k : ℝ≥0) • x' u)) ≤ 2 * scale12 * T := by
    rw [← shift_increment_fibre_interp_int (w.core P) c hInjective26, (w.core P).isometry_shift_increment.dist_eq,
      fibre_interp_int_eq_fibre_interp c hc (fun v => x' (c v)) x' hcong (fun v => rfl) u]
    have h := hAuxProperty u
    rwa [hNcard] at h
  have hShiftDistLe : dist ((w.core P).shiftIncrement ((k : ℝ≥0) • x' u)) (w.A.restrictValue P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).shiftIncrement ((k : ℝ≥0) • x' u) = (k : ℝ≥0) • (w.core P).shiftIncrement (x' u) := by
      simp only [Core.shiftIncrement]
      exact FiniteRankModel.isoTransfer_smul _ _ _ _
    rw [hi, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, dist_comm, ← hShiftedEvalEq]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (hDataZ (P : ℕ) c (fun v => w.A.restrictValue P (z v)) u) (hDataZ (P : ℕ) c (fun v => (w.core P).shiftIncrement (x' (c v))) u) +
        dist (hDataZ (P : ℕ) c (fun v => (w.core P).shiftIncrement (x' (c v))) u) ((w.core P).shiftIncrement ((k : ℝ≥0) • x' u)) +
        dist ((w.core P).shiftIncrement ((k : ℝ≥0) • x' u)) (w.A.restrictValue P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * scale12 * T + k * e := by linarith

end ZeroEstimates
