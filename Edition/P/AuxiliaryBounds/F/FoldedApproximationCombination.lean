/- Reading edition
Proves that the zero filtration has zero first moment, that reduction fixes zero, and that
path approximations survive scaling by c≤1. It then shows that folded box sums of discrete
approximants retain finiteness, grid bounds, height and reduction-distance estimates.
-/

module
public import P.AuxiliaryBounds.G.GridApproximationAndReductionBounds
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem firstMoment_zero {L : Type} [CompleteValuedLattice L] : (0 : Filtration2 L).mean2 = 0 := by
  have h := Filtration2.degree_box (0 : Filtration2 L) 0
  rw [AuxiliaryTheory.MetricCone.box_zero] at h
  linarith

variable (w : Setup2)

theorem Setup2.reduceFiltration_zero (P : Nat.Primes) : w.A.restrictValue P 0 = 0 := by
  have h := ArithmeticModel.reduce_smul P (0 : ℝ≥0) (0 : w.A.M.F)
  rw [AuxiliaryTheory.MetricCone.zero_smul2, AuxiliaryTheory.MetricCone.zero_smul2] at h
  exact h

theorem Setup2.pathApproximation_smul {x : w.A.M.F} {R B e : ℝ} (h : w.PathApproximation x R B e) {c : ℝ≥0} (hc : c ≤ 1)
    (hR : 0 ≤ R) : w.PathApproximation (c • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  have hB : 0 ≤ B := (DegreeTheory.D_nonneg w.d hy.fin).trans hy.ht
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, (hy.smul w.additionLawsExistIff c).mono (mul_le_of_le_one_left hR hc') (mul_le_of_le_one_left hB hc'), ?_⟩
  rw [AuxiliaryTheory.MetricCone.dist_smul_smul]
  exact (mul_le_of_le_one_left dist_nonneg hc').trans hd

theorem Setup2.foldr_combine_approx {ι : Type} (ω : PrimeWeights2) (z u : ι → w.A.M.F) {N : ℕ} {δ R₁ S B₀ e₀ H K m : ℝ}
    (hδ : 0 < δ) (hDeltaLe11 : δ ≤ S) (hR₁ : 0 ≤ R₁) (hS : N * R₁ ≤ S) (hK : 0 < K)
    (hm : m = 2000 * S * Real.log (2 * S / δ)) (hH : N * (B₀ + m) ≤ H) (l : List ι) (hl : l.length ≤ N)
    (hz : ∀ i ∈ l, w.A.isFiniteBasic (z i) ∧ GridBounded (z i) δ R₁ ∧ w.d.D (z i) ≤ B₀ ∧ |(z i).mean2| ≤ 2 * δ ∧
      dist (z i) (u i) ≤ e₀ + 2 * δ) :
    w.A.isFiniteBasic ((l.map z).foldr (· ⊞₂ ·) 0) ∧ GridBounded ((l.map z).foldr (· ⊞₂ ·) 0) δ (l.length * R₁) ∧
      w.d.D ((l.map z).foldr (· ⊞₂ ·) 0) ≤ l.length * (B₀ + m) ∧
      |((l.map z).foldr (· ⊞₂ ·) 0).mean2| ≤ l.length * (2 * δ) ∧
      dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (e₀ + 2 * δ) ∧
      ω.ForMostGoodPrimes (l.length * (H / (K * ω.Λ))) fun P =>
        dist (w.A.restrictValue P ((l.map z).foldr (· ⊞₂ ·) 0)) ((l.map fun i => w.A.restrictValue P (z i)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
    refine ⟨ArithmeticModel.isFiniteBasic.topPath, gridBounded_zero hδ, le_of_eq (DegreeTheory.D_zero w.d), by simp [firstMoment_zero],
      (dist_self _).le, ω.forMostGoodPrimes_zero_of_forall fun P _ => by simp [w.reduceFiltration_zero]⟩
  | cons i l ih =>
    have hl' : l.length ≤ N := by simp only [List.length_cons] at hl; omega
    obtain ⟨hzHead, hzRadius, hzPrimeBound, hzFirstMoment, hzDist⟩ := hz i List.mem_cons_self
    obtain ⟨hTailHead, hTailRadius, hTailBound, hListSpec, hTailProp, hTailSpec⟩ := ih hl' fun j hj => hz j (List.mem_cons_of_mem _ hj)
    have hk : (l.length : ℝ) + 1 ≤ N := by
      have : l.length + 1 ≤ N := by simpa only [List.length_cons] using hl
      exact_mod_cast this
    have hlen : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have hROneLeS : R₁ ≤ S := by nlinarith
    have hLenMulRLeS : (l.length : ℝ) * R₁ ≤ S := by nlinarith
    have hS0 : 0 ≤ S := hδ.le.trans hDeltaLe11
    have hB₀ : 0 ≤ B₀ := (DegreeTheory.D_nonneg w.d hzHead).trans hzPrimeBound
    have hm0 : 0 ≤ m := by
      rw [hm]
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    obtain ⟨hD, hcol, hDist⟩ :=
      w.box_height_and_reduction_bounds hδ hDeltaLe11 hzHead hTailHead (gridBounded_mono_radius hzRadius hROneLeS) (gridBounded_mono_radius hTailRadius hLenMulRLeS)
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
    refine ⟨hzHead.box hTailHead, ?_, ?_, ?_, ?_, ?_⟩
    · have e1 : ((l.length : ℝ) + 1) * R₁ = R₁ + l.length * R₁ := by ring
      rw [e1]
      exact GridBounded.box hδ hzRadius hTailRadius
    · have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
      rw [e1]
      linarith
    · rw [Filtration2.degree_box]
      have e1 : ((l.length : ℝ) + 1) * (2 * δ) = 2 * δ + l.length * (2 * δ) := by ring
      rw [e1]
      exact (abs_add_le _ _).trans (add_le_add hzFirstMoment hListSpec)
    · have e1 : ((l.length : ℝ) + 1) * (e₀ + 2 * δ) = (e₀ + 2 * δ) + l.length * (e₀ + 2 * δ) := by ring
      rw [e1]
      exact (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add hzDist hTailProp)
    · have hB : ∑ P ∈ ω.S, w.A.mapVector P (z i) ((l.map z).foldr (· ⊞₂ ·) 0) * Real.log P ≤ H := by
        refine (hcol ω.S).trans ?_
        have h1 : ((l.length : ℝ) + 1) * (B₀ + m) ≤ N * (B₀ + m) :=
          mul_le_mul_of_nonneg_right hk (add_nonneg hB₀ hm0)
        have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
        rw [← hm]
        linarith
      have hM := ω.forMost_lt_of_weighted_log_sum (fun P => w.A.mapVector P (z i) ((l.map z).foldr (· ⊞₂ ·) 0))
        (fun P => ArithmeticModel.map_vector_nonneg P _ _) hK hB
      refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hTailSpec hM) (le_of_eq (by ring)) fun P _ hP => ?_
      obtain ⟨h1, h2⟩ := hP
      have hsq : dist (w.A.restrictValue P (z i ⊞₂ (l.map z).foldr (· ⊞₂ ·) 0))
          (w.A.restrictValue P (z i) ⊞₂ w.A.restrictValue P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤ √(8 * S * K) := by
        rw [← abs_of_nonneg dist_nonneg]
        refine Real.abs_le_sqrt ((hDist P).trans ?_)
        have : 0 ≤ 8 * S := by linarith
        exact mul_le_mul_of_nonneg_left h2.le this
      have hDistSum : dist (w.A.restrictValue P (z i) ⊞₂ w.A.restrictValue P ((l.map z).foldr (· ⊞₂ ·) 0))
          (w.A.restrictValue P (z i) ⊞₂ (l.map fun j => w.A.restrictValue P (z j)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
        refine (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact h1
      calc _ ≤ _ := dist_triangle _ (w.A.restrictValue P (z i) ⊞₂ w.A.restrictValue P ((l.map z).foldr (· ⊞₂ ·) 0)) _
        _ ≤ √(8 * S * K) + l.length * √(8 * S * K) := add_le_add hsq hDistSum
        _ = ((l.length : ℝ) + 1) * √(8 * S * K) := by ring

end ZeroEstimates
