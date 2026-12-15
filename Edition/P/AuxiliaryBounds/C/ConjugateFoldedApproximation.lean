/- Reading edition
Shows that restriction fixes zero and that path approximation survives scaling by c≤1. For
supported prime weightings, folded sums of discrete approximants keep finiteness, grid,
height and restriction-distance bounds for most primes.
-/

module
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.F.FieldGridHeightAndReductionDefects
public import P.AuxiliaryBounds.F.FiniteBasicFlowsAndHeight
public import P.AuxiliaryBounds.F.FoldedApproximationCombination

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem reduceFiltration_zero (P : Nat.Primes) : w.reduce2 P 0 = 0 :=
  w.primeReduction_zero P

theorem pathApproximation_smul {x : w.W.M.F} {R B e : ℝ} (h : w.PathApproximation x R B e) {c : ℝ≥0} (hc : c ≤ 1)
    (hR : 0 ≤ R) : w.PathApproximation (c • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  have hB : 0 ≤ B := (ExtHeight.height_nonneg30 _ hy.fin).trans hy.ht
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, ExtHeight.mono (ExtHeight.smul hy c) (mul_le_of_le_one_left hR hc')
    (mul_le_of_le_one_left hB hc'), ?_⟩
  rw [AuxiliaryTheory.MetricCone.dist_smul_smul]
  exact (mul_le_of_le_one_left dist_nonneg hc').trans hd

theorem foldr_combine_approx {ι : Type} (ω : PrimeWeights2) (hω : w.Support2 ω) (z u : ι → w.W.M.F) {N : ℕ}
    {δ R₁ S B₀ e₀ H K m : ℝ} (hδ : 0 < δ) (hDeltaLe11 : δ ≤ S) (hR₁ : 0 ≤ R₁) (hS : N * R₁ ≤ S) (hK : 0 < K)
    (hm : m = w.supportedSet * S * Real.log (2 * S / δ)) (hH : N * (B₀ + m) ≤ H) (l : List ι) (hl : l.length ≤ N)
    (hz : ∀ i ∈ l, w.isFiniteBasic (z i) ∧ GridBounded (z i) δ R₁ ∧ w.negativeDegreeIntegral (z i) ≤ B₀ ∧ |(z i).mean2| ≤ 2 * δ ∧
      dist (z i) (u i) ≤ e₀ + 2 * δ) :
    w.isFiniteBasic ((l.map z).foldr (· ⊞₂ ·) 0) ∧ GridBounded ((l.map z).foldr (· ⊞₂ ·) 0) δ (l.length * R₁) ∧
      w.negativeDegreeIntegral ((l.map z).foldr (· ⊞₂ ·) 0) ≤ l.length * (B₀ + m) ∧
      |((l.map z).foldr (· ⊞₂ ·) 0).mean2| ≤ l.length * (2 * δ) ∧
      dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (e₀ + 2 * δ) ∧
      ω.ForMostGoodPrimes (l.length * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ))) fun P =>
        dist (w.reduce2 P ((l.map z).foldr (· ⊞₂ ·) 0)) ((l.map fun i => w.reduce2 P (z i)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
    refine ⟨ExtHeight.isFiniteBasic_zero _, gridBounded_zero hδ, le_of_eq (ExtHeight.height_zero2 _), by simp [firstMoment_zero],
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
    have hLengthMulRLeS : (l.length : ℝ) * R₁ ≤ S := by nlinarith
    have hS0 : 0 < S := hδ.trans_le hDeltaLe11
    have hB₀ : 0 ≤ B₀ := (ExtHeight.height_nonneg30 _ hzHead).trans hzPrimeBound
    have hm0 : 0 ≤ m := by
      rw [hm]
      refine mul_nonneg (mul_nonneg ?_ hS0.le) (Real.log_nonneg ?_)
      · exact (Nat.cast_nonneg _).trans w.card_index_le_scale
      · rw [le_div_iff₀ hδ]
        linarith
    obtain ⟨hD, hcol, hDist⟩ :=
      w.box_height_and_reduction_bounds hδ hDeltaLe11 hzHead hTailHead (gridBounded_mono_radius hzRadius hROneLeS) (gridBounded_mono_radius hTailRadius hLengthMulRLeS)
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
    refine ⟨ExtHeight.is_finite_basic_box _ hzHead hTailHead, ?_, ?_, ?_, ?_, ?_⟩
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
    · have hB : ∀ T : Finset (Place2 L),
          ∑ q ∈ T, w.reductionDefectTerm q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S * w.logPrimeWeight q ≤ H := by
        intro T
        refine (hcol T).trans ?_
        have h1 : ((l.length : ℝ) + 1) * (B₀ + m) ≤ N * (B₀ + m) :=
          mul_le_mul_of_nonneg_right hk (add_nonneg hB₀ hm0)
        have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
        rw [← hm]
        linarith
      have hf : ∀ q, 0 ≤ w.reductionDefectTerm q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S := fun q =>
        (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 8 * S)).mp ((sq_nonneg _).trans (hDist q))
      have hM := w.forMostGoodPrimes_lt_of_sum_bound hω (fun q => w.reductionDefectTerm q (z i) ((l.map z).foldr (· ⊞₂ ·) 0) S) hf hB hK
      refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hTailSpec hM) (le_of_eq (by ring)) fun P hPIn hP => ?_
      obtain ⟨h1, h2⟩ := hP
      have hSp : P ∈ w.SubFamily := hω (Finset.mem_coe.mpr hPIn)
      have h2' := h2 hSp
      have hsq : dist (w.reduce2 P (z i ⊞₂ (l.map z).foldr (· ⊞₂ ·) 0))
          (w.reduce2 P (z i) ⊞₂ w.reduce2 P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤ √(8 * S * K) := by
        simp only [w.prime_reduction_eq_reduce_filtration hSp]
        refine (le_abs_self _).trans (Real.abs_le_sqrt ((hDist _).trans ?_))
        have : 0 ≤ 8 * S := by linarith
        exact mul_le_mul_of_nonneg_left h2'.le this
      have hFoldDist : dist (w.reduce2 P (z i) ⊞₂ w.reduce2 P ((l.map z).foldr (· ⊞₂ ·) 0))
          (w.reduce2 P (z i) ⊞₂ (l.map fun j => w.reduce2 P (z j)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
        refine (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact h1
      calc _ ≤ _ := dist_triangle _ (w.reduce2 P (z i) ⊞₂ w.reduce2 P ((l.map z).foldr (· ⊞₂ ·) 0)) _
        _ ≤ √(8 * S * K) + l.length * √(8 * S * K) := add_le_add hsq hFoldDist
        _ = ((l.length : ℝ) + 1) * √(8 * S * K) := by ring

end Setup2

end ZeroEstimates.Field.Quantitative2
