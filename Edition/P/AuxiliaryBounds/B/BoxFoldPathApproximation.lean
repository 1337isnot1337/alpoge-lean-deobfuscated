/- Reading edition
Shows that a box fold of centered path-approximable points is again path-approximable with
enlarged parameters. Its prime reductions stay close to folds of the reductions for most
good primes.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedApproximantCombinations
public import P.AuxiliaryBounds.C.ConjugateFoldedApproximation
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.F.FieldGridHeightAndReductionDefects

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.Foundations
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

private theorem dist_foldr_box_sum_le_sum_add_length_mul {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (a b : ι → X) (f : ι → ℝ) (c : ℝ) :
    ∀ l : List ι, (∀ i ∈ l, dist (a i) (b i) ≤ f i + c) →
      dist ((l.map a).foldr (· ⊞₂ ·) 0) ((l.map b).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * c := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons i l ih =>
    intro hl
    rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, List.map_cons, List.sum_cons,
      List.length_cons]
    have h1 := hl i List.mem_cons_self
    have h2 := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    push_cast
    linarith

theorem boxFold_pathApproximation {ι : Type} (l : List ι) {N : ℕ} (hl : l.length ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (f : ι → ℝ) (ω : PrimeWeights2) (hω : w.Support2 ω) {R₀ B₀ e₀ e₁ S : ℝ}
    (hx0 : ∀ i ∈ l, (x i).mean2 = 0) (hx : ∀ i ∈ l, w.PathApproximation (x i) R₀ B₀ (f i))
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (hBaseErrorLeOne : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.supportedSet * N * S * Real.log (2 * S / e₀))) /
      e₁ ^ 3 ≤ ω.Λ) :
    w.PathApproximation ((l.map x).foldr (· ⊞₂ ·) 0) (2 * S) (N * B₀ + w.supportedSet * N * S * Real.log (2 * S / e₀))
        ((l.map f).sum + 20 * N * e₀) ∧
      ω.ForMostGoodPrimes e₁ fun P => dist (w.reduce2 P ((l.map x).foldr (· ⊞₂ ·) 0))
        ((l.map fun i => w.reduce2 P (x i)).foldr (· ⊞₂ ·) 0) ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, hKDef⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + w.supportedSet * N * S * Real.log (2 * S / e₀) with hHDef
  set m := w.supportedSet * S * Real.log (2 * S / e₀) with hmEq2
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hOneLeW : (1 : ℝ) ≤ w.supportedSet := hOneLeCardD.trans w.card_index_le_scale
  have hOneLeN : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNPos : (0 : ℝ) < N := by linarith
  have hThreeNLeS : 3 * (N : ℝ) ≤ S := by rw [hS]; nlinarith
  have hS0 : 0 < S := by linarith
  have hE0LeS : e₀ ≤ S := by linarith
  have hR₁ : 0 ≤ R₀ + 2 * e₀ := by linarith
  have hNRLeS : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith) hNPos.le
  have hDenomPos : 0 < 8 * S * (N : ℝ) ^ 2 := mul_pos (mul_pos (by norm_num) hS0) (pow_pos hNPos 2)
  have hK : 0 < K := by rw [hKDef]; exact div_pos (pow_pos he₁ 2) hDenomPos
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg (by linarith) hS0.le)
    (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have hHNonneg : 0 ≤ H := by
    have : (N : ℝ) * m = w.supportedSet * N * S * Real.log (2 * S / e₀) := by rw [hmEq2]; ring
    rw [hHDef]; nlinarith
  have hex : ∀ i, ∃ y : w.W.M.F, i ∈ l → (w.isFiniteBasic y ∧ GridBounded y e₀ (R₀ + 2 * e₀) ∧ w.negativeDegreeIntegral y ≤ B₀ ∧
      |y.mean2| ≤ 2 * e₀ ∧ dist y (x i) ≤ f i + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ l
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.exists_grid_approx_of_path (hx i hi) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hcard : (l.length : ℝ) ≤ N := by exact_mod_cast hl
  have hlen0 : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  have hle : (l.length : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hcard he₀.le
  have hNe : (0 : ℝ) ≤ N * e₀ := mul_nonneg hNPos.le he₀.le
  obtain ⟨hFixQ, hDigitSumMem, hStepSpec, hListSpec, -, hTailSpec⟩ := w.foldr_combine_approx ω hω z z (H := H) (K := K)
    (m := m) (B₀ := B₀) (e₀ := e₀) he₀ hE0LeS hR₁ hNRLeS hK rfl (le_of_eq (by rw [hHDef, hmEq2]; ring)) l hl
    fun i hi => ⟨(hz i hi).1, (hz i hi).2.1, (hz i hi).2.2.1, (hz i hi).2.2.2.1, by
      rw [dist_self]; linarith⟩
  have hDistFoldLe : dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) ≤
      (l.map f).sum + l.length * (2 * e₀) :=
    dist_foldr_box_sum_le_sum_add_length_mul z x f (2 * e₀) l fun i hi => (hz i hi).2.2.2.2
  refine ⟨⟨((l.map z).foldr (· ⊞₂ ·) 0).center2, ?_, ?_⟩, ?_⟩
  · have hr : IsBoundedBy ((l.map z).foldr (· ⊞₂ ·) 0) (l.length * (R₀ + 2 * e₀)) := by
      unfold GridBounded at hDigitSumMem
      unfold IsBoundedBy
      exact ⟨hDigitSumMem.2.1, hDigitSumMem.2.2⟩
    refine (Ext.IsRat.center2 hFixQ hr).mono ?_ ?_
    · have h1 : (l.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) hNRLeS
      have h2 : (l.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (l.length : ℝ) * (B₀ + m) := hStepSpec
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [hHDef, hmEq2]; ring
  · calc _ ≤ dist ((l.map z).foldr (· ⊞₂ ·) 0).center2 ((l.map z).foldr (· ⊞₂ ·) 0) +
          dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map x).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
      _ ≤ l.length * (2 * e₀) + ((l.map f).sum + l.length * (2 * e₀)) := by
          refine add_le_add ?_ hDistFoldLe
          have hSubUnitMassOne : AuxiliaryTheory.mass2 (w.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact w.W.mass
          rw [Branch2.dist_centered_eq_abs_first_moment hSubUnitMassOne]
          exact hListSpec
      _ ≤ (l.map f).sum + 20 * N * e₀ := by nlinarith
  · have hSqrtEq : √(8 * S * K) = e₁ / N := by
      rw [hKDef, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', hNPos.ne']]
      exact Real.sqrt_sq (div_pos he₁ hNPos).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have hLengthBoundLe : (l.length : ℝ) * ((Fintype.card w.D : ℝ) * H / (K * ω.Λ)) ≤ e₁ := by
      have hKLambdaPos : 0 < K * ω.Λ := mul_pos hK ω.lambda_pos2
      refine le_trans (mul_le_mul_of_nonneg_right hcard
        (div_nonneg (mul_nonneg (by linarith) hHNonneg) hKLambdaPos.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ hKLambdaPos, hKDef,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ hDenomPos]
      have : (N : ℝ) * ((Fintype.card w.D : ℝ) * H) * (8 * S * N ^ 2) =
          (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * H) := by ring
      rw [this]
      linarith
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hTailSpec hLengthBoundLe fun P _ hP => ?_
    have h1 : dist (w.reduce2 P ((l.map x).foldr (· ⊞₂ ·) 0)) (w.reduce2 P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤
        (l.map f).sum + l.length * (2 * e₀) := by
      refine (w.local_map_dist_le P _ _).trans ?_
      rw [dist_comm]
      exact hDistFoldLe
    have h3 : dist ((l.map fun i => w.reduce2 P (z i)).foldr (· ⊞₂ ·) 0)
        ((l.map fun i => w.reduce2 P (x i)).foldr (· ⊞₂ ·) 0) ≤ (l.map f).sum + l.length * (2 * e₀) :=
      dist_foldr_box_sum_le_sum_add_length_mul (fun i => w.reduce2 P (z i)) (fun i => w.reduce2 P (x i)) f (2 * e₀) l
        fun i hi => (w.local_map_dist_le P _ _).trans (hz i hi).2.2.2.2
    have h4 : (l.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (l.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ hNPos).le
        _ = e₁ := by field_simp
    rw [hSqrtEq] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.reduce2 P ((l.map z).foldr (· ⊞₂ ·) 0))
          ((l.map fun i => w.reduce2 P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ ((l.map f).sum + l.length * (2 * e₀)) + l.length * (e₁ / N) +
          ((l.map f).sum + l.length * (2 * e₀)) := add_le_add (add_le_add h1 hP) h3
      _ ≤ 2 * (l.map f).sum + 20 * N * e₀ + e₁ := by nlinarith

end ZeroEstimates.Field.Quantitative2.Foundations
