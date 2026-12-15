/- Reading edition
Combines Abel summation with frame combination laws to show translation matrices are
frames, and computes Gram pairings, polarity, nonnegativity, and stabilizer invariance of
translated frame combinations.
-/

module

public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.F.FrameCombinationDependsOnResidue
public import P.Zeta.F.FrameGramAndAbelSummation
public import P.Zeta.D.DoubledBlockFrameReduction
public import P.Zeta.N.NegativeDirectionGramLowerBound
public import P.Zeta.P.PrincipalUnitDiagonalReduction
public import P.ZeroEstimates.S.StepProfileWeightsAndBlockInner
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ZetaTheory.ProjectiveLineShells.TranslatedFrameProperties

theorem sum_range_ite_sub_succ (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, sum_range_ite_sub_succ f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem left_independent_input_proof {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ((min j k : ℕ) : ℝ) + 1 = ∑ i ∈ Finset.range n, if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0 := by
  have e : ∀ i, (if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0) = if i ≤ min j k then 1 else 0 := by
    intro i
    by_cases h1 : i ≤ j <;> by_cases h2 : i ≤ k <;> simp [h1, h2, le_min_iff]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ≤ min j k) = Finset.range (min j k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]
  push_cast
  ring

theorem abel (n : ℕ) (f g : ℕ → ℝ) (hFLe6 : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [left_independent_input_proof (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if i ≤ j then f j - f (j + 1) else 0) *
        (∑ k ∈ Finset.range n, if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i ∈ Finset.range n, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_range.1 hi).le
        rw [sum_range_ite_sub_succ f i n hi', sum_range_ite_sub_succ g i n hi', hFLe6, hgn, sub_zero, sub_zero]

theorem fin_double_sum_abel (n : ℕ) (f g : ℕ → ℝ) (hFLe6 : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g hFLe6 hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end ZetaTheory.ProjectiveLineShells.TranslatedFrameProperties

namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : WittMatrixFiltrationFamily W (m + 1)} {Z : Fin (r + 1) → SampleDomain → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem TranslatedFrameProperties.translation_is_frame (r : ℕ) (x : WittRing2 p) : HasIndependentResidueRows (pascalShiftMatrix r x) :=
  ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4 (by rw [det_binomial_matrix]; exact isUnit_one)

theorem frame_comb_depends_on_coeff_zero (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (hic : isInterlaced p (windowProfileFamily2 c U)) (hDataZ : Uniform2 fun ω α => Z α ω) {x x' : WittRing2 p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c) = ξ Z (pascalShiftMatrix r x') (shiftIncrement (m + 1) c) :=
  WittCoeffZeroInvariance.frame_comb_depends_on_coeff_zero S hU hUI ok hξ hc hic hDataZ hx

theorem gram_translated_eq_reversed_pairing (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (hfc : isModuliDominated p (windowProfileFamily2 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsTruncatedAntitone (m + 1) y) (hfy : isModuliDominated p (windowProfileFamily2 y U))
    (hDataZ : Uniform2 fun ω α => Z α ω) {x : WittRing2 p} {v : ℤ} (hxv : IsUnit (x - (v : WittRing2 p))) :
    pairing2 (finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => Z α ω) v) (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) =
      tableGramRev p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) :=
  AbelSummation.gram_translated_eq_reversed_pairing S hU hUI ok hξ hc hfc hy hfy hDataZ hxv

theorem gram_translated_frame_comb (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : IsTruncatedAntitone (m + 1) c') (hDataZ : Uniform2 fun ω α => Z α ω)
    (x : WittRing2 p) :
    pairing2 (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c')) =
      tableGram p (m + 1) (windowProfileFamily2 c U) (windowProfileFamily2 c' U) := by
  rw [hξ.2.gram Z (pascalShiftMatrix r x) _ _ hDataZ (TranslatedFrameProperties.translation_is_frame r x), Fintype.sum_prod_type]
  unfold tableGram
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (shiftIncrement (m + 1) c (α, j) : ℝ) *
      EffectiveMixedShimuraModelForm.blockMinGram (Fin (r + 1)) (m + 1) (logInner p (indicatorWeight U) (indicatorWeight U)) (α, j) (β, k) * (shiftIncrement (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (shiftIncrement (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * logInner p (indicatorWeight U) (indicatorWeight U)) * (shiftIncrement (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [EffectiveMixedShimuraModelForm.blockMinGram, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [EffectiveMixedShimuraModelForm.blockMinGram, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), IsTruncatedAntitone (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (shiftIncrement (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * logInner p (indicatorWeight U) (indicatorWeight U)) * (shiftIncrement (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        logInner p (indicatorWeight U) (indicatorWeight U) := by
    intro j k
    simp only [shiftIncrement]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [TranslatedFrameProperties.fin_double_sum_abel (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [ZeroEstimates.Cone.blockMinGram, windowProfileFamily2, ZeroEstimates.Cone.Interp3.cutOut_smul, ZeroEstimates.Cone.Interp3.cutOut_rampIndicator hUI,
    ZeroEstimates.Cone.Interp3.logInner_smul_smul]
  rw [Finset.sum_mul]

theorem translated_frame_comb_polar (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (x : WittRing2 p) :
    EquivariantPolarFamily fun E : SampleDomain → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (pascalShiftMatrix r x) (shiftIncrement (m + 1) c) :=
  (DoubledBlockFrames.translated_frame_comb_polar_and_le S hU hUI ok hξ hc x).1

theorem gram_nonneg_of_fixed (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (hDataZ : Uniform2 fun ω α => Z α ω) (x : WittRing2 p) {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) :
    0 ≤ pairing2 (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) u := by
  have h := DoubledBlockFrames.translated_frame_comb_polar_and_le S hU hUI ok hξ hc x
  exact gram_nonneg_of_le_self h.1 h.2 hDataZ hu

theorem translated_fixed_by_stabilizer (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (hDataZ : Uniform2 fun ω α => Z α ω) (x : WittRing2 p) :
    Invariant2 (fun ω α => Z α ω) (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) := by
  intro g hg
  rw [hξ.2.hEquivariant Z (pascalShiftMatrix r x) _ g hDataZ (TranslatedFrameProperties.translation_is_frame r x)]
  have e : (fun α => rename2 g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem gram_neg_lower_bound (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (hDataZ : Uniform2 fun ω α => Z α ω) (x : WittRing2 p) (B : SignedDigitExpansion) :
    -hCellDim p (m + 1) (windowProfileFamily2 c U) ≤ pairing2 (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) (B.neg2 W) :=
  FrameNegGramBound.gram_neg_lower_bound S hU hUI ok hξ hc hDataZ x B

end ZetaTheory.ProjectiveLineShells
