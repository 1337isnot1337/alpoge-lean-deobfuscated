/- Reading edition
Establishes decreasing profile properties, interpolation Gram bounds, and mass identities,
identifies the full shifted supremum explicitly, and constructs measurable cutoffs for
successive shifts.
-/

module

public import P.Zeta.B.BoundedShiftInterpolationProfiles
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.Zeta.S.ShellPackageLowerBounds
import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.Zeta.T.ThreePointInterpolationGramLowerBound
public import P.Zeta.T.ThreePointInterpolationProperties
public import P.Zeta.F.FullProfileMassByReflection
public import P.Zeta.M.MeasurableCutoffForSuccessiveShifts

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsSaturated2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

theorem is_decreasing_profile_finset_sup {n : ℕ} (s : Finset ℕ) (g : ℕ → ℕ → ℝ → ℝ≥0) (hg : ∀ k ∈ s, ZeroEstimates.IsDecreasingProfile n (g k)) :
    ZeroEstimates.IsDecreasingProfile n (fun j μ => s.sup fun k => g k j μ) := by
  classical
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · have e : (fun μ => s.sup fun k => g k j μ) = s.sup (fun k => g k j) := by
      funext μ
      exact (Finset.sup_apply s (fun k => g k j) μ).symm
    show Measurable (fun μ => s.sup fun k => g k j μ)
    rw [e]
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [Finset.sup_empty]
      exact measurable_const
    · rw [← Finset.sup'_eq_sup hs]
      exact Finset.measurable_sup' hs fun k hk => (hg k hk).1 j
  · let B : ℕ → ℝ≥0 := fun k => if h : k ∈ s then (hg k h).2.1.choose else 0
    refine ⟨s.sup B, fun j μ => Finset.sup_le fun k hk => ?_⟩
    have hB : g k j μ ≤ B k := by
      simp only [B, dif_pos hk]
      exact (hg k hk).2.1.choose_spec j μ
    exact hB.trans (Finset.le_sup hk)
  · exact Finset.sup_mono_fun fun k hk => (hg k hk).2.2.1 j μ
  · show (fun μ => s.sup fun k => g k j μ) = 0
    funext μ
    refine le_antisymm (Finset.sup_le fun k hk => ?_) zero_le
    rw [(hg k hk).2.2.2 j hj]

theorem decreasingTable_levelTable (hf : AdmissibleBandProfile p n ϖ f) : IsDecreasingTable n (totalDegreeCutoffMonomialTable r m k f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if (i : ℕ) + j < t then ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · unfold totalDegreeCutoffMonomialTable
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold totalDegreeCutoffMonomialTable
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold totalDegreeCutoffMonomialTable
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem triangular_profile_interlacing : isInterlaced p (totalDegreeCutoffMonomialTable r m k f) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · unfold totalDegreeCutoffMonomialTable
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · unfold totalDegreeCutoffMonomialTable
    simp only [Fin.val_succ, Fin.coe_castSucc]
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact le_rfl

theorem decreasing_rows_shift {a : ProfileFamily m} (ha : IsDecreasingTable n a) : IsDecreasingTable n (shiftMonomialRows r k a) := by
  intro i
  by_cases h : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m
  · have e : shiftMonomialRows r k a i = a ⟨(i : ℕ) - k, by omega⟩ := by
      funext j μ
      simp only [shiftMonomialRows, dif_pos h]
    rw [e]
    exact ha _
  · have e : shiftMonomialRows r k a i = fun _ _ => 0 := by
      funext j μ
      simp only [shiftMonomialRows, dif_neg h]
    rw [e]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem decreasing_rows_shifted_sup (hf : AdmissibleBandProfile p n ϖ f) : IsDecreasingTable n (shiftedProfileSup r k f) := by
  intro i
  exact is_decreasing_profile_finset_sup (Finset.range (k + 1)) (fun k' => shiftMonomialRows r k' (totalDegreeCutoffMonomialTable r (r - k') k' f) i)
    fun k' _ => decreasing_rows_shift (decreasingTable_levelTable hf) i

theorem decreasing_rows_full_profile (hf : AdmissibleBandProfile p n ϖ f) : IsDecreasingTable n (columnCutoffMonomialTable r f) := by
  intro i
  refine ⟨fun j => ?_, ⟨((6 * r : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ =>
      if j < t then ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - t) : ℕ) : ℝ≥0) else 0)).comp
        hf.measurable
  · unfold columnCutoffMonomialTable
    split_ifs
    · exact_mod_cast (by omega)
    · exact zero_le
  · unfold columnCutoffMonomialTable
    split_ifs with h1 h2
    · exact_mod_cast (by omega)
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold columnCutoffMonomialTable
    rw [if_neg (by have := hf.le μ; omega)]
    rfl

theorem table_gram_le_interp_gram (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AdmissibleBandProfile p n ϖ f)
    (hMKLe : m + k = r) {Z : SampleDomain → Fin (m + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) :
    tableGram p n (totalDegreeCutoffMonomialTable r m k f) (totalDegreeCutoffMonomialTable r m k f) ≤ pairing2 (normalizedThreePointFibreInterp S n ϖ m k f Z) (finiteShellPoint S n (totalDegreeCutoffMonomialTable r m k f) Z 0) :=
  InterpolationGramLowerBound.table_gram_le_interp_gram S hW hp hn hϖ hf hMKLe hDataZ

theorem gram_interp_partition_eq_mass (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AdmissibleBandProfile p n ϖ f)
    {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) :
    pairing2 (normalizedThreePointFibreInterp S n ϖ r 0 f Z) (partitionValue W Z) = 5 * r * (r + 1) * ZeroEstimates.Cone.mass2 p n (indicator2 f) :=
  ThreePointInterpolation.gram_interp_partition_eq_mass S hW hp hn hϖ hf hDataZ

theorem three_point_interp_equivariant (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AdmissibleBandProfile p n ϖ f) :
    Eqv (normalizedThreePointFibreInterp S n ϖ m k f) :=
  ThreePointInterpolation.three_point_interp_equivariant S hW hp hn hϖ hf

theorem interp_approx_le_ten_mul_partition (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : AdmissibleBandProfile p n ϖ f) :
    ApproxLe 0 (normalizedThreePointFibreInterp S n ϖ r 0 f) fun Z => ((10 * r : ℕ) : ℝ≥0) • partitionValue W Z :=
  ThreePointInterpolation.interp_approx_le_ten_mul_partition S hW hp hn hϖ hf

theorem full_profile_mass_eq (hf : AdmissibleBandProfile p n ϖ f) : hCellDim p n (columnCutoffMonomialTable r f) = 5 * r * (r + 1) * ZeroEstimates.Cone.mass2 p n (indicator2 f) :=
  FullProfileMass.full_profile_mass_eq hf

theorem shifted_sup_eq_full_profile (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) : shiftedProfileSup r r f i j μ = columnCutoffMonomialTable r f i j μ := by
  have hi := i.isLt
  have key : ∀ k' ∈ Finset.range (r + 1), shiftMonomialRows r k' (totalDegreeCutoffMonomialTable r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0 := by
    intro k' hk'
    rw [Finset.mem_range] at hk'
    unfold shiftMonomialRows totalDegreeCutoffMonomialTable
    by_cases h1 : k' ≤ (i : ℕ)
    · rw [dif_pos ⟨h1, by omega⟩]
      simp only [h1, true_and, Fin.val_mk]
      split_ifs with h2
      · norm_cast
        omega
      · rfl
    · rw [dif_neg (by omega)]
      simp [h1]
  unfold shiftedProfileSup
  rw [Finset.sup_congr rfl key]
  by_cases hj : j < f μ
  · apply le_antisymm
    · apply Finset.sup_le
      intro k' _
      split_ifs with h
      · unfold columnCutoffMonomialTable
        rw [if_pos hj]
        exact_mod_cast (by omega)
      · exact zero_le
    · have hmem : (i : ℕ) + j + 1 - f μ ∈ Finset.range (r + 1) := by
        rw [Finset.mem_range]; omega
      refine le_trans ?_ (Finset.le_sup (f := fun k' => if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then
        ((5 * r - k' + (r - (i : ℕ) - j) : ℕ) : ℝ≥0) else 0) hmem)
      rw [if_pos ⟨by omega, by omega⟩]
      unfold columnCutoffMonomialTable
      rw [if_pos hj]
      exact_mod_cast (by omega)
  · unfold columnCutoffMonomialTable
    rw [if_neg hj]
    exact le_antisymm (Finset.sup_le fun k' _ => by rw [if_neg (by omega)]) zero_le

theorem exists_cutoff_shifted_sup_succ (hf : AdmissibleBandProfile p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ admissibleWindow p, shiftMonomialRows r (k + 1) (totalDegreeCutoffMonomialTable r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        shiftedProfileSup r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ admissibleWindow p, min (shiftedProfileSup r k f i j μ) (c i μ) ≤
        min (shiftMonomialRows r (k + 1) (totalDegreeCutoffMonomialTable r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) :=
  ShiftedProfileCutoff.exists_cutoff_shifted_sup_succ hf hk

end ZetaTheory.IsSaturated2
