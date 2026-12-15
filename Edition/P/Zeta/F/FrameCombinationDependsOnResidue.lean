/- Reading edition
Proves frame combinations at binomial matrices depend only on the zeroth Witt coefficient,
by p-power scaling of unipotent triangular matrices and an induction over transvections
preserving the combination.
-/

module

public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.P.PrincipalUnitDiagonalReduction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.WittCoeffZeroInvariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : WittMatrixFiltrationFamily W (m + 1)} {Z : Fin (r + 1) → SampleDomain → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem telescope_antitone_diff_sum {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, telescope_antitone_diff_sum hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem shift_increment_profile_eq (hc : IsTruncatedAntitone (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.level2 (fun j : Fin (m + 1) => shiftIncrement (m + 1) c (i, j)) l = c i l := by
  have h := telescope_antitone_diff_sum (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem exists_pos_indicator_in_window (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) : ∃ μ ∈ admissibleWindow p, 0 < indicatorWeight U μ := by
  by_contra hNonzero
  push_neg at hNonzero
  have h0 : indicatorWeight U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (hNonzero μ (hUI hμ)) (by positivity)
    · simp [indicatorWeight, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [logInner] at h

theorem step_level_relation (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hc : IsTruncatedAntitone (m + 1) c) (hic : isInterlaced p (windowProfileFamily2 c U))
    (i : Fin r) (k : ℕ) :
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.level2 (fun j : Fin (m + 1) => shiftIncrement (m + 1) c (i.castSucc, j)) (k + 1) ≤
      AuxiliaryTheory.EffectiveMixedShimuraModelForm.level2 (fun j : Fin (m + 1) => shiftIncrement (m + 1) c (i.succ, j)) k := by
  rw [shift_increment_profile_eq hc, shift_increment_profile_eq hc]
  obtain ⟨μ, hμ, hpos⟩ := exists_pos_indicator_in_window hUI ok
  have h := hic.2 i k μ hμ
  simp only [windowProfileFamily2, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

def pPowerScale (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p) :=
  Matrix.of fun i l => (p : WittRing2 p) ^ ((l : ℕ) - i) * M i l

omit [NeZero p] in
theorem transvection_block_triangular (i : Fin r) (y : WittRing2 p) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)).BlockTriangular id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [NeZero p] in
theorem p_power_scale_transvection_mul {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)} (hM : M.BlockTriangular id)
    (i : Fin r) (y : WittRing2 p) :
    pPowerScale (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : WittRing2 p) * y) * pPowerScale M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [pPowerScale, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [pPowerScale, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [NeZero p] in
theorem p_power_scale_one : pPowerScale (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [pPowerScale]
  · simp [pPowerScale, Matrix.one_apply_ne h]

omit [NeZero p] in
theorem p_power_scale_binomial (y : WittRing2 p) : pPowerScale (pascalShiftMatrix r y) = pascalShiftMatrix r ((p : WittRing2 p) * y) := by
  ext i l
  simp only [pPowerScale, pascalShiftMatrix, Matrix.of_apply]
  ring

omit [NeZero p] in
theorem transvection_mul_eq_update_row (a b : Fin (r + 1)) (t : WittRing2 p) (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) :
    transvection a b t * M = M.updateRow a (M a + t • M b) := by
  ext j l
  by_cases hj : j = a
  · subst hj
    simp [transvection_mul_apply_same, updateRow_self]
  · rw [transvection_mul_apply_of_ne (ha := hj), updateRow_ne hj]

omit [NeZero p] in
theorem is_frame_scaled_binomial {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)} (hu : M.BlockTriangular id)
    (hd : ∀ j, M j j = 1) (x : WittRing2 p) : HasIndependentResidueRows (pPowerScale M * pascalShiftMatrix r x) := by
  refine WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4 ?_
  have hs : (pPowerScale M).BlockTriangular id := fun j l h => by simp only [pPowerScale, Matrix.of_apply, hu h, mul_zero]
  rw [Matrix.det_mul, Matrix.det_of_upperTriangular hs, det_binomial_matrix]
  simp [pPowerScale, hd]

theorem scaled_invariance_step (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (hic : isInterlaced p (windowProfileFamily2 c U)) (hDataZ : Uniform2 fun ω α => Z α ω) (x : WittRing2 p)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) (i : Fin r) (y : WittRing2 p)
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (pPowerScale M * pascalShiftMatrix r x) (shiftIncrement (m + 1) c) = ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ξ Z (pPowerScale (transvection i.castSucc i.succ y * M) * pascalShiftMatrix r x) (shiftIncrement (m + 1) c) =
        ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c) := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(transvection_block_triangular i y).mul hu, fun j => ?_, ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have hNonzero : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
    have hw := is_frame_scaled_binomial hu hd x
    have hs := hξ.2.shearMatrix Z (pPowerScale M * pascalShiftMatrix r x) (shiftIncrement (m + 1) c) i.castSucc i.succ 1 y hNonzero hDataZ hw
      (fun k => step_level_relation hUI ok hc hic i k)
    rw [pow_one] at hs
    rw [p_power_scale_transvection_mul hu, Matrix.mul_assoc, transvection_mul_eq_update_row]
    exact hs.trans hm

theorem frame_comb_depends_on_coeff_zero (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (hic : isInterlaced p (windowProfileFamily2 c U)) (hDataZ : Uniform2 fun ω α => Z α ω) {x x' : WittRing2 p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c) = ξ Z (pascalShiftMatrix r x') (shiftIncrement (m + 1) c) := by
  obtain ⟨y, hy⟩ := WittCoordinates2.WittVectors.UnitRowScalingOfDiagonalBase.prime_dvd_of_coeff_zero_eq_zero2 (x := x' - x) (by
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      hx, sub_self])
  have hQ := pascalShiftMatrix_induction_transvection r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (pPowerScale M * pascalShiftMatrix r x) (shiftIncrement (m + 1) c) = ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c))
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j, by rw [p_power_scale_one, Matrix.one_mul]⟩
    (fun M i t hM => scaled_invariance_step S hUI ok hξ hc hic hDataZ x M i t hM) y
  have hx' : x' = (p : WittRing2 p) * y + x := by rw [← hy]; ring
  rw [hx', ← pascalShiftMatrix_mul, ← p_power_scale_binomial, hQ.2.2]

end ZetaTheory.ProjectiveLineShells.WittCoeffZeroInvariance
