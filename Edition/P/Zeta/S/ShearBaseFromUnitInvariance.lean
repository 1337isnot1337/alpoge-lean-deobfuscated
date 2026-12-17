/- Reading edition
Defines `wittShear2`, `intShear`, and `scaleWittRow`. Proves `shear_base_of_unit_row_scaling`,
of type `ShearBaseOfUnitRowScaling`: the shear equality `ξ E (wittShear2 α γ ((p : WittRing2 p)
^ i * χ)) a = ζ E a`, reached through `update_row_one_eq_witt_shear`. Assumed inputs:
`ControlledLimitLaws`, `IsFrameExtension ζ ξ`, `UnitRowScalingInvariance ξ`, `α ≠ γ`, `Uniform2`
for `E`, and the level-shift bound `∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a
(γ, j)) m`. The main step is `witt_shear_invariance_of_shifted_le`, proved by induction, using
shear additivity and invertibility, integer shears, row scaling, and `scaleTeichmullerColumn` as
a proof tool. Warning: `principal_congruence_subgroup_antitone` proves only that `level2` is
antitone in its index; no principal congruence subgroup appears. The section name
`OptionEquivalence` covers matrix lemmas; no option type or equivalence appears.
-/

module

public import P.Zeta.T.TransportConsequenceStatements
public import P.Zeta.T.TeichmullerExpansionProof
public import P.Auxiliary.M.ModularShearNondegeneracyAndCombInvariance
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities
public import P.PrimeCoordinates.P.ProjectiveInterpolationClosedCones

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace ShearBaseOfUnitRowScaling

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section OptionEquivalence
variable [Fact p.Prime]

def wittShear2 (α γ : σ) (y : WittRing2 p) : Matrix σ σ (WittRing2 p) := 1 + Matrix.single α γ y

theorem witt_shear_mul_witt_shear [Fintype σ] {α γ : σ} (hNonzero : α ≠ γ) (x y : WittRing2 p) : wittShear2 α γ x * wittShear2 α γ y = wittShear2 α γ (x + y) := by
  simp only [wittShear2, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hNonzero.symm, add_zero,
    Matrix.single_add]
  abel

theorem is_unit_witt_shear [Fintype σ] {α γ : σ} (hNonzero : α ≠ γ) (y : WittRing2 p) : IsUnit (wittShear2 α γ y) :=
  IsUnit.of_mul_eq_one (wittShear2 α γ (-y)) (by rw [witt_shear_mul_witt_shear hNonzero, add_neg_cancel, wittShear2, Matrix.single_zero, add_zero])

theorem is_frame_of_is_unit [Fintype σ] {w : Matrix σ σ (WittRing2 p)} (h : IsUnit w) : HasIndependentResidueRows w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold HasIndependentResidueRows
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem update_row_one_eq_witt_shear {α γ : σ} (hNonzero : α ≠ γ) (y : WittRing2 p) :
    (1 : Matrix σ σ (WittRing2 p)).updateRow α (Pi.single α (1 : WittRing2 p) + y • (Pi.single γ (1 : WittRing2 p) : σ → WittRing2 p)) =
      wittShear2 α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [wittShear2, Matrix.updateRow_apply, hNonzero.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [wittShear2, Matrix.updateRow_apply, hc, Matrix.one_apply_ne hNonzero]
      · simp [wittShear2, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [wittShear2, Matrix.updateRow_apply, hr, Ne.symm hr]


def intShear (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem map_int_shear_eq_witt_shear (α γ : σ) (c : ℤ) :
    (intShear α γ c).map (Int.cast : ℤ → WittRing2 p) = wittShear2 α γ (c : WittRing2 p) := by
  refine Matrix.ext fun r c => ?_
  simp only [intShear, wittShear2, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem int_shear_pow_action_eq_update [Fintype σ] {n : ℕ} (E : σ → SampleDomain → ZMod (p ^ n)) {α γ : σ} (hNonzero : α ≠ γ) (c : ℕ) :
    (fun β ω => ∑ δ, ((intShear α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [intShear, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [intShear, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem principal_congruence_subgroup_antitone {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : level2 b l' ≤ level2 b l := by
  unfold level2
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def scaleWittRow (γ : σ) (s : WittRing2 p) (w : Matrix σ σ (WittRing2 p)) : Matrix σ σ (WittRing2 p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem is_unit_scale_witt_row [Fintype σ] (γ : σ) {s : WittRing2 p} (hs : IsUnit s) {w : Matrix σ σ (WittRing2 p)} (hw : IsUnit w) :
    IsUnit (scaleWittRow γ s w) := by
  have e : scaleWittRow γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [scaleWittRow, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem scale_column_scale_inv_row_witt_shear {α γ : σ} (hNonzero : α ≠ γ) (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ) (z : WittRing2 p) :
    scaleTeichmullerColumn γ t (scaleWittRow γ (WittVector.teichmuller p ((t⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p)) (wittShear2 α γ z)) =
      wittShear2 α γ (z * WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p)) := by
  have ht : WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p) * WittVector.teichmuller p ((t⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [scaleTeichmullerColumn, scaleWittRow, wittShear2, Matrix.of_apply, Matrix.add_apply, Matrix.single_apply, ite_true, hNonzero,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases hREqAlpha : r = α
      · subst hREqAlpha; simp [scaleTeichmullerColumn, scaleWittRow, wittShear2, Matrix.single_apply, hr, mul_comm]
      · simp [scaleTeichmullerColumn, scaleWittRow, wittShear2, Matrix.single_apply, hr, Ne.symm hREqAlpha, Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [scaleTeichmullerColumn, scaleWittRow, wittShear2, Matrix.single_apply, hc, Ne.symm hc, Matrix.one_apply_ne (Ne.symm hc)]
    · simp [scaleTeichmullerColumn, scaleWittRow, wittShear2, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem scale_witt_column_one_eq_scale_witt_row (γ : σ) (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ) :
    scaleTeichmullerColumn γ t (1 : Matrix σ σ (WittRing2 p)) = scaleWittRow γ (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [scaleTeichmullerColumn, scaleWittRow]
    · simp [scaleTeichmullerColumn, scaleWittRow, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [scaleTeichmullerColumn, scaleWittRow, hc]
    · simp [scaleTeichmullerColumn, scaleWittRow, hc, Matrix.one_apply_ne hr]

end OptionEquivalence

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {ξ : WittMatrixFiltrationFamily W n}

theorem frame_combination_scale_witt_row (hU : UnitRowScalingInvariance ξ) (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ) {s : WittRing2 p}
    (hs : IsUnit s) {w : Matrix σ σ (WittRing2 p)} (hE : Uniform2 fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (scaleWittRow γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (is_frame_of_is_unit hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem witt_shear_invariance_of_shifted_le (lim : ControlledLimitLaws) (hξ : IsFrameExtension ζ ξ) (hU : UnitRowScalingInvariance ξ) (a : σ × Fin n → ℝ≥0) {α γ : σ}
    (hNonzero : α ≠ γ) (i : ℕ) (hAlphaLevelShiftLe : ∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → SampleDomain → ZMod (p ^ n)) (χ : WittRing2 p), (Uniform2 fun ω β => E β ω) →
      ξ E (wittShear2 α γ ((p : WittRing2 p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (is_frame_of_is_unit (is_unit_witt_shear hNonzero _)) ?_, hξ.base E a hE]
    intro r c
    have e : wittShear2 α γ ((p : WittRing2 p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (WittRing2 p)) r c =
        Matrix.single α γ ((p : WittRing2 p) ^ (i + j) * χ) r c := by
      simp [wittShear2]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := exists_teichmuller_expansion_mod_pow p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : WittRing2 p) ^ (i + j) * χ = (p : WittRing2 p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (PrimeCoordinates.PrimeFieldClosure p)ˣ := Units.mk0 (t 0) h0
    set s : WittRing2 p := WittVector.teichmuller p ((u⁻¹ : (PrimeCoordinates.PrimeFieldClosure p)ˣ) : PrimeCoordinates.PrimeFieldClosure p)
    have hTeichmullerMulEqOne : WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hTeichmullerMulEqOne)
    set z : WittRing2 p := (p : WittRing2 p) ^ (i + j) + (p : WittRing2 p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : PrimeCoordinates.PrimeFieldClosure p) = (p : WittRing2 p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := hTeichmullerMulEqOne
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : WittRing2 p) ^ (i + (j + 1)) * χ') * hts'
    have hF := int_shear_pow_action_eq_update (p := p) E hNonzero (i + j)
    have hTransformedUniform : Uniform2 fun ω β => ∑ δ, ((intShear α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((intShear α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω := fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert ElementaryShear.nondegenerate_update_unimodular hE hNonzero isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have hShiftedAlphaLeGamma : ∀ m, level2 (fun l => a (α, l)) (m + (i + j)) ≤ level2 (fun l => a (γ, l)) m := fun m =>
      (principal_congruence_subgroup_antitone _ (by omega)).trans (hAlphaLevelShiftLe m)
    have hmid : ξ E (wittShear2 α γ z) a = ζ E a := by
      have e : wittShear2 α γ z = wittShear2 α γ ((p : WittRing2 p) ^ (i + (j + 1)) * (χ' * s)) *
          (intShear α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → WittRing2 p) := by
        have hz' : (p : WittRing2 p) ^ (i + (j + 1)) * (χ' * s) + (((p : ℤ) ^ (i + j) : ℤ) : WittRing2 p) = z := by
          simp only [z]; push_cast; ring
        rw [map_int_shear_eq_witt_shear, witt_shear_mul_witt_shear hNonzero, hz']
      rw [e, ← hξ.pull E _ _ a hE hTransformedUniform (is_frame_of_is_unit (is_unit_witt_shear hNonzero _)),
        ih (j + 1) (by omega) _ (χ' * s) hTransformedUniform, hF, hξ.shearMatrix E a α γ (i + j) 1 hNonzero hE hShiftedAlphaLeGamma]
    obtain ⟨N, -, hN⟩ := hξ.limit_spec E γ hE
    have hA := hN (scaleWittRow γ s (wittShear2 α γ z)) a u (is_frame_of_is_unit (is_unit_scale_witt_row γ hs (is_unit_witt_shear hNonzero z)))
    beta_reduce at hA
    rw [scale_column_scale_inv_row_witt_shear hNonzero, hz, frame_combination_scale_witt_row hU E a γ hs hE (is_unit_witt_shear hNonzero z), hmid] at hA
    have hB := hN (1 : Matrix σ σ (WittRing2 p)) a u (is_frame_of_is_unit isUnit_one)
    beta_reduce at hB
    rw [scale_witt_column_one_eq_scale_witt_row, frame_combination_scale_witt_row hU E a γ (IsUnit.of_mul_eq_one _ hTeichmullerMulEqOne) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end ShearBaseOfUnitRowScaling

open ShearBaseOfUnitRowScaling in
theorem shear_base_of_unit_row_scaling : ShearBaseOfUnitRowScaling := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ hNonzero hE hAlphaLevelShiftLe
  rw [update_row_one_eq_witt_shear hNonzero]
  simpa using witt_shear_invariance_of_shifted_le lim hξ hU a hNonzero i hAlphaLevelShiftLe n 0 (by omega) E χ hE


end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
