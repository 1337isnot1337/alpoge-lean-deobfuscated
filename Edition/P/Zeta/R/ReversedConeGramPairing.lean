/- Reading edition
Proves gram_reversed_eq_of_dominated. For an open window U inside admissibleWindow p
with withinBounds p (indicatorWeight U) lam, a lawful combination ξ
(IsLawfulSchemeCombination), truncated antitone profiles c and y whose window
profiles are moduli dominated (isModuliDominated), and Uniform2 data Z, the pairing2
of infinityShellPoint for y with ξ at pascalShiftMatrix r x and shiftIncrement
(m + 1) c equals tableGramRev of the two window profiles. The proof rewrites the
shell point using the reversed profile y ∘ Fin.rev and uses transvections to remove
the pascal shift.
-/

module
public import P.Zeta.T.TranslatedFrameCombProperties
public import P.Zeta.S.ScaledConeTelescoping
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.Zeta.P.PrincipalUnitDiagonalReduction
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ReversedGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : WittMatrixFiltrationFamily W (m + 1)} {Z : Fin (r + 1) → SampleDomain → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem transvection_mul_eq_update_row2 {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (s : R) (w : Matrix ι ι R) :
    transvection a b s * w = w.updateRow a (w a + s • w b) := by
  ext k l
  by_cases hk : k = a
  · subst hk
    simp [Matrix.updateRow_self, Matrix.transvection_mul_apply_same]
  · rw [Matrix.updateRow_ne hk]
    exact Matrix.transvection_mul_apply_of_ne (i := a) (j := b) k l hk s w

private theorem tail_sum_shift_increment {n : ℕ} {d : Fin (r + 1) → ℕ → ℝ≥0} (hd : IsTruncatedAntitone n d) (i : Fin (r + 1)) (j : ℕ) :
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.level2 (fun k : Fin n => shiftIncrement n d (i, k)) j = d i j := by
  rw [← sum_shiftIncrement_tail hd i j, Finset.sum_filter]
  rfl

private theorem frame_comb_one_eq_translation (hξ : IsLawfulSchemeCombination S U lam m ξ) {d : Fin (r + 1) → ℕ → ℝ≥0}
    (hd : IsTruncatedAntitone (m + 1) d) (hrd : ∀ (i : Fin r) (j : ℕ), d i.castSucc j ≤ d i.succ j)
    (hDataZ : Uniform2 fun ω α => Z α ω) (x : WittRing2 p) :
    ξ Z 1 (shiftIncrement (m + 1) d) = ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) d) := by
  have hQ := pascalShiftMatrix_induction_transvection r
    (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p) =>
      IsUnit M.det → ξ Z (M * pascalShiftMatrix r x) (shiftIncrement (m + 1) d) = ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) d))
    (fun _ => by rw [Matrix.one_mul])
    (fun M i s ih hDetMulUnit => by
      have hCastSuccNeSucc : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
      have hDetUnit : IsUnit M.det := by
        rwa [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hCastSuccNeSucc, one_mul] at hDetMulUnit
      have hfr : HasIndependentResidueRows (M * pascalShiftMatrix r x) :=
        ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4
          (by rw [Matrix.det_mul, det_binomial_matrix, mul_one]; exact hDetUnit)
      have hs := hξ.2.shearMatrix Z (M * pascalShiftMatrix r x) (shiftIncrement (m + 1) d) i.castSucc i.succ 0 s hCastSuccNeSucc hDataZ hfr
        (fun j => by rw [Nat.add_zero, tail_sum_shift_increment hd, tail_sum_shift_increment hd]; exact hrd i j)
      rw [pow_zero, one_mul] at hs
      rw [Matrix.mul_assoc, transvection_mul_eq_update_row2]
      exact hs.trans (ih hDetUnit)) (-x)
  have h := hQ (by rw [det_binomial_matrix]; exact isUnit_one)
  rw [pascalShiftMatrix_mul, neg_add_cancel, pascalShiftMatrix_zero] at h
  exact h

private theorem gram_reversed_eq_of_increasing (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hξ : IsLawfulSchemeCombination S U lam m ξ) (hc : IsTruncatedAntitone (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : IsTruncatedAntitone (m + 1) y) (hyf : ∀ (i : Fin r) (j : ℕ), y i.succ j ≤ y i.castSucc j)
    (hDataZ : Uniform2 fun ω α => Z α ω) (x : WittRing2 p) :
    pairing2 (infinityShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => Z α ω)) (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) =
      tableGramRev p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) := by
  classical
  have hyr : IsTruncatedAntitone (m + 1) (y ∘ Fin.rev) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have hRevMono : ∀ (i : Fin r) (j : ℕ), (y ∘ Fin.rev) i.castSucc j ≤ (y ∘ Fin.rev) i.succ j := by
    intro i j
    simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    exact hyf (Fin.rev i) j
  have hXiRevEq : infinityShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => Z α ω) = ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) (y ∘ Fin.rev)) := by
    change ZeroEstimates.Cone.coneSum2 S (m + 1) (windowProfileFamily2 (y ∘ Fin.rev) U) (fun ω α => Z α ω) = _
    rw [cone_scaled_eq_lifting S hyr hU hUI hDataZ, ← hξ.2.base Z _ hDataZ]
    exact frame_comb_one_eq_translation S hξ hyr hRevMono hDataZ x
  rw [hXiRevEq, gram_translated_frame_comb S hU hUI ok hξ hyr hc hDataZ x]
  unfold tableGramRev tableGram
  have h := Equiv.sum_comp Fin.revPerm fun i => ZeroEstimates.Cone.blockMinGram p (m + 1) (windowProfileFamily2 y U i) (windowProfileFamily2 c U (Fin.rev i))
  simp only [Fin.revPerm_apply, Fin.rev_rev] at h
  exact h

theorem gram_reversed_eq_of_dominated (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hξ : IsLawfulSchemeCombination S U lam m ξ) (hc : IsTruncatedAntitone (m + 1) c) (hfc : isModuliDominated p (windowProfileFamily2 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : IsTruncatedAntitone (m + 1) y) (hfy : isModuliDominated p (windowProfileFamily2 y U)) (hDataZ : Uniform2 fun ω α => Z α ω) (x : WittRing2 p) :
    pairing2 (infinityShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => Z α ω)) (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) =
      tableGramRev p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) := by
  by_cases hg : ∃ μ ∈ admissibleWindow p, AuxiliaryTheory.CoordinateModels.indicatorWeight U μ ≠ 0
  · obtain ⟨μ, hμ, hMuProp⟩ := hg
    refine gram_reversed_eq_of_increasing S hU hUI ok hξ hc hy (fun i j => ?_) hDataZ x
    have h := hfy i j μ hμ
    simp only [windowProfileFamily2, Pi.smul_apply, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h (pos_iff_ne_zero.2 hMuProp)
  · push_neg at hg
    have hUEqZero : AuxiliaryTheory.CoordinateModels.indicatorWeight U = 0 := by
      funext μ
      by_cases hμU : μ ∈ U
      · exact hg μ (hUI hμU)
      · simp [AuxiliaryTheory.CoordinateModels.indicatorWeight, Set.indicator_of_notMem hμU]
    have hy0 : windowProfileFamily2 y U = windowProfileFamily2 (0 : Fin (r + 1) → ℕ → ℝ≥0) U := by
      funext i j
      simp [windowProfileFamily2, hUEqZero]
    rw [hy0]
    exact gram_reversed_eq_of_increasing S hU hUI ok hξ hc ⟨fun _ _ _ _ => le_rfl, fun _ _ _ => rfl⟩
      (fun _ _ => le_rfl) hDataZ x

end ZetaTheory.ProjectiveLineShells.ReversedGram
