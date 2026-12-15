/- Reading edition
Builds block upper triangular frames on a doubled index set from a unit determinant matrix
and shows frame combinations are invariant under row insertion and reduce to smaller
frames.
-/

module

public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.Zeta.R.RenamingAndFrameCombinations
public import P.Zeta.P.PrincipalUnitDiagonalReduction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.DoubledBlockFrames
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction

section Blocks
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {ζ : AuxiliaryTheory.EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {ξ : WittMatrixFiltrationFamily W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

def leftComponent (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun α => a (α, q.2)) (fun _ => 0) q.1

def extendByZeroRight (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun _ => 0) (fun α => a (α, q.2)) q.1

def wt (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun α => a (α, q.2)) (fun α => a (α, q.2)) q.1

theorem left_add_right_grading_eq_weight (a : ι × Fin n → ℝ≥0) : leftComponent a + extendByZeroRight a = wt a := by
  funext ⟨i, j⟩
  cases i <;> simp [leftComponent, extendByZeroRight, wt]

def upperBlockMatrix3 (w : Matrix ι ι (WittRing2 p)) (s : Finset ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) (WittRing2 p) :=
  Matrix.fromBlocks w (Matrix.of fun α β => if α ∈ s then w α β else 0) 0 w

theorem upper_block_is_frame {w : Matrix ι ι (WittRing2 p)} (hw : IsUnit w.det) (s : Finset ι) : HasIndependentResidueRows (upperBlockMatrix3 w s) :=
  ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4
    (by rw [upperBlockMatrix3, Matrix.det_fromBlocks_zero₂₁]; exact hw.mul hw)

theorem upper_block_insert_eq_update_row (w : Matrix ι ι (WittRing2 p)) {s : Finset ι} {α : ι} (hα : α ∉ s) :
    upperBlockMatrix3 w (insert α s) = (upperBlockMatrix3 w s).updateRow (Sum.inl α)
      (upperBlockMatrix3 w s (Sum.inl α) + ((p : WittRing2 p) ^ 0 * 1) • upperBlockMatrix3 w s (Sum.inr α)) := by
  ext (i | i) (j | j) <;>
    simp only [upperBlockMatrix3, Matrix.updateRow_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Finset.mem_insert, Matrix.zero_apply, Sum.inl.injEq, reduceCtorEq, if_false, pow_zero,
      one_mul, mul_zero, add_zero, zero_add] <;>
    split_ifs <;> simp_all

theorem frame_comb_upper_block_eq_empty (hξ : IsCompatibleWittMatrixExtension ζ ξ κ) {w : Matrix ι ι (WittRing2 p)} (hw : IsUnit w.det)
    (Z : ι ⊕ ι → SampleDomain → ZMod (p ^ n)) (hDataZ : Uniform2 fun ω α => Z α ω) (a : ι × Fin n → ℝ≥0) (s : Finset ι) :
    ξ Z (upperBlockMatrix3 w s) (wt a) = ξ Z (upperBlockMatrix3 w ∅) (wt a) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert α₀ s₀ hα ih =>
    rw [upper_block_insert_eq_update_row w hα, hξ.shearMatrix Z (upperBlockMatrix3 w s₀) (wt a) (Sum.inl α₀) (Sum.inr α₀) 0 1 Sum.inl_ne_inr hDataZ
      (upper_block_is_frame hw s₀) (fun k => le_of_eq rfl), ih]

theorem frame_comb_reduce_submatrix (hξ : IsCompatibleWittMatrixExtension ζ ξ κ) {w : Matrix ι ι (WittRing2 p)} (hw : IsUnit w.det)
    {M : Matrix (ι ⊕ ι) (ι ⊕ ι) (WittRing2 p)} (hM : HasIndependentResidueRows M) (e : ι ↪ ι ⊕ ι) (L : Matrix ι (ι ⊕ ι) ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → WittRing2 p))
    (Z : ι ⊕ ι → SampleDomain → ZMod (p ^ n)) (hDataZ : Uniform2 fun ω α => Z α ω) (Y : ι → SampleDomain → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (hYNondeg3 : Uniform2 fun ω α => Y α ω)
    (b : (ι ⊕ ι) × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (hNonneg6 : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have hw' : HasIndependentResidueRows w := ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4 hw
  have hLinearSumNondegenerate : Uniform2 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact hYNondeg3
  have hPull := hξ.pull Z L w a hDataZ hLinearSumNondegenerate hw'
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at hPull
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b hDataZ hM hNonneg6, hML, hb, hPull]

theorem frame_comb_le_refl (hξ : IsCompatibleWittMatrixExtension ζ ξ κ) {w : Matrix ι ι (WittRing2 p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Le (fun E : SampleDomain → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a)
      (fun E : SampleDomain → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := by
  intro E E' hJointNondegenerate
  show ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a =
    ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
  set Z : ι ⊕ ι → SampleDomain → ZMod (p ^ n) := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α) with blockMatrix
  have hDataZ : Uniform2 fun ω α => Z α ω := by
    have h := Locality.nondegenerate_comp_equiv hJointNondegenerate (Equiv.sumArrowEquivProdArrow ι ι (ZMod (p ^ n))).symm
    convert h using 1
    funext ω β
    cases β <;> rfl
  have hE : Uniform2 fun ω α => E ω α := Locality.nondegenerate_fst_of_pair hJointNondegenerate
  have hRightNondegenerate : Uniform2 fun ω α => E' ω α := Locality.nondegenerate_snd_of_pair hJointNondegenerate
  have hS : Uniform2 fun ω α => E ω α + E' ω α := by
    have h := Uniform2.comp hJointNondegenerate (uniform_fibers_surjective_add_hom (AddMonoidHom.fst (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n)) +
      AddMonoidHom.snd (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n))) fun y => ⟨(y, 0), by simp⟩)
    convert h using 1
    funext ω α
    simp
  have hZeroOutsideInl : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ ι ⊕ ι) → leftComponent a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · exact absurd ⟨i, rfl⟩ h
    · rfl
  have hr0 : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inr, Sum.inr_injective⟩ : ι ↪ ι ⊕ ι) → extendByZeroRight a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · rfl
    · exact absurd ⟨i, rfl⟩ h
  have h1 : ξ Z (upperBlockMatrix3 w Finset.univ) (leftComponent a) = ξ (fun α ω => E ω α + E' ω α) w a :=
    frame_comb_reduce_submatrix hξ hw (upper_block_is_frame hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 1)
      (by ext α (β | β) <;> simp [upperBlockMatrix3, Matrix.mul_apply, Matrix.one_apply])
      Z hDataZ _ (fun α ω => by simp [Fintype.sum_sum_type, blockMatrix, Matrix.one_apply]) hS (leftComponent a) a hZeroOutsideInl fun q => rfl
  have h2 : ξ Z (upperBlockMatrix3 w Finset.univ) (extendByZeroRight a) = ξ (fun α ω => E' ω α) w a :=
    frame_comb_reduce_submatrix hξ hw (upper_block_is_frame hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [upperBlockMatrix3, Matrix.mul_apply, Matrix.one_apply])
      Z hDataZ _ (fun α ω => by simp [Fintype.sum_sum_type, blockMatrix, Matrix.one_apply]) hRightNondegenerate (extendByZeroRight a) a hr0 fun q => rfl
  have h3 : ξ Z (upperBlockMatrix3 w ∅) (leftComponent a) = ξ (fun α ω => E ω α) w a :=
    frame_comb_reduce_submatrix hξ hw (upper_block_is_frame hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 0)
      (by ext α (β | β) <;> simp [upperBlockMatrix3, Matrix.mul_apply, Matrix.one_apply])
      Z hDataZ _ (fun α ω => by simp [Fintype.sum_sum_type, blockMatrix, Matrix.one_apply]) hE (leftComponent a) a hZeroOutsideInl fun q => rfl
  have h4 : ξ Z (upperBlockMatrix3 w ∅) (extendByZeroRight a) = ξ (fun α ω => E' ω α) w a :=
    frame_comb_reduce_submatrix hξ hw (upper_block_is_frame hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [upperBlockMatrix3, Matrix.mul_apply, Matrix.one_apply])
      Z hDataZ _ (fun α ω => by simp [Fintype.sum_sum_type, blockMatrix, Matrix.one_apply]) hRightNondegenerate (extendByZeroRight a) a hr0 fun q => rfl
  calc ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
      = ξ Z (upperBlockMatrix3 w Finset.univ) (leftComponent a) ⊞₂ ξ Z (upperBlockMatrix3 w Finset.univ) (extendByZeroRight a) := by rw [h1, h2]
    _ = ξ Z (upperBlockMatrix3 w Finset.univ) (wt a) := by
      rw [← hξ.add Z _ _ _ hDataZ (upper_block_is_frame hw _), left_add_right_grading_eq_weight]
    _ = ξ Z (upperBlockMatrix3 w ∅) (wt a) := frame_comb_upper_block_eq_empty hξ hw Z hDataZ a _
    _ = ξ Z (upperBlockMatrix3 w ∅) (leftComponent a) ⊞₂ ξ Z (upperBlockMatrix3 w ∅) (extendByZeroRight a) := by
      rw [← left_add_right_grading_eq_weight, hξ.add Z _ _ _ hDataZ (upper_block_is_frame hw _)]
    _ = ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a := by rw [h3, h4]

theorem frame_comb_eqv (hξ : IsCompatibleWittMatrixExtension ζ ξ κ) {w : Matrix ι ι (WittRing2 p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Eqv (fun E : SampleDomain → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := fun g E hE =>
  hξ.hEquivariant (fun α ω => E ω α) w a g hE
    (ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4 hw)

end Blocks

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : WittMatrixFiltrationFamily W (m + 1)} {Z : Fin (r + 1) → SampleDomain → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem translated_frame_comb_polar_and_le (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (x : WittRing2 p) :
    EquivariantPolarFamily (fun E : SampleDomain → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) ∧
      Le (fun E : SampleDomain → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (pascalShiftMatrix r x) (shiftIncrement (m + 1) c))
        (fun E : SampleDomain → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) := by
  have hw : IsUnit (pascalShiftMatrix (R := WittRing2 p) r x).det := by rw [det_binomial_matrix]; exact isUnit_one
  exact ⟨⟨frame_comb_eqv hξ.2 hw _, fun E hE => FrameCombinationRenaming2.frameCombination_inFixedPolar hξ.2 hw _ hE⟩, frame_comb_le_refl hξ.2 hw _⟩

end ZetaTheory.ProjectiveLineShells.DoubledBlockFrames
