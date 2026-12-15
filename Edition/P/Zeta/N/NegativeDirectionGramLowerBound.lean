/- Reading edition
Bounds below the gram pairing of a frame combination with a negated copy by minus the
total mass, inducting over rows by splitting coefficient tables into restricted pieces.
-/

module

public import P.Zeta.D.DoubledBlockFrameReduction
public import P.Zeta.S.SingleRowGramBound
public import P.Zeta.P.PrincipalUnitDiagonalReduction
public import P.ZeroEstimates.I.IndependentFiniteComplement
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.FrameNegGramBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace Matrix ZetaTheory.WittFrameConstruction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : WittMatrixFiltrationFamily W (m + 1)} {Z : Fin (r + 1) → SampleDomain → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem frame_comb_fixed_by_stabilizer (hξ : IsLawfulSchemeCombination S U lam m ξ) (hDataZ : Uniform2 fun ω α => Z α ω) (x : WittRing2 p) (a) :
    Invariant2 (fun ω α => Z α ω) (ξ Z (pascalShiftMatrix r x) a) := by
  intro g hg
  rw [hξ.2.hEquivariant Z (pascalShiftMatrix r x) _ g hDataZ
    (ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4 (by rw [det_binomial_matrix]; exact isUnit_one))]
  have e : (fun α => rename2 g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem gram_neg_lower_bound_single_row (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (hDataZ : Uniform2 fun ω α => Z α ω) (x : WittRing2 p) (B : SignedDigitExpansion) {i : Fin (r + 1)}
    (hRowEq2 : ∀ l, l ≠ i → c l = 0) :
    -hCellDim p (m + 1) (windowProfileFamily2 c U) ≤ pairing2 (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) (B.neg2 W) := by
  classical
  set F : SampleDomain → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => Z α ω with hFEq5
  set f := ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c) with hF4
  have hfix : Invariant2 F f := frame_comb_fixed_by_stabilizer S hξ hDataZ x _
  obtain ⟨K, hK⟩ := hDataZ.1.rename2 B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := DigitPartitions.expansion_union_split B.g hd
  have hneg : B.neg2 W = (⟨B.g, K \ B.I⟩ : SignedDigitExpansion).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).neg2 W :=
    (hsplit.top_and_neg_decomposition (W := W)).2.2
  have step₁ : pairing2 f ((⟨B.g, K \ B.I⟩ : SignedDigitExpansion).top W) +
      pairing2 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).neg2 W) ≤ pairing2 f (B.neg2 W) := by
    rw [hneg]
    exact inner_box_left_of_compatible _ _ _
  have hloc : Loc (rename2 B.g (restrictTo (K \ B.I))) := (loc_restrict _).rename2 B.g
  have hDiffTop : FixedByFiniteCoordStabilizer ((⟨B.g, K \ B.I⟩ : SignedDigitExpansion).top W) := by
    rw [SignedDigitExpansion.decomposition_eq, smul_partitionElement B.g (loc_restrict _)]
    exact (partitionElement_fixedByStabilizer hloc).fixed_by_finite_coord_stabilizer hloc
  have step₂ : 0 ≤ pairing2 f ((⟨B.g, K \ B.I⟩ : SignedDigitExpansion).top W) := by
    have h := DoubledBlockFrames.translated_frame_comb_polar_and_le S hU hUI ok hξ hc x
    exact gram_nonneg_of_le_self h.1 h.2 hDataZ hDiffTop
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).Is (rename2 B.g (restrictTo (B.I ∪ (K \ B.I)))) := by
    have h₀ : (SignedDigitExpansion.copySupport (B.I ∪ (K \ B.I))).Is (restrictTo (B.I ∪ (K \ B.I))) :=
      Locality.copySupport_is_iff_ker_eq_agreeOn.2 (ker_restrict _)
    simpa [SignedDigitExpansion.move, SignedDigitExpansion.copySupport] using Locality.is_move h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk => by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : SampleDomain, restrictTo (B.I ∪ (K \ B.I)) ν = restrictTo (B.I ∪ (K \ B.I)) ν' →
      rename2 B.g⁻¹ F ν = rename2 B.g⁻¹ F ν' := by
    intro ν ν' hν
    have hRestrictKEq : restrictTo K ν = restrictTo K ν' := funext fun k => congrFun hν ⟨k.1, hKL k.2⟩
    rw [← apply_extend_restrict hK ν, ← apply_extend_restrict hK ν', hRestrictKEq]
  have hFDeterminedByUnion : determinedBy F (rename2 B.g (restrictTo (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = rename2 B.g (rename2 B.g⁻¹ F) ω := by rw [rename_rename_inv]
      _ = rename2 B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = rename2 B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = rename2 B.g (rename2 B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [rename_rename_inv]
  have hUnionOnF : (⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).On2 f := (hfix.mono hFDeterminedByUnion).on hIs.ge
  have hUnionGramSum : pairing2 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).top W) +
      pairing2 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).neg2 W) = 0 :=
    ((SignedDigitExpansion.of_equiv2 (W := W) _).compatible_iff_inner_add_eq_zero _).1 (SignedDigitExpansion.cancelsOnSteps_of_on hUnionOnF)
  have hRenamedUnionNondeg : Uniform2 (rename2 B.g (restrictTo (B.I ∪ (K \ B.I)))) := (coordinate_restriction_nondegenerate _).rename2 B.g
  have hUnionGramBound : pairing2 f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : SignedDigitExpansion).top W) ≤ hCellDim p (m + 1) (windowProfileFamily2 c U) := by
    rw [hIs.top, inner_comm]
    obtain ⟨k, Y, hind, h₁, h₂⟩ := ZeroEstimates.Cone.exists_independent_refinement hRenamedUnionNondeg hDataZ hFDeterminedByUnion
    rw [partitionElement_eq_of_refines h₂ h₁]
    exact SingleRowBound.gram_partition_le_cellDim_single_row S hU hUI ok hξ hc hDataZ x hind hRowEq2
  linarith

def restrictRows (s : Finset (Fin (r + 1))) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) → ℕ → ℝ≥0 :=
  fun l k => if l ∈ s then c l k else 0

omit [NeZero p] [W.IsDense] in
theorem restrict_rows_admissible {n : ℕ} (hc : IsTruncatedAntitone n c) (s : Finset (Fin (r + 1))) : IsTruncatedAntitone n (restrictRows s c) := by
  refine ⟨fun l a b hab => ?_, fun l j hj => ?_⟩
  · by_cases h : l ∈ s
    · simpa [restrictRows, h] using hc.1 l hab
    · simp [restrictRows, h]
  · by_cases h : l ∈ s <;> simp [restrictRows, h, hc.2 l j hj]

omit [NeZero p] [W.IsDense] in
theorem shift_increment_insert_split {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    shiftIncrement n (restrictRows (insert j s) c) = shiftIncrement n (restrictRows {j} c) + shiftIncrement n (restrictRows s c) := by
  funext q
  simp only [shiftIncrement, restrictRows, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : q.1 = j
  · subst h1
    simp [hj]
  · by_cases h2 : q.1 ∈ s <;> simp [h1, h2]

omit [NeZero p] [W.IsDense] in
theorem mass_zero {n : ℕ} : ZeroEstimates.Cone.mass2 p n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  unfold ZeroEstimates.Cone.mass2
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : ZeroEstimates.cut2 p ((0 : ℕ → ℝ → ℝ≥0) k) = 0 := by
    funext μ
    simp [ZeroEstimates.cut2]
  rw [h]
  simp [logIntegral]

omit [NeZero p] [W.IsDense] in
theorem mass_insert_split {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    hCellDim p n (windowProfileFamily2 (restrictRows (insert j s) c) U) = hCellDim p n (windowProfileFamily2 (restrictRows {j} c) U) + hCellDim p n (windowProfileFamily2 (restrictRows s c) U) := by
  unfold hCellDim
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l = j
  · subst h1
    have z₁ : windowProfileFamily2 (restrictRows s c) U l = 0 := by
      funext k μ
      simp [windowProfileFamily2, restrictRows, hj]
    have z₂ : windowProfileFamily2 (restrictRows (insert l s) c) U l = windowProfileFamily2 (restrictRows {l} c) U l := by
      funext k μ
      simp [windowProfileFamily2, restrictRows]
    rw [z₁, z₂, mass_zero, add_zero]
  · have z₁ : windowProfileFamily2 (restrictRows {j} c) U l = 0 := by
      funext k μ
      simp [windowProfileFamily2, restrictRows, h1]
    have z₂ : windowProfileFamily2 (restrictRows (insert j s) c) U l = windowProfileFamily2 (restrictRows s c) U l := by
      funext k μ
      simp [windowProfileFamily2, restrictRows, h1]
    rw [z₁, z₂, mass_zero, zero_add]

theorem gram_neg_lower_bound (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (hDataZ : Uniform2 fun ω α => Z α ω) (x : WittRing2 p) (B : SignedDigitExpansion) :
    -hCellDim p (m + 1) (windowProfileFamily2 c U) ≤ pairing2 (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) (B.neg2 W) := by
  have hframe : HasIndependentResidueRows (pascalShiftMatrix r x) :=
    ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4 (by rw [det_binomial_matrix]; exact isUnit_one)
  have key : ∀ s : Finset (Fin (r + 1)), -hCellDim p (m + 1) (windowProfileFamily2 (restrictRows s c) U) ≤
      pairing2 (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) (restrictRows s c))) (B.neg2 W) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact gram_neg_lower_bound_single_row S hU hUI ok hξ (restrict_rows_admissible hc ∅) hDataZ x B (i := 0) fun l _ => by
        funext k
        simp [restrictRows]
    | insert j s hj ih =>
      have h1 := gram_neg_lower_bound_single_row S hU hUI ok hξ (restrict_rows_admissible hc {j}) hDataZ x B (i := j) fun l hl => by
        funext k
        simp [restrictRows, hl]
      have h2 := inner_box_left_of_compatible (B.neg2 W) (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) (restrictRows {j} c)))
        (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) (restrictRows s c)))
      rw [inner_comm (B.neg2 W), inner_comm (B.neg2 W), inner_comm (B.neg2 W)] at h2
      have hXiShiftSumEq : ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) (restrictRows {j} c) + shiftIncrement (m + 1) (restrictRows s c)) =
          ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) (restrictRows {j} c)) ⊞₂ ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) (restrictRows s c)) :=
        hξ.2.add Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) (restrictRows {j} c)) (shiftIncrement (m + 1) (restrictRows s c)) hDataZ hframe
      rw [shift_increment_insert_split hj, mass_insert_split hj, hXiShiftSumEq]
      linarith
  have e : restrictRows Finset.univ c = c := by
    funext l k
    simp [restrictRows]
  simpa [e] using key Finset.univ

end ZetaTheory.ProjectiveLineShells.FrameNegGramBound
