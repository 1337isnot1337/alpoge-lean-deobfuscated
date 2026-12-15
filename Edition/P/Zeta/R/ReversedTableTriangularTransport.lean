/- Reading edition
Expresses a cone sum at one integer using the reversed table and a lower triangular
transformation with unit diagonal entries at another integer differing by a unit.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.T.TriangularChangeOfDigitCoordinates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem exists_lower_triangular_rev_transport (S : Scheme2 D) {n r : ℕ} {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hf : isModuliDominated p a) {s s' : ℤ}
    (hu : IsUnit (((s - s' : ℤ)) : ZMod (p ^ n))) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) :
    ∃ T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → T i j = 0) ∧
      (∀ i, IsUnit (T i i)) ∧
      finiteShellPoint S n a Z s = ZeroEstimates.Cone.coneSum2 S n (a ∘ Fin.rev) fun ω => T.mulVec (binomialMatrix (s' : ZMod (p ^ n)) (Z ω)) := by
  have hu' : IsUnit ((s' : ZMod (p ^ n)) - (s : ZMod (p ^ n))) := by
    have e : (s' : ZMod (p ^ n)) - (s : ZMod (p ^ n)) = -(((s - s' : ℤ)) : ZMod (p ^ n)) := by
      push_cast; ring
    rw [e]
    exact hu.neg
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, hLeftDiag, hT₂, hRightDiag⟩ :=
    ProjectiveLineShells.pascalShiftMatrix_triangular_factor r (s' : ZMod (p ^ n)) (s : ZMod (p ^ n)) hu'
  have hx : Uniform2 fun ω => C *ᵥ Z ω := Rational2.nondegenerate_mul_vec_of_is_unit_det hDataZ hC
  have hRightDetUnit : IsUnit T₂.det := Rational2.is_unit_det_block_tri hT₂ hRightDiag
  haveI : Invertible T₂ := Matrix.invertibleOfIsUnitDet T₂ hRightDetUnit
  have hRightInvTriangular : (T₂⁻¹).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hT₂
  have hinv : T₂⁻¹ * T₂ = 1 := Matrix.nonsing_inv_mul T₂ hRightDetUnit
  have hdiag : ∀ j, IsUnit (T₂⁻¹ j j) := by
    intro j
    have e : (T₂⁻¹ * T₂) j j = 1 := by rw [hinv, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at e
    · exact isUnit_iff_exists_inv.2 ⟨_, e⟩
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hRightInvTriangular h, zero_mul]
      · rw [hT₂ h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  refine ⟨(T₂⁻¹).submatrix Fin.rev Fin.rev, fun i j hij => hRightInvTriangular (Fin.rev_lt_rev.2 hij), fun i => hdiag _, ?_⟩
  have e1 : finiteShellPoint S n a Z s = ZeroEstimates.Cone.coneSum2 S n a fun ω => C *ᵥ Z ω := by
    have e : (fun ω => binomialMatrix (s : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [binomialMatrix, h1, Matrix.mulVec_mulVec]
    unfold finiteShellPoint
    rw [e]
    exact cone_invariant_lower_triangular S ha hf hT₁ hLeftDiag hx
  rw [e1, Rational2.cone_sum_rev_eq S ha hx]
  congr 1
  funext ω i
  have hy : ∀ k, binomialMatrix (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) = (T₂ *ᵥ (C *ᵥ Z ω)) k := by
    intro k
    have e : binomialMatrix (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) =
        ((pascalShiftMatrix r (s' : ZMod (p ^ n))).submatrix Fin.rev id *ᵥ Z ω) k := rfl
    rw [e, h2, Matrix.mulVec_mulVec]
  calc ((C *ᵥ Z ω) ∘ Fin.rev) i = ((T₂⁻¹ * T₂) *ᵥ (C *ᵥ Z ω)) (Fin.rev i) := by
        rw [hinv, Matrix.one_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * (T₂ *ᵥ (C *ᵥ Z ω)) k := by
        rw [← Matrix.mulVec_mulVec]
        rfl
    _ = ∑ k, T₂⁻¹ (Fin.rev i) k * binomialMatrix (s' : ZMod (p ^ n)) (Z ω) (Fin.rev k) := by
        simp only [hy]
    _ = ∑ j, T₂⁻¹ (Fin.rev i) (Fin.rev j) * binomialMatrix (s' : ZMod (p ^ n)) (Z ω) j := by
        rw [← Equiv.sum_comp Fin.revPerm]
        simp only [Fin.revPerm_apply, Fin.rev_rev]
    _ = ((T₂⁻¹).submatrix Fin.rev Fin.rev *ᵥ binomialMatrix (s' : ZMod (p ^ n)) (Z ω)) i := rfl

end ZetaTheory.GridApproximation
