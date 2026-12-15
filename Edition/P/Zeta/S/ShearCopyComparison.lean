/- Reading edition
Combines carry and wraparound estimates to show the sheared stacked family compares to the
copied coloring with error increased by a low digit term times √card σ.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.S.ShearCarryComparison
public import P.Zeta.E.ErrorBudgetSimplification
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.S.ShiftStabilityOfApproximants

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ShearCarryComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem ext_of_y_eq2 {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} (h : ∀ X, y.Y X = y'.Y X) : y = y' := by
  obtain ⟨Y, _, _, _⟩ := y
  obtain ⟨Y', _, _, _⟩ := y'
  obtain rfl : Y = Y' := funext h
  rfl

theorem shear_copy_comparison_le {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : PairDecomposition Pl Rest σ} {q : σ → ℕ} [∀ α, NeZero (q α)] (hT : PrimePowerApproximation.isAdmissible2 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {v : ℤ} (hWitness : 0 ≤ v)
    (hLoMulLeUp : ∀ π, v * q (e.lo π) ≤ q (e.up π)) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    (hqMulTPowLe : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (hLogQZeroBound2 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (Q₀ α) (st α)) (y : StructuralData w (Box q)) {d : ℝ}
    (h : Le liftAdd (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) y d) :
    Le liftAdd (comap2 (e.shearMatrix v) (e.shear_matrix_balanced v) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData))
      (e.transformedFamily2 v y) (d + PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  set P : StructuralData w (Box q) := reweight 1 (e.shearCarryIndicator v) topPath with hP
  set u : StructuralData w (Box q) := comap2 (e.shearMatrix v) (e.shear_matrix_balanced v) y with hu
  have hEqAdd : e.transformedFamily2 v y = add u P := ext_of_y_eq2 fun X => by
    change u.Y X ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => e.shearCarryIndicator v (X o)) =
      u.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => e.shearCarryIndicator v (X o)))
    rw [zero_add_cone]
  have hL2 : e.transformedFamily2 v y = add P u := by
    rw [hEqAdd]
    exact ext_of_y_eq2 fun X => box_comm _ _
  have h1 := le_add_right2 (le_comap_right (le_comap_equiv_left h (e.shearMatrix (q := Q₀) v)) (e.shear_matrix_balanced (q := q) v)) P
  rw [← hEqAdd] at h1
  have h2 := le_add_right2 (le_comap_equiv_left (shift_comparison_le e hWitness hLoMulLeUp hqMulTPowLe J) (e.shearMatrix (q := Q₀) v)) u
  rw [← hL2] at h2
  have h3 := le_comp h1 h2
  set τ' : ℝ := ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) with hτ'
  have hcard : ((Finset.univ.filter fun p : Box Q₀ × Box q => liftAdd p.1 p.2 ≠
      (e.shearMatrix v).symm (addCarryOffset e v (e.shearMatrix v ((e.shearMatrix v).symm
        (liftAdd (e.shearMatrix v p.1) (e.shearMatrix v p.2)))) p.2)).card : ℝ) ≤
      τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by
    have hsub : (Finset.univ.filter fun p : Box Q₀ × Box q => liftAdd p.1 p.2 ≠
        (e.shearMatrix v).symm (addCarryOffset e v (e.shearMatrix v ((e.shearMatrix v).symm
          (liftAdd (e.shearMatrix v p.1) (e.shearMatrix v p.2)))) p.2)) ⊆
        Finset.univ.biUnion fun π => Finset.univ.filter fun p : Box Q₀ × Box q =>
          Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
      by_contra hno
      push Not at hno
      apply hp
      rw [Equiv.apply_symm_apply, ← shear_shiftAdd_eq_offset e v p.1 p.2 hno, Equiv.symm_apply_apply]
    calc ((Finset.univ.filter fun p : Box Q₀ × Box q => liftAdd p.1 p.2 ≠
        (e.shearMatrix v).symm (addCarryOffset e v (e.shearMatrix v ((e.shearMatrix v).symm
          (liftAdd (e.shearMatrix v p.1) (e.shearMatrix v p.2)))) p.2)).card : ℝ)
        ≤ ∑ π, ((Finset.univ.filter fun p : Box Q₀ × Box q =>
            Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) * (Fintype.card (Box Q₀) * Fintype.card (Box q)) :=
          Finset.sum_le_sum fun π _ => card_wraparound_le_abs (e.lo π)
      _ = τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by rw [hτ', Finset.sum_mul]
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h5 : Function.Injective e.up := fun π π' h5 => by
      have h6 := e.injective h5
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h6
      exact h6.1
    exact_mod_cast Fintype.card_le_of_injective _ h5
  have hTauPrimeNonneg : 0 ≤ τ' := Finset.sum_nonneg fun π _ => by positivity
  have hTauPrimeLe : τ' ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := by
    have h5 : ∀ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) ≤ (sc.T ^ 10)⁻¹ := fun π => by
      have hQ : (0 : ℝ) < Q₀ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [div_le_iff₀ hQ, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hqMulTPowLe (e.lo π)
    calc τ' ≤ ∑ placeIdx : Pl, (sc.T ^ 10)⁻¹ := Finset.sum_le_sum fun π _ => h5 π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hPl (by positivity)
  have hτ1 : τ' ≤ 1 := by
    have h5 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
        _ = sc.T ^ 10 := by norm_cast
    have h6 : (Fintype.card σ : ℝ) * (sc.T ^ 10)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    linarith
  set S : ℝ := ∑ α, Real.log (Q₀ α) with hSEq3
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))
  have hS : S ≤ Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by
    calc S ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => hLogQZeroBound2 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hM := asympMonotone_comap (e.shear_matrix_balanced (q := Q₀) v) (PrimePowerApproximation.asympMonotone_stack hT hσ hLogQZeroBound2 J le_rfl)
  refine le_mono_error2 (le_of_action_mostly_eq (act' := fun a d => liftAdd a d) h3
    (fun d => (Equiv.addRight fun α => (((d α).val : ℕ) : ZMod (Q₀ α))).bijective) hTauPrimeNonneg hτ1 (by convert hcard) hM) ?_
  exact shear_carry_error_le hT.1 sc.tPowInvPos.le hT.2.2 sc.tauPos.le sc.tauBound2 hσ hTauPrimeNonneg hTauPrimeLe hS0 hS

end ZetaTheory.WeightedStepFiberCompatibility.ShearCarryComparison
