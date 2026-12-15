/- Reading edition
Shows that reindexing a nested stack and cancelling the scalar factors 10r and its
reciprocal gives a zero-error approximation to the flat stack.
-/

module

public import P.Zeta.S.StackedPushCompatibility
public import P.Zeta.G.GradedFamilyChartAveraging
import P.Zeta.N.NestedBoxSumSigma
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.ShiftedGridComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem controlledApprox_flatten_scaled_stack (w : ZeroEstimates.Setup2) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) (hr : 1 ≤ r) {q' : ℕ} [NeZero q']
    (F : σ → Fin (r + 1) → StructuralData w (ZMod q')) :
    ControlledApprox (StructuralData.smul (10 * r : ℝ≥0)⁻¹ (comap2 (GradedFlag.splitByRowEquiv fun _ : σ × Fin (r + 1) => q')
        (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : σ × Fin (r + 1) => q'))
        (StructuralData.stack fun φ => StructuralData.smul (10 * r : ℝ≥0) (StructuralData.stack fun β : Unit × Fin (r + 1) => F φ β.2))))
      (StructuralData.stack fun α : σ × Fin (r + 1) => F α.1 α.2) 0 := by
  classical
  intro X hX
  have hc : (10 * r : ℝ≥0) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have hCoordFamily := (nondegenerate_family_iff (E := fun α o => X o α)).1 hX
  have hN : ∀ α : σ × Fin (r + 1), InFixedPolar ((F α.1 α.2).Y fun o => X o α) ∧
      Invariant2 (fun o => X o α) ((F α.1 α.2).Y fun o => X o α) := fun α =>
    ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((F α.1 α.2).mean _ (hCoordFamily.1 α)), (F α.1 α.2).fix _ (hCoordFamily.1 α)⟩
  obtain ⟨K, hK, hKApprox, -⟩ := exists_flatSubcone_of_indep hCoordFamily.2 hN
  show dist ((10 * r : ℝ≥0)⁻¹ • coneSum Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      coneSum Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2))
    (coneSum Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) ≤ 0
  have e1 : (coneSum Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      coneSum Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2)) =
      (10 * r : ℝ≥0) • coneSum Finset.univ fun φ : σ =>
        coneSum Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2) :=
    (DigitPartitionGeometry.smul_box_sum _ _ _).symm
  have hs := ZetaTheory.ParameterEstimates.BoxSumAssembly.boxSum_sigma_eq_nested hK (σ := fun _ : σ => Unit × Fin (r + 1))
    (fun k => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2)) (fun k => hKApprox (k.1, k.2.2))
  let e : (Σ _ : σ, Unit × Fin (r + 1)) ≃ σ × Fin (r + 1) :=
    { toFun := fun k => (k.1, k.2.2)
      invFun := fun a => ⟨a.1, ((), a.2)⟩
      left_inv := fun ⟨_, ⟨⟨⟩, _⟩⟩ => rfl
      right_inv := fun _ => rfl }
  have e2 : (coneSum Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) =
      coneSum Finset.univ fun k : (Σ _ : σ, Unit × Fin (r + 1)) => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2) := by
    rw [← Finset.map_univ_equiv e, DigitPartitionGeometry.cone_sum_map hK e.toEmbedding (fun i _ => hKApprox _)]
    rfl
  rw [e1, smul_smul, inv_mul_cancel₀ hc, one_smul, e2, hs, dist_self]

end ZetaTheory.DefectVanishesOn.ShiftedGridComparison
