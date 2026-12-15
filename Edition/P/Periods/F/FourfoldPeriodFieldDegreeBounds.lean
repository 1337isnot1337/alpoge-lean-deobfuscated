/- Reading edition
Combines effective fourfold lattice transfer with computable degree and discriminant
estimates to bound number fields realizing the prescribed period matrices.
-/

import P.Periods.F.FourfoldPeriodFieldBound
import P.Periods.F.FourfoldPeriodLatticeTransfer
import P.Periods.E.ExplicitThetaHeightAndPeriodTransfers
import P.Periods.E.EffectiveThetaHeightBoundTransfer

namespace PeriodLatticeRealization

open Matrix NumberField Module FieldOfDefinitionBounds AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.stepFiber Jacobian2

theorem mem_fourfold_period_lattice_iff {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) (v) :
    v ∈ periodLattice3 (fourfoldBlockDiagonal Ω) ↔ ∃ m : _ → ℤ, v = fourfoldPeriodMatrix Ω *ᵥ fun i => (m i : ℂ) := by
  let s : Fin (h * 4) ≃ Fin h × Fin 4 := finProdFinEquiv.symm
  let c := (s.sumCongr s).trans (Equiv.sumProdDistrib _ _ _).symm
  have e : fromCols (fourfoldBlockDiagonal Ω) 1 = (fourfoldPeriodMatrix Ω).submatrix id c := by
    ext a b
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective a
    rcases b with b | b <;> obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective b <;>
      simp [c, s, fourfoldBlockDiagonal, fourBlockIndexEquiv, fourfoldPeriodMatrix, blockDiagonal_apply, blockDiagonal'_apply, one_apply, ← ite_and,
        and_comm, -finProdFinEquiv_symm_apply]
  refine (c.arrowCongr (Equiv.refl ℤ)).exists_congr fun m => ?_
  change (fromCols (fourfoldBlockDiagonal Ω) 1 *ᵥ fun i => (m i : ℂ)) = v ↔ _
  rw [e, submatrix_mulVec_equiv, eq_comm]
  rfl

theorem exists_period_data_with_field_bounds2 {n b M : ℕ} (hM : M ≠ 0) (hNormOne10 : 8 ∣ M) (hn : n ≤ b) (hb : M ≤ b) :
    HoldsForBoundedPeriodLattices n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      Transcendence.K.CellAssignment W → (∀ z, z ∈ periodLattice3 W ↔ T z ∈ Λ) → ∃ (L : ComplexSubfield) (_ : NumberField L) (z : AlgebraicThetaPoint g M L), z.Ω = W ∧
        finrank ℚ L ≤ torsionFieldDegreeBound b ∧
          Real.log |(discr L : ℝ)| ≤ (selfPowerBound (torsionFieldDegreeBound b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u hK hA good x W T hW localShiftPoint
  obtain ⟨S, out, size⟩ := exists_effective_form K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((localShiftPoint z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (localShiftPoint _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, additional_joint_input_proof⟩ := exists_bounded_field_of_residues (hK.1.trans hn) (hA.trans hn) hM hb hNormOne10
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.toLevelStructure one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.hasCompatibleGaloisLift one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, additional_joint_input_proof.trans (degree_bound_le_aux hK size).2⟩

theorem fourfold_field_bound_of_transfer (h : EffectiveFourfoldLatticeTransfer) : FourfoldPeriodFieldBound := by
  obtain ⟨H, hH, h⟩ := h
  have := degree_discriminant_bound_computable
  refine ⟨fun s => degreeDiscriminantBound (H s + s) * (H s * (H s).factorial + H s + 1), by fun_prop,
    fun n M hM hNormOne10 K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, factor, k⟩ := h (n + M) K A σ U t u ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩
    (hA.trans le_self_add) (fun w E c => good w E (by omega)) x
  obtain ⟨Λ, p, T, hT⟩ := k _ (exists_period_data_with_field_bounds2 (b := H (n + M) + (n + M)) hM hNormOne10 le_self_add (by omega))
  refine ⟨Ω, factor, fun W ⟨hW, N, hN, localShiftPoint⟩ => ?_⟩
  obtain ⟨L, _, z, e, deg, additional_joint_input_proof⟩ := p W ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hW fun z => by
      rw [localShiftPoint, ← mem_fourfold_period_lattice_iff, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  exact ⟨L, inferInstance, z, e, (deg.trans (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    additional_joint_input_proof.trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))⟩

end PeriodLatticeRealization
