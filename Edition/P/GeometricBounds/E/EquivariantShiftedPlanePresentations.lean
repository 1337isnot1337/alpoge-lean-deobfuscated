/- Reading edition
Shows how equivariant basis changes transport monic poles, integral closedness and shifted
plane presentations, and proves continuity of the transformed shift coefficients.
-/

import P.GeometricBounds.S.ShiftedPlanePresentationsAndSeparability

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {g k d : ℕ}

def scaledNegCoeffs (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (μ : ℂ) (k : ℕ) (y : ℂ⸨X⸩) (j : Fin k) : ℂ :=
  μ ^ k * (Φ y).coeff (-((j : ℕ) : ℤ))

theorem map_smul_complex (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  rw [← algebraMap_mul_eq_smul2, map_mul, AlgEquiv.commutes, algebraMap_mul_eq_smul2]

def ringEquivOfBasisChange {C C' : SaturatedFiltration ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.EquivariantBasisChanges C' μ Φ) : C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

theorem exists_shift_of_basis_change (cl : StandardFiltrationSpan) {C C' : SaturatedFiltration ℂ g} (hC' : C'.IsStandard) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (h : C.EquivariantBasisChanges C' μ Φ) {φ : C.ring} (hφ : IsMonicPole k φ.1) : ∃ φ' : C'.ring,
      φ'.1 = shift C' k (scaledNegCoeffs Φ μ k φ.1) ∧ ringEquivOfBasisChange h φ = (μ : ℂ)⁻¹ ^ k • φ' := by
  refine ⟨(μ : ℂ) ^ k • ringEquivOfBasisChange h φ, ?_,
    by rw [smul_smul, ← mul_pow, inv_mul_cancel₀ μ.ne_zero, one_pow, one_smul]⟩
  have hSmulMap : ((μ : ℂ) ^ k • ringEquivOfBasisChange h φ : C'.ring).1 = (μ : ℂ) ^ k • Φ φ.1 := coe_smul4 _ _
  obtain ⟨h₁, h₂⟩ := h.1 (-k) φ.1 hφ.2
  have h₃ := (cl g ℂ C' hC').2.1 _ ((μ : ℂ) ^ k • ringEquivOfBasisChange h φ).2 k (hSmulMap ▸ PoleOrderLe.smul _ h₁)
  rw [h₃, hSmulMap, Finset.sum_range_succ, Finset.sum_range, add_comm, HahnSeries.coeff_smul, h₂, hφ.1]
  simp [shift, scaledNegCoeffs]

theorem integrally_closed_iff_of_basis_change {C C' : SaturatedFiltration ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.EquivariantBasisChanges C' μ Φ) :
    IsIntegrallyClosed C.ring ↔ IsIntegrallyClosed C'.ring := by
  have e := (ringEquivOfBasisChange h).toRingEquiv
  exact ⟨fun _ => .of_equiv e, fun _ => .of_equiv e.symm⟩

theorem IsShiftedPlanePresentation.of_equivariant_basis_change (cl : StandardFiltrationSpan) (sc : ScalingCompatible) {C C' : SaturatedFiltration ℂ g} (hC : C.IsStandard) (hC' : C'.IsStandard)
    {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.EquivariantBasisChanges C' μ Φ) (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ}
    {a' : Fin (k + 1) → ℂ} {u : WeightedPlaneAndMonicCoefficients k d} (hu : IsShiftedPlanePresentation C' (scaledNegCoeffs Φ μ k (shift C k a))
      (scaledNegCoeffs Φ μ (k + 1) (shift C (k + 1) a')) u) : IsShiftedPlanePresentation C a a' (u.scale_transfer_props (μ : ℂ)⁻¹) := by
  intro φ f hφ hf
  have hPhiWeight : IsMonicPole k φ.1 := hφ ▸ (cl.exists_shift_weighted_dist_le hC hg a).elim fun _ h => h.1 ▸ h.2
  have hfm : IsMonicPole (k + 1) f.1 := hf ▸ (cl.exists_shift_weighted_dist_le hC (hg.trans k.le_succ) a').elim fun _ h => h.1 ▸ h.2
  obtain ⟨φ', hφ', hPhiShift⟩ := exists_shift_of_basis_change cl hC' h hPhiWeight
  obtain ⟨f', hf', hfShift⟩ := exists_shift_of_basis_change cl hC' h hfm
  exact (sc k d _ u (inv_ne_zero μ.ne_zero) hk).2.2 _ _ (ringEquivOfBasisChange h) φ f φ' f' hPhiWeight hfm hPhiShift hfShift
    (hu φ' f' (hφ ▸ hφ') (hf ▸ hf'))

theorem continuousOn_scaled_shift_coeff {O : Set ℂ} {C : ℂ → SaturatedFiltration ℂ g} {Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} {μ : ℂ → ℂ}
    (hΦ : ∀ j l, ContinuousOn (fun s => (Φ s ((C s).f j)).coeff l) O) (hμ : ContinuousOn μ O) (a : Fin k → ℂ)
    (j : Fin k) : ContinuousOn (fun s => scaledNegCoeffs (Φ s) (μ s) k (shift (C s) k a) j) O := by
  simp only [scaledNegCoeffs, shift, map_add, map_sum, map_smul_complex, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul]
  exact (hμ.pow k).mul ((hΦ _ _).add (continuousOn_finsetSum _ fun i _ => (hΦ i _).const_smul (a i)))

end ArithmeticCore.MilnorWood2.LaurentBasics
