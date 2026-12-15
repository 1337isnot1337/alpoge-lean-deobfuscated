/- Reading edition
Derives the finite-fibre Jacobian transfer from the direction hypotheses and local kernel
data, working over a characteristic-zero field with a finitely generated subalgebra and
transcendence basis.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.D.DerivationDeterminantReduction

noncomputable section
open MvPolynomial SmoothHypersurfaces2
namespace ProjectiveVarieties2

theorem finite_fiber_jacobian_transfer_of_kernel : DirectionsIncluded → ValuationContainmentBound → FiniteFiberJacobianTransfer := by
  intro o pl k L ι _ _ _ _ _ _ B _ z D g fg tb dual reg hRegAux
  have : CharZero k := (algebraMap k ℂ).charZero
  classical
  let j : (ι → L) → L := fun u => (Matrix.of fun a b => D a (u b)).det
  let T : {u : ι → L // j u ≠ 0} → Finset L := fun u => insert (g / j u) (Finset.univ.image u.1)
  obtain ⟨s, hs⟩ := o.first_component L _ (Set.range (algebraMap k L)) (fun u => T u) (fun _ => Finset.finite_toSet _) fun O hO => by
    obtain ⟨u, hu, h⟩ := reg O fun a => hO ⟨a, rfl⟩
    have hjNeZero : j u ≠ 0 := fun e => by
      rw [show (Matrix.of fun a b => D a (u b)).det = 0 from e, map_zero, le_zero_iff, map_eq_zero] at h
      exact hRegAux (Subtype.ext h)
    refine ⟨⟨u, hjNeZero⟩, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀]
      exact div_le_one_of_le₀ h zero_le'
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hu i
  let e : Fin s.card → {u : ι → L // j u ≠ 0} := fun h => s.equivFin.symm h
  obtain ⟨c, n, H, hH⟩ := pl k L (Fin s.card) ∅ (fun h => T (e h)) fun O hO _ => by
    obtain ⟨u, us, hu⟩ := hs O (by rintro _ ⟨a, rfl⟩; exact hO a)
    refine ⟨s.equivFin ⟨u, us⟩, ?_⟩
    simpa only [e, Equiv.symm_apply_apply] using hu
  let R : ℝ := 1 + ∑ x ∈ c, ‖algebraMap k ℂ x‖
  have hSumNormNonneg : 0 ≤ ∑ x ∈ c, ‖algebraMap k ℂ x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨Δ, m, u, a, h⟩ := DerivationJacobianReduction.jacobian_det_quotient_formula B z D g fg tb dual (fun h => (e h).1) (fun h => g / j (e h))
    (fun h => DerivationJacobianReduction.isAlgebraic_of_derivation_det_ne_zero (o.latticeInput k L).1 _ _ D tb.isAlgebraic.isAlgebraic dual (e h).2) (fun h => div_mul_cancel₀ _ (e h).2) H (n * R ^ n) fun B' φ hB => by
      obtain ⟨h, hh⟩ := (hH B' ℂ φ (NormedField.toAbsoluteValue ℂ) R hB (le_add_of_nonneg_right hSumNormNonneg) (fun x hx => by
        change ‖φ (algebraMap k B' x)‖ ≤ R
        rw [φ.commutes]
        exact (Finset.single_le_sum (f := fun x => ‖algebraMap k ℂ x‖) (fun _ _ => norm_nonneg _) hx).trans (le_add_of_nonneg_left zero_le_one))
        fun x hx => absurd hx (Finset.notMem_empty _)).1
      refine ⟨h, fun x hx => hh x (Finset.mem_insert.2 (hx.imp id ?_))⟩
      rintro ⟨i, hi⟩
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  exact ⟨Δ, _, m, u, a, _, h⟩
end ProjectiveVarieties2
