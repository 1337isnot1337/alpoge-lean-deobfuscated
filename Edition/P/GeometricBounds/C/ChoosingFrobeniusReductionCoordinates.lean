/- Reading edition
Shows that either the chosen generator or its reciprocal satisfies the local expansion
conditions and combines reduction models with filtration results to obtain bounded
coordinates.
-/

import P.GeometricBounds.L.LaurentResiduesAndUnitDenominators
import P.GeometricBounds.F.FrobeniusPointReductionBasics

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations

theorem FrobeniusPointReduction.local_conditions_self_or_swap {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}
    (D : FrobeniusPointReduction F K g) {j : K →ₐ[F] F⸨X⸩} (ht : ∃ t, (j t).order = 1) : D.IsAdmissibleExpansion j ∨ D.swap.IsAdmissibleExpansion j := by
  have hi := order_map_inv j D.φ.1
  have h0 : D.φ.1 ≠ 0 := fun h => by simpa [h] using D.valuation_phi_eq_one
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ho | ho | ho := lt_trichotomy (j D.φ.1).order 0
  · refine ⟨ht, (show 0 ≤ (j D.φ.1⁻¹).order by omega), ?_⟩
    change (j D.φ.1⁻¹).coeff 0 ∈ D.O
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega)]
    exact zero_mem _
  · have ho' : 0 ≤ (j D.φ.1⁻¹).order := by omega
    have e := map_mul (constantCoeffHom j) ⟨_, mem_orderRing_iff2.2 ho'⟩ ⟨_, mem_orderRing_iff2.2 ho.ge⟩
    rw [show (⟨_, mem_orderRing_iff2.2 ho'⟩ * ⟨_,      mem_orderRing_iff2.2 ho.ge⟩ : orderValuationSubring j) = 1 from
      Subtype.ext (inv_mul_cancel₀ h0), map_one, constantCoeffHom_apply, constantCoeffHom_apply] at e
    refine ⟨ht, ho', ((D.mem _).1).2 ?_⟩
    change D.w ((j D.φ.1⁻¹).coeff 0) ≤ 1
    rw [eq_inv_of_mul_eq_one_left e.symm, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 fun hw => h ⟨ht, ho.ge, ((D.mem _).1).2 hw⟩).le
  · exact (h ⟨ht, ho.le, by rw [HahnSeries.coeff_eq_zero_of_lt_order ho]; exact zero_mem _⟩).elim

theorem bounded_coordinates_of_models : ModelGivesBoundedCoords := by
  intro c gridCorner_param_bounds fixingGroupOverT model F K _ _ _ _ g j hg hK ht
  obtain ⟨h1, h2, -⟩ := gridCorner_param_bounds F K g j hK ht
  obtain ⟨C, hC, -, e⟩ := (c.polynomial_action.hMinimalVectors F g _).1 h1.1 h1.2
  refine ⟨h1, ⟨C, hC, fixingGroupOverT F g C hC (e ▸ h2), e⟩, fun w ⟨V, κ, L, _, _, _, ρ, φ, hV, ho, hc, hL, hφ⟩ => ?_⟩
  let O : Subring F :=
    { carrier := {a | w a ≤ 1}
      mul_mem' := fun ha hb => (map_mul w _ _).trans_le ((mul_le_of_le_one_left (apply_nonneg _ _) ha).trans hb)
      one_mem' := (map_one w).le
      add_mem' := fun ha hb => (w.add_le _ _).trans (max_le ha hb)
      zero_mem' := (map_zero w).trans_le zero_le_one
      neg_mem' := fun ha => (map_neg_eq_map w _).trans_le ha }
  let D : FrobeniusPointReduction F K g := ⟨w, O, V, κ, L, ρ, φ, fun a => ⟨Iff.rfl, hV a⟩, ho, hc, ⟨hK, hL⟩, hφ⟩
  obtain h | h := D.local_conditions_self_or_swap ht <;> obtain ⟨C, μ, Φ, H⟩ := model F K g _ j hg h <;>
    exact ⟨O, C, μ, Φ, fun _ => Iff.rfl, H⟩

end ArithmeticCore.MilnorWood2.Field
