/- Reading edition
Combines a local logarithmic estimate with smooth chart properties at a given point to
establish the stated degree theory condition.
-/

import P.Arithmetic.H.HeightComparisonHypothesisLadder
import P.Arithmetic.P.PointValuesUnitsAndUltraproducts

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

open PointValuesAndUnits in
theorem degree_theory_of_smooth_charts (h : HypWithSystemLimit) : Localization5.LocalFinrankBound := by
  classical
  intro Φ y hy
  obtain ⟨χ, hχ⟩ := Φ.exists_chart_containing y
  obtain ⟨u, hu⟩ := ((copy_family_assembly.smoothChartProperties _).2.2 χ y hχ).1 hy
  obtain ⟨N, hN⟩ := copy_family_assembly.coordinateOrder _ _ χ.δ χ.dualising u
  refine ⟨_, χ.ι u, N, hu, fun K L _ _ _ _ d S hq => ?_⟩
  have mU := Φ.X.basicOpen_le _ hq
  obtain ⟨t, ρ, -, r1, r2, hrSpec⟩ := point_centre_mem_chart copy_family_assembly _ χ.toAffineChartData _ _ _ _ S.base mU
  have un : IsUnitAt2 (pointImage S.q) (χ.ι (χ.δ u)) := ((copy_family_assembly.localEquation _).2.2 _ χ.mem _ _ mU).2.2 hq
  have ne := (ne_zero_iff_isUnitAt (r1 _)).2 un
  refine ⟨ρ u, r1 u, ?_, fun top => hN K L t ρ ⟨r2, hrSpec.trans top⟩ ne, ?_⟩
  · obtain ⟨γ, hγ⟩ := h.existsGamma K L Φ d S
    obtain ⟨hG1, -, g2, -⟩ := hγ _ specializes_rfl
    have hOff := ((pointed_family_equation_compatibility copy_family_assembly Φ.toPointedFamily2).2.2 _).2.2 S.off
    have hComposite := is_unit_at_mul2 (is_unit_at_mul2 un (χ.unit _ mU)) hOff
    obtain ⟨e', he⟩ := ex hComposite.2.1
    have c0 := (copy_family_assembly.almostSuperadditive Φ.toNodalFamily2 (pointImage S.q)).1
    have := g2 _ _ _ _ ((χ.slope u).trans (congrArg (· • Φ.θ) (by
      have := hOff.1
      simp only [PointedFamily2.chartRatio]
      field_simp))) (r1 u) he
    intro z
    rw [z, zero_pow Φ.pos.ne'] at this
    exact pow_ne_zero _ (mul_ne_zero ((ne_zero_iff_isUnitAt he).2 hComposite) hG1) this.symm
  · obtain ⟨n, P, -⟩ := χ.dualising
    refine ⟨Finset.univ.image (ρ ∘ P.val), (subset_adjoin K _).trans (hrSpec.ge.trans (adjoin_le_iff.2 ?_)), ?_⟩
    · rintro _ ⟨b, rfl⟩
      obtain ⟨p, rfl⟩ := P.aeval_val_surjective b
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.aeval_C, show ρ (algebraMap _ _ a) = _ from RingHom.congr_fun r2 a]
        exact IntermediateField.algebraMap_mem _ _
      | add p p' a b => rw [map_add, map_add]; exact add_mem a b
      | mul_X p i a =>
        rw [map_mul, map_mul, MvPolynomial.aeval_X]
        exact mul_mem a (subset_adjoin K _ (by simp))
    · let M := adjoin K (Set.range ρ)
      let ρ' : χ.B →+* M := ρ.codRestrict M fun b => subset_adjoin K _ ⟨b, rfl⟩
      have fin := (hN K M t ρ' ⟨RingHom.ext fun a => Subtype.ext (RingHom.congr_fun r2 a), lift_injective M (by
        rw [lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]; rfl)⟩ fun z => ne (congrArg Subtype.val z)).1
      have e0 : K⟮ρ' u⟯.map M.val = K⟮ρ u⟯ := by rw [adjoin_map]; simp [ρ']
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact (Algebra.IsAlgebraic.isAlgebraic (R := K⟮ρ' u⟯) (ρ' (P.val i))).ringHom_of_comp_eq
        ((K⟮ρ' u⟯.equivMap M.val).trans (equivOfEq e0)).toRingEquiv.toRingHom M.val.toRingHom (RingHom.injective _) rfl

end ArithmeticCore.Pipeline.Localization5
