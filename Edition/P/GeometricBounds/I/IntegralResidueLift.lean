/- Reading edition
Combines the integral closure, regularity, and dimension hypotheses to show that elements
integral over the reduced polynomial ring are precisely the reductions of elements
integral over the valuation polynomial ring.
-/

import P.GeometricBounds.F.FrobeniusPointReductionBasics

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field

theorem integral_lifts_of_dimension_preservation : IntegralLiftsFromDimensionPreservation := by
  intro hC hR hD F K _ _ _ _ g D y
  refine ⟨fun hy => ?_, fun ⟨f, hf, e⟩ => e ▸ D.is_integral_reduce f hf⟩
  obtain ⟨_, -, -, hI⟩ := hR F K g D
  obtain ⟨t, n⟩ := D.phi_transcendental_and_finite
  obtain ⟨t', n'⟩ := D.reduce_phi_transcendental_and_finite
  obtain ⟨-, -, -, hP, -⟩ := hC F K _ t n
  obtain ⟨-, -, -, hP', hE⟩ := hC D.κ D.L _ t' n'
  obtain ⟨m, ⟨⟨hm, e'⟩, e⟩, hg⟩ := ((((hE y hy).and (D.genus2.2.2 _ D.regular.1).2.2).and
    (D.genus2.1.2 _ fun h => D.regular.1 (D.reduce_mem_range_of_mem_range _ h)).2.2).and (eventually_gt_atTop g)).exists
  have hpos : 0 < finrank F (polePowerSpace F D.φ.1 m) := by
    have := finrank_pos (R := F⟮D.φ.1⟯) (M := K)
    nlinarith
  obtain ⟨W, hW, hd⟩ := hD F K g D _ (Module.finite_of_finrank_pos hpos)
  rw [D.regular.2] at e'
  have := Module.finite_of_finrank_pos (R := D.κ) (M := polePowerSpace D.κ (D.ρ D.φ) m) (by omega)
  have key : W = polePowerSpace D.κ (D.ρ D.φ) m := by
    refine Submodule.eq_of_le_of_finrank_eq (fun z hz => ?_) (by omega)
    obtain ⟨f, hf, rfl⟩ := hW.le hz
    obtain ⟨h1, h2⟩ := (hP m f).1 hf
    refine (hP' m _).2 ⟨D.is_integral_reduce f (((hI _ (.inl rfl)).2 _).2 ⟨f.2, h1⟩), ?_⟩
    have h : IsIntegral (Algebra.adjoin D.κ {D.ρ D.inv2}) (D.ρ (f * D.inv2 ^ m)) :=
      D.swap.is_integral_reduce (f * D.inv2 ^ m) (((hI _ (.inr rfl)).2 _).2
        ⟨(f * D.inv2 ^ m).2, by simpa [FrobeniusPointReduction.inv2, div_eq_mul_inv] using h2⟩)
    rwa [map_mul, map_pow, D.reduce_inv_eq_inv_reduce, inv_pow, ← div_eq_mul_inv] at h
  obtain ⟨f, hf, rfl⟩ := hW.le (key.ge hm)
  exact ⟨f, ((hI _ (.inl rfl)).2 _).2 ⟨f.2, ((hP m f).1 hf).1⟩, rfl⟩

end ArithmeticCore.MilnorWood2.Field
