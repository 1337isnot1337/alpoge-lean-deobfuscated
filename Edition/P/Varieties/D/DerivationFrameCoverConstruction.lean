/- Reading edition
Combines integral derivation models with derivation criteria to cover all valuations of a
finitely generated field by finitely many finitely generated subalgebras carrying integral
derivation frames.
-/

import P.Varieties.R.ReductionImplicationsBundle
import P.Varieties.L.LocalizedDerivationSubalgebras
import P.Varieties.D.DerivationJacobianDensityBounds
import P.Varieties.F.FractionRingOfAffineCharts
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces2 ArithmeticCore ArithmeticCore.Hyperbolic2

namespace ProjectiveVarieties2.B

theorem derivation_frame_cover_of_inputs : Log2.ExistsModelForHomogeneousFamily → SmoothHypersurfaces2.DerivationCriteria → DerivationFrameCover := by
  intro lm hTransBasis k E _ _ _ _ T t hAdjoinTop
  have fg : (⊤ : IntermediateField k E).FG := hAdjoinTop ▸ IntermediateField.fg_adjoin_of_finite t
  obtain ⟨p, τ, tb⟩ := ProjectiveVarieties2.AffineChartFractionRings.exists_isTranscendenceBasis2 fg
  obtain ⟨M, x, x0, hIsFormula, segmentProduct, coord, hReduction⟩ := LocalChart5.exists_generating_tuple_with_one t hAdjoinTop
  obtain ⟨δ, hδ⟩ := (hTransBasis k E).2.1 p τ tb.1
  obtain ⟨Y, h⟩ := lm k E ⟨M, x, x0, hIsFormula, segmentProduct⟩ p 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X x 0).trans_ne (hIsFormula 0)⟩
  choose b₀ le h using fun b => (h b).2
  have m : ∀ b i, x i / x (b₀ b) ∈ Y.chart2 b := fun b i => le b (Algebra.subset_adjoin ⟨i, rfl⟩)
  have w : ∀ b, (x 0 / x (b₀ b))⁻¹ = x (b₀ b) := fun b => by rw [x0, one_div, inv_inv]
  choose S s hSpec77 using fun b => LogarithmicDerivationFrames.exists_finite_valuation_unit_cover (A := Y.chart2 b) (P := fun σ => LocalChart5.IsDerivationChart2 δ (fun i => Y.x i / Y.x b) (Y.chart2 b) σ) fun q u => by
    obtain ⟨z, a, l, hZMem, hAMem, -⟩ := h b q u
    exact LocalChart5.exists_notMem_isDerivationChart (γ := fun i => Y.x i / Y.x b) (A := Y.chart2 b) (fun l => Algebra.subset_adjoin (Set.mem_range_self l)) (LogarithmicDerivationFrames.derivation_eq_zero_of_ratios_eq_zero Y.coordinatesGenerateField Y.x_zero (Y.x_ne b)) hδ q (fun i => (hZMem i).1) hAMem
  choose z D d1 d2 d3 using fun ν : Σ b, S b => (s ν.1 ν.2.1 ν.2.2).2
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ b, S b)
  obtain ⟨B, hB⟩ : ∃ B : (Σ b, S b) → Subalgebra k E, ∀ ν, B ν = Algebra.adjoin k (Set.range (fun i => Y.x i / Y.x ν.1) ∪ {((ν.2.1 : Y.chart2 ν.1) : E)⁻¹, (x 0 / x (b₀ ν.1))⁻¹}) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨q, p, fun ν => B (e.symm ν), fun ν => z (e.symm ν), fun ν => D (e.symm ν), fun ν => ?_, fun O o embed6 => ?_⟩
  · beta_reduce
    generalize e.symm ν = ν
    obtain ⟨r1, r2, hR1Mem, hR2Mem⟩ := LocalChart5.ring (γ := fun i => Y.x i / Y.x ν.1) (A := Y.chart2 ν.1) rfl (s ν.1 ν.2.1 ν.2.2).1 ν.2.1.2 (m ν.1 0) (hB ν)
    refine ⟨Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union (Set.toFinite _), (hB ν).symm⟩, fun a u => ?_, ⟨fg, JacobianDensityBounds.exists_isTranscendenceBasis2 (hTransBasis k E).1 δ τ _ tb hδ (d1 ν), d2 ν⟩,
      fun i => ⟨hR1Mem _ (d3 ν i).1, hR1Mem _ (d3 ν i).2.1, hR2Mem _ (d3 ν i).2.2⟩⟩
    rcases eq_or_ne a 0 with rfl | n
    · exact zero_mem _
    · obtain ⟨i, rfl⟩ := coord a u n
      rw [w] at r2
      have := mul_mem (r1 (m ν.1 i)) r2
      rwa [div_mul_cancel₀ (x i) (hIsFormula (b₀ ν.1))] at this
  · obtain ⟨b, c⟩ := LogarithmicDerivationFrames.exists_ratio_chart_in_valuation_ring Y.x_ne O o
    obtain ⟨σ, u, v⟩ := hSpec77 b O c
    refine ⟨e ⟨b, σ, u⟩, ?_⟩
    beta_reduce
    rw [e.symm_apply_apply, hB]
    refine fun a => LocalChart5.sub2 O o ?_ a
    rintro a (t | rfl | rfl)
    · exact c a (Algebra.subset_adjoin t)
    · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])
    · rw [w]
      exact (hReduction (b₀ b)).elim (fun g => g.symm ▸ O.one_mem) fun g => embed6 g

end ProjectiveVarieties2.B
