/- Reading edition
Derives an arithmetic frame bound from a chart reduction hypothesis and a further
auxiliary hypothesis, by choosing finite generators and coordinate data and applying the
chart bounds.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
import P.AdditionalResults.V.ValuationBoundsToSubmodulePowers
import P.AdditionalResults.V.ValuativeSpanPowerBounds
set_option autoImplicit false

open Set DerivationHeights.Frame2.J

namespace UniformBounds2.ArithmeticFrameBounds

theorem arithmetic_frame_bounds_of_charts (hUniform21 : UniformBounds2.jacobianBoundAtAllValuations) (ch : UniformBounds2.LocalJacobianFactorization) : UniformBounds2.exists_bounded_frame_cover := by
  intro F K _ _ _ _ fg κ _ _ y D coordForm m m0 a a0 n g hg
  obtain ⟨Z₀, hZ0Spec⟩ := id fg
  obtain ⟨M, x, b, X, u, h1, h2, h3⟩ := ValuationSpanBounds.exists_bounded_monomial_family (F := F) (α := (l : ℕ) × (Fin l → K) × (κ → K) × (Fin l → ℤ))
    (fun O _ _ _ s => ValuativePowerInclusions.valuation_prod_le_prod_outside O s) (fun u => MonomialCertificate (Option.elim · 1 u.2.1) a 1 u.2.1 u.2.2.1 u.2.2.2 ∧ map_log_jacobian_det D u.2.2.1 ≠ 0)
    (fun u => range u.2.1 ∪ range fun j => g j / size2 D u.2.1 u.2.2.1 ^ m) (fun _ => (finite_range _).union (finite_range _)) (fun O o => by
      obtain ⟨v, hvProp, k⟩ := ValuationSpanBounds.hWeighted3 O (map_log_jacobian_det D) g fun j => hUniform21 F K fg κ y D coordForm m m0 _ (mem_weightedDerivationSpace_iff.1 (hg j)) O o
      obtain ⟨l, e, h, δ, c, hcProp, hSpec75, q⟩ := ch F K fg κ y D coordForm O o a a0 v hvProp
      exact ⟨⟨l, e, h, δ⟩, ⟨c, hSpec75⟩, union_subset (range_subset_iff.2 hcProp) (range_subset_iff.2 (k _ q))⟩)
    ((finite_range y).union Z₀.finite_toSet)
  obtain ⟨L, hL⟩ := Finite.exists_le fun i => (u i).1
  choose e e1 e2 hExistsDelta3 using fun i => ValuationSpanBounds.pad_product_representation (hL i) (u i).2.1
  choose δ hδ using fun i => hExistsDelta3 i (u i).2.2.2
  refine ⟨M, x, (insert_subset_insert subset_union_left).trans h1, top_le_iff.1 (hZ0Spec.ge.trans (IntermediateField.adjoin.mono _ _ _
    ((subset_union_right.trans (subset_insert _ _)).trans h1))), b, L, X, e, fun i => (u i).2.2.1, δ, fun i => ?_, h3⟩
  obtain ⟨⟨c, hSpec75⟩, x0, t⟩ := h2 i
  refine ⟨⟨⟨x0, fun j => ?_⟩, ⟨mul_one (X i) ▸ t 1 (.inl rfl), fun j => t _ (insert_subset_insert subset_union_left (e1 i j))⟩,
    c.mon.1.trans (hδ i), fun r => ?_⟩, hSpec75, fun j => ?_⟩
  · rcases e1 i j with z | ⟨r, z⟩
    · exact z ▸ one_ne_zero
    · exact z ▸ c.ne.2 r
  · obtain ⟨A, hA⟩ := c.mon.2 r
    exact (hExistsDelta3 i A).imp fun _ z => hA.trans z
  · rw [mul_div_assoc, size2, e2]
    exact t _ (.inr (.inr ⟨j, rfl⟩))

end UniformBounds2.ArithmeticFrameBounds
