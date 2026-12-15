/- Reading edition
Covers a compact subset of a local homeomorphism’s domain by finitely many inverse charts
defined continuously on closed balls of twice the covering radii.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

open Metric Set

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

theorem exists_finite_inverse_ball_charts : CompactLocalHomeoCover := by
  intro n E _ p Q hp hQ
  have key : ∀ x : E, ∃ (e : OpenPartialHomeomorph E (Hyperbolic2.ComplexVec n)) (r : ℝ),
      x ∈ e.source ∧ p = e ∧ 0 < r ∧ closedBall (p x) (2 * r) ⊆ e.target := by
    intro x
    obtain ⟨e, hx, rfl⟩ := hp x
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
    refine ⟨e, ε / 3, hx, rfl, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith)).trans hball
  choose e r hxe hpe hr hsub using key
  let W : E → Set E := fun x => (e x).source ∩ p ⁻¹' ball (p x) (r x)
  have hWOpen : ∀ x, IsOpen (W x) := fun x =>
    (e x).open_source.inter (hp.continuous.isOpen_preimage _ isOpen_ball)
  have hQW : Q ⊆ ⋃ x, W x := fun x _ =>
    mem_iUnion.2 ⟨x, hxe x, mem_preimage.2 (mem_ball_self (hr x))⟩
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover W hWOpen hQW
  let g : Fin t.card → E := fun γ => (t.equivFin.symm γ : E)
  refine ⟨t.card, fun γ => p (g γ), fun γ => r (g γ), fun γ => (e (g γ)).symm,
    fun γ => ⟨hr _, (e (g γ)).continuousOn_symm.mono (hsub _), fun ζ hζ => ?_⟩, fun x hx => ?_⟩
  · rw [hpe (g γ)]
    exact (e (g γ)).right_inv (hsub _ hζ)
  · obtain ⟨y, hyMem, hxy⟩ := mem_iUnion₂.1 (ht hx)
    refine ⟨t.equivFin ⟨y, hyMem⟩, ?_, ?_⟩
    · simpa only [g, Equiv.symm_apply_apply] using mem_preimage.1 hxy.2
    · simp only [g, Equiv.symm_apply_apply]
      rw [hpe y]
      exact (e y).left_inv hxy.1

end ArithmeticCore.MilnorWood2.ArithmeticModel
