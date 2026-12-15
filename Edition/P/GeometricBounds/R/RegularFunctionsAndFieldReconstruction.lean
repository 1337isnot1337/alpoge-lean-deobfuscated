/- Reading edition
Identifies functions regular away from the distinguished place with the embedded
integrally closed algebra and combines dimension estimates to establish the function field
properties.
-/

import P.GeometricBounds.E.EventualPoleSpaceDimension
import P.GeometricBounds.N.NonconstantLaurentParameters

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension
open Genus2 Genus2.LaurentFiltrations
open Approximation3 (IsGenusGapAlgebra)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem regular_off_iff_mem_range (c : CellDecomposition) (h : IsGenusGapAlgebra g A) (hn : IsIntegrallyClosed A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) (f : K) : IsRegularAwayFromCenter j f ↔ f ∈ ι.range := by
  have inj : Function.Injective ι := fun a b e => Subtype.ext (by rw [← hι, ← hι, e])
  have := is_dedekind_domain_of_genus_gap c h hn
  refine ⟨fun hf => ?_, ?_⟩
  · obtain ⟨y, -, hy⟩ := exists_ne_zero_order_eq_neg c h (e := 2 * g + 1) (by omega)
    obtain ⟨z, -, hz⟩ := mem_ideal_image_of_local_mem (ι := ι) (I := ⊤) (y := f) fun p hp => by
      obtain ⟨P, hP⟩ := exists_valuation_subring_at_prime hK inj p
      have hA : ∀ a, ι a ∈ P := fun a => (hP _).2 ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, a, by simp⟩
      obtain ⟨x, hx, z, hz⟩ := (hP f).1 (hf P (fun a => ι.commutes a ▸ hA _) ⟨ι y, hA y, by rw [hι, hy]; omega⟩)
      exact ⟨x, hx, z, trivial, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨a, rfl⟩ P hk ⟨y, hy, ho⟩
    by_contra ha
    exact ho.not_ge ((mem_valuation_iff_order_nonneg c h hι hK P hk ha y).1 hy)

theorem genus_realization_of_inputs : RiemannRochGenusFromInputs := by
  intro c _ _ s i k K _ _ _ _ g j A h hn ⟨hA, hj⟩
  let ι : A →ₐ[k] K := ((AlgEquiv.ofInjectiveField j).symm : j.range →ₐ[k] K).comp (Subalgebra.inclusion hA)
  have hι : ∀ a, j (ι a) = a := fun a =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply (Subalgebra.inclusion hA a))
  have h0 : ∀ a ≠ 0, ι a ≠ 0 := fun a a0 e => a0 (Subtype.ext (by rw [← hι, e, map_zero]; rfl))
  have hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a := fun f => by
    obtain ⟨b, hb, prodB, ha⟩ := hj f
    exact ⟨⟨_, ha⟩, ⟨b, hb⟩, fun e => prodB (congrArg Subtype.val e), j.injective (by simp [hι, mul_comm])⟩
  obtain ⟨x, x0, hx⟩ := exists_ne_zero_order_eq_neg c h (e := 2 * g) le_rfl
  obtain ⟨y, hyPos, hy⟩ := exists_ne_zero_order_eq_neg c h (e := 2 * g + 1) (by omega)
  refine ⟨⟨⟨ι y, ?_⟩, fun φ hφ => ?_⟩, ⟨ι x * (ι y)⁻¹, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩
    have := order_map_algebra_map_eq_zero3 j a
    rw [ha, hι, hy] at this
    omega
  · have ht := transcendental_of_not_mem_range j hφ
    have := finite_dimensional_adjoin_of_transcendental c h hι hK ht
    exact ⟨ht, this, eventually_finrank_pole_space c s i h hn hι hK ht⟩
  · rw [order_map_mul j (h0 x x0) (inv_ne_zero (h0 y hyPos)), order_map_inv, hι, hι, hx, hy]
    omega
  · refine (congrArg (Algebra.adjoin k) (Set.ext fun z => ⟨?_, fun hz => ?_⟩)).trans (Algebra.adjoin_eq A)
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨a, rfl⟩ := (regular_off_iff_mem_range c h hn hι hK f).1 hf
      exact (hι a).symm ▸ a.2
    · exact ⟨ι ⟨z, hz⟩, (regular_off_iff_mem_range c h hn hι hK _).2 ⟨_, rfl⟩, hι _⟩

end ArithmeticCore.MilnorWood2.Field.PoleBoundedDimension
