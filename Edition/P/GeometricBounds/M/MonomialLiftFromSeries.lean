/- Reading edition
Proves that in an analytic family with an injective conductor parameter and a growth
hypothesis on the presentation, the central filtration satisfies the error-subspace
condition, combining local branch and frame results.
-/

import P.GeometricBounds.G.GenusZeroConductorUniformizer
import P.GeometricBounds.P.PointsSeparatedByBranchData

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem monomial_lift_from_series : MonomialLiftImplication := by
  intro cl hClosure dl hDegree hSplit fr g k d C a u B hk hg hd hF hB hinj ⟨β, n, _, h₂, h₃, h₄⟩
  obtain ⟨-, hC, hp⟩ := hF.choose_spec.2.2 0 (mem_ball_self hF.choose_spec.1)
  have hA := hClosure.1 g _ hC
  let φ : (C 0).ring := ⟨_, (((cl g ℂ _ hC).2.2.2.1 k hg _).2 ⟨a, rfl⟩).1⟩
  let f : (C 0).ring := ⟨(C 0).f (k + 1), Algebra.subset_adjoin ⟨k + 1, rfl⟩⟩
  have hu : IsPlaneModel2 φ f (u 0) := hp φ f rfl rfl
  obtain ⟨i, hn, -⟩ := hB.le_isIntegrallyClosed_exists_gapCount hClosure hA
  obtain ⟨hB₀, hc⟩ := genus_zero_and_conductor_of_branch_eq hClosure dl hDegree hA hB hk hd hu h₂ h₃
  obtain ⟨b, h, hb, hFactor⟩ := fr g k d C a u β φ f hk hg hF rfl rfl
  obtain ⟨c, hc₀, hs⟩ := h₄ b hb
  have hNeZero : φ - algebraMap ℂ _ β ≠ 0 := fun h₀ => by
    have h : φ.1 = algebraMap ℂ ℂ⸨X⸩ β := congrArg Subtype.val (sub_eq_zero.1 h₀)
    have h' := hu.1.1
    rw [h, algebraMap_eq_C5, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)] at h'
    exact zero_ne_one h'
  have hβ : ∀ x : B →ₐ[ℂ] ℂ, x.comp (Subalgebra.inclusion i) ∈ conductorSupport _ B →
      x (Subalgebra.inclusion i φ) = β := fun x hx => by
    have h := hx _ hc
    rw [map_pow, map_sub, AlgHom.commutes] at h
    exact sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1
  exact exists_uniformizer_pow_mem hClosure hSplit hA hB₀ i (pow_ne_zero g hNeZero) hc fun x hx x' hx' =>
    alg_hom_eq_of_branch_separation dl hDegree i hB₀ hn hk hu (fun z => b (0, z)) h hFactor hc₀ hs (hβ x hx)
      (hinj φ rfl hx hx' ((hβ x hx).trans (hβ x' hx').symm))

end ArithmeticCore.MilnorWood2.LaurentBasics
