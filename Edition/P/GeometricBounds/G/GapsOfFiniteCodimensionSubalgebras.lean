/- Reading edition
For a polynomial subalgebra of codimension g, bounds the number of non-attained vanishing
orders at a point by g and shows every order j ≥ 2g is attained.
-/

import P.GeometricBounds.L.LaurentPlaneModelInterface

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

private theorem card_gap_orders_le_codim (g : ℕ) (A : Subalgebra ℂ ℂ[X])
    (hg : Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A) = g) (t : ℂ) (G : Finset ℕ)
    (hG : ∀ i ∈ G, ∀ y ∈ A, y ≠ 0 → y.rootMultiplicity t ≠ i) : G.card ≤ g := by
  have hli : LinearIndependent ℂ fun i : G => (Subalgebra.toSubmodule A).mkQ ((X - C t) ^ i.1) := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    simp only [← map_smul, ← map_sum] at hc
    replace hc : (∑ i : G, c i • (X - C t) ^ i.1) ∈ A := (Submodule.Quotient.mk_eq_zero _).1 hc
    have hw : (∑ i : G, c i • (X - C t) ^ i.1).comp (X + C t) = ∑ i : G, monomial i.1 (c i) := by
      simp [sum_comp, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    have hCoeffSum : ∀ n, (∑ i : G, monomial i.1 (c i)).coeff n = if h : n ∈ G then c ⟨n, h⟩ else 0 := fun n => by
      rw [finsetSum_coeff]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨n, h⟩, coeff_monomial_same]
        · exact fun j _ hj => coeff_monomial_of_ne _ fun e => hj (Subtype.ext e.symm)
        · simp
      · exact Finset.sum_eq_zero fun j _ => coeff_monomial_of_ne _ fun e => h (e ▸ j.2)
    by_contra hNonzero
    have hw0 : (∑ i : G, monomial i.1 (c i)) ≠ 0 := fun e => hNonzero (by
      have h := hCoeffSum i
      rwa [e, coeff_zero, dite_eq_left i.2, eq_comm] at h)
    have hy0 : (∑ i : G, c i • (X - C t) ^ i.1) ≠ 0 := fun e => hw0 (by rw [← hw, e, zero_comp])
    have hm := mem_support_iff.1 (natTrailingDegree_mem_support_of_nonzero hw0)
    rw [hCoeffSum] at hm
    refine hG _ (by_contra fun h => hm (dite_eq_right h)) _ hc hy0 ?_
    rw [rootMultiplicity_eq_natTrailingDegree, hw]
  have h := hli.cardinal_le_rank
  rw [hg, Cardinal.mk_coe_finset] at h
  exact_mod_cast h

theorem exists_mem_root_multiplicity_eq (g : ℕ) (A : Subalgebra ℂ ℂ[X])
    (hg : Module.rank ℂ (ℂ[X] ⧸ Subalgebra.toSubmodule A) = g) (t : ℂ) (j : ℕ) (hj : 2 * g ≤ j) :
    ∃ y ∈ A, y ≠ 0 ∧ y.rootMultiplicity t = j := by
  classical
  by_contra hNonzero
  set G := (Finset.range (j + 1)).filter fun i => ∀ y ∈ A, y ≠ 0 → y.rootMultiplicity t ≠ i with hG
  have hc : G.card ≤ g := card_gap_orders_le_codim g A hg t G fun i hi => (Finset.mem_filter.1 hi).2
  have hsub : Finset.range (j + 1) ⊆ G ∪ G.image (j - ·) := fun i hi => by
    have hij := Finset.mem_range.1 hi
    by_contra h
    simp only [hG, Finset.mem_union, Finset.mem_image, Finset.mem_filter, not_or, not_exists, not_and] at h
    have h1 := h.1 hi
    have h2 : ¬ ∀ y ∈ A, y ≠ 0 → y.rootMultiplicity t ≠ j - i := fun h' =>
      h.2 (j - i) ⟨Finset.mem_range.2 (by omega), h'⟩ (by omega)
    push Not at h1 h2
    obtain ⟨y, hy, hy0, hyi⟩ := h1
    obtain ⟨z, hz, hzNeZero, hzi⟩ := h2
    exact hNonzero ⟨y * z, A.mul_mem hy hz, mul_ne_zero hy0 hzNeZero, by
      rw [rootMultiplicity_mul (mul_ne_zero hy0 hzNeZero)]; omega⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (G.image (j - ·)).card ≤ G.card := Finset.card_image_le
  rw [Finset.card_range] at h1
  omega

end ArithmeticCore.MilnorWood2.LaurentBasics
