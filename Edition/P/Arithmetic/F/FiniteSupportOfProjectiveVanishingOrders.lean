/- Reading edition
Proves finiteness of the nonzero vanishing orders of a nonzero element using the supports
of the element and its inverse.
-/

module
public import P.Arithmetic.V.ValuationHeightAndWeightedAbcReductions
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public section

noncomputable section

namespace ArithmeticCore.ProjectiveVanishingOrders

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private lemma mem_support_union_inv_of_order_ne_zero {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : projectiveVanishingOrder v x ≠ 0) :
    v ∈ HeightOneSpectrum.Support (𝓞 F) x ∪ HeightOneSpectrum.Support (𝓞 F) x⁻¹ := by
  have h1 : v.valuation F x ≠ 1 := by
    intro h1
    exact h (by simp [projectiveVanishingOrder, h1])
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact Or.inr (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, hlt⟩)
  · exact Or.inl hgt

theorem finite_vanishing_order_support : FiniteVanishingOrderSupport := by
  intro F _ _ x hx
  exact ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset
    fun _ hWitness => mem_support_union_inv_of_order_ne_zero hx hWitness

end ArithmeticCore.ProjectiveVanishingOrders
