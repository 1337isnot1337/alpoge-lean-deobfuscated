/- Reading edition
Computes the sum of basis degrees of a lattice basis and integrality of polynomials in t,
then combines basis, trace dual and place results to derive a genus lower bound from a
power relation.
-/

module

public import P.Consequences.H.HyperellipticSquareProductReduction

@[expose] public section

namespace ArithmeticResults.HyperellipticHeights

open Module Polynomial IntermediateField
open ArithmeticResults.Curves2 ArithmeticResults.ConjugateSquareBounds

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma sum_degrees_eq (𝓑 : IntegralBasisData k K) :
    ∑ l, 𝓑.d l = Fintype.card 𝓑.Index2 + 𝓑.m := by
  have h : ∀ i : Fin 𝓑.m, 𝓑.d i.succ = (𝓑.d i.succ - 1) + 1 := fun i =>
    (Nat.sub_add_cancel (𝓑.d_pos _ (Fin.succ_ne_zero i))).symm
  rw [Fintype.card_sigma, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fintype.card_fin, 𝓑.d_zero]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
  simp

private lemma aeval_isIntegral_adjoin (t : K) (p : k[X]) :
    IsIntegral (Algebra.adjoin k {t}) (aeval t p) :=
  isIntegral_algebraMap (x := (⟨aeval t p, aeval_mem_adjoin_singleton k t⟩ : Algebra.adjoin k {t}))

theorem genus_lower_bound_assembly : EllipticObstructionReduction := by
  classical
  intro hsmooth hForms hdisc hSecondAux k K _ _ _ _ t A hK ht hA hRam
  obtain ⟨𝓑, rfl, hSmooth⟩ := hsmooth k K hK t ht
  obtain ⟨hω, Δ, hΔ, hDeltaDegree, hc⟩ := hdisc k K 𝓑
  have hFormsApplied := (hForms k K 𝓑).2.2.2.1 hSmooth
  have hfin : FiniteDimensional k⟮𝓑.t⟯ K := 𝓑.ω.finiteDimensional_of_finite
  have hDeltaVanishes : ∀ c ∈ A, Δ.eval c = 0 := by
    intro c hc'
    obtain ⟨O, y, hO, hy, hRamAtPoint⟩ := hRam c hc'
    refine hSecondAux k K 𝓑.t Δ ht hfin (fun s hs => ?_) c O y hO hy hRamAtPoint
    obtain ⟨c, hsum⟩ := hc s fun l => hs _ (hω l)
    rw [hsum]
    exact IsIntegral.sum _ fun l _ => (aeval_isIntegral_adjoin _ _).mul (hω l)
  have hcard : A.card ≤ Δ.natDegree := by
    refine (Finset.card_le_card fun c hc' => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' Δ))
    exact Multiset.mem_toFinset.2 ((mem_roots hΔ).2 (hDeltaVanishes c hc'))
  rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at hA
  have := sum_degrees_eq 𝓑
  omega

end ArithmeticResults.HyperellipticHeights
