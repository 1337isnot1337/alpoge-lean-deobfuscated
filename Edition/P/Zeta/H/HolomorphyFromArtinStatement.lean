/- Reading edition
P.M94670 · How does artinMeromorphyStatement yield a representation realizing zeta vanishing orders?

In namespace ZetaTheory.ArtinHolomorphy3 (w920300.w842245, project-zeros),
holomorphy_of_artinStatement (w425514, source lines 21–62) proves
  artinMeromorphyStatement → dedekindZeroOrderRealization
(w165825 from P.M58662; w507275 from P.M66740). Despite the module and theorem names, the
conclusion is dedekindZeroOrderRealization, not artinHolomorphyStatement. Fix a Galois extension
of number fields K, L : Type and s₀ : ℂ; the hypothesis s₀ ≠ 1 in dedekindZeroOrderRealization
is discarded immediately with _ (source line 22), so the proof works verbatim at s₀ = 1.

1. Define an ℕ-valued order invariant (source lines 24–33). Set N : RepInvariant (L ≃ₐ[K] L)
   (w432428) by N V ρ := (analyticOrderAt (Classical.choose
   (exists_entireModel_of_statement h ρ)) s₀).toNat (w512227, from P.M20033). Prove hN
   (lines 26–33): for any entire model f of (representationTrace ρ, Module.finrank ℂ
   ρ.invariants) (w064071, w682963), f equals the chosen witness by entireModel_unique (w685783,
   P.M59052) and analyticOrderAt f s₀ ≠ ⊤ by analyticOrder_ne_top_of_ne_zero (v796581, P.M59052),
   so analyticOrderAt f s₀ = (N V ρ : ℕ∞).
2. Verify additivity (hAdditive : isAdditiveRepInvariant N, w081924, w588024, source lines 34–56).
   - Equivalence invariance (lines 36–44): for e : ρ.Equiv ρ', trace_and_finrank_of_equiv
     (w020089, P.M71743) equates traces and invariant dimensions, so the chosen entire model for
     ρ is also an entire model for ρ', giving N V ρ = N V' ρ' via hN.
   - Product additivity (lines 45–56): for ρ and σ, trace_and_finrank_prod (w739834, P.M71743)
     and entireModel_mul (w268272, P.M00764) make the pointwise product of their chosen models an
     entire model for ρ.prod σ; hN and analyticOrderAt_mul give
     N (V × W) (ρ.prod σ) = N V ρ + N W σ (dropping from ℕ∞ to ℕ by exact_mod_cast).
3. Represent N as a Hom-invariant dimension (source line 57). Apply exists_representing_rep
   (w159497, from P.M09766) to hAdditive to obtain a finite-dimensional complex representation (W, τ)
   of L ≃ₐ[K] L (depending on K, L, and s₀) with N V ρ = Module.finrank ℂ (ρ.linHom τ).invariants
   for every finite-dimensional ρ on V : Type.
4. Discharge both clauses of dedekindZeroOrderRealization (source lines 58–62).
   - Artin L-functions (lines 59–60): given ρ, valid local factors P, and entire f satisfying the
     Euler-product hypothesis hfEulerProd (w728137), entireModel_of_euler_product (w998290,
     P.M53651) produces an entire model, and hN with hτ match analyticOrderAt f s₀ to
     Module.finrank ℂ (ρ.linHom τ).invariants.
   - Dedekind zeta functions (lines 61–62): given M : IntermediateField K L and entire Z
     (hZEntire, w512847) agreeing with (s - 1) * dedekindZeta M s for 1 < s.re (hZEqDedekind,
     w146146), dedekindZeta_entire_model (w262361, P.M47490) gives an entire model for the coset
     representation on (L ≃ₐ[K] L) ⧸ M.fixingSubgroup, and hN, hτ, and
     finrank_invariants_permutation_hom_eq (w460524, P.M61199) match analyticOrderAt Z s₀ to
     Module.finrank ℂ (Representation.invariants (τ.comp M.fixingSubgroup.subtype)).

The hypothesis artinMeromorphyStatement is used solely via exists_entireModel_of_statement h (in
steps 1–2) so every finite-dimensional ρ of L ≃ₐ[K] L gets an entire model (making N ℕ-valued).

Small cases. For K = L = ℚ and s₀ = 2, every entire model is exp(...) * (2 - 1) ^ m ≠ 0 at 2, so
N V ρ = 0 for all ρ, matching W = 0. For any K, L, s₀ and V = 0, the unique entire model is
f = 1, giving N 0 ρ = 0 = Module.finrank ℂ (ρ.linHom τ).invariants.

This module sits outside all 56 entry trees: Statements.ArtinHolomorphyProved uses
P.Zeta.C.ClosedArtinHolomorphy (P.M13623), while P.M94670 is imported directly only by P.M35230
(P.Zeta.Z.ZetaOrdersAsInvariantDimensions, which supplies h from P.M13623) and transitively by
P.M58431 (P.Analytic.F.FiveModuleImportCollection).
-/

module

public import P.Zeta.D.DedekindZeroOrderRepresentation
public import P.Zeta.E.EntireModelFromEulerProduct
public import P.Zeta.E.EntireModelFromArtinStatement
public import P.Zeta.U.UniquenessOfEntireArtinModel
public import P.Zeta.P.ProductOfEntireArtinModels
public import P.Zeta.I.InvariantsOfDirectSums
public import P.Zeta.A.AdditiveInvariantsAreHomDimensions
public import P.Zeta.F.FrobeniusReciprocityForCosets
public import P.Zeta.I.InducedPermutationCharacters

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

theorem holomorphy_of_artinStatement (h : artinMeromorphyStatement) : dedekindZeroOrderRealization := by
  intro K L _ _ _ _ _ _ s₀ _
  classical
  let N : RepInvariant (L ≃ₐ[K] L) := fun V _ _ _ ρ =>
    (analyticOrderAt (Classical.choose (exists_entireModel_of_statement h ρ)) s₀).toNat
  have hN : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V) (f : ℂ → ℂ),
      isEntireArtinModel (representationTrace ρ) (Module.finrank ℂ ρ.invariants) f →
        analyticOrderAt f s₀ = (N V ρ : ℕ∞) := by
    intro V _ _ _ ρ f hf
    have h1 := Classical.choose_spec (exists_entireModel_of_statement h ρ)
    rw [entireModel_unique hf h1]
    exact (ENat.coe_toNat (analyticOrder_ne_top_of_ne_zero h1 s₀)).symm
  have hAdditive : isAdditiveRepInvariant N := by
    refine ⟨?_, ?_⟩
    · intro V V' _ _ _ _ _ _ ρ ρ' ⟨e⟩
      obtain ⟨hc, hm⟩ := trace_and_finrank_of_equiv ρ ρ' e
      have key : ∀ f, isEntireArtinModel (representationTrace ρ) (Module.finrank ℂ ρ.invariants) f →
          isEntireArtinModel (representationTrace ρ') (Module.finrank ℂ ρ'.invariants) f := fun f hf => by
        rw [hc, hm] at hf
        exact hf
      have h2 := hN V' ρ' _ (key _ (Classical.choose_spec (exists_entireModel_of_statement h ρ)))
      change (analyticOrderAt (Classical.choose (exists_entireModel_of_statement h ρ)) s₀).toNat = N V' ρ'
      rw [h2, ENat.toNat_coe]
    · intro V W _ _ _ _ _ _ ρ σ
      have h1 := Classical.choose_spec (exists_entireModel_of_statement h ρ)
      have h2 := Classical.choose_spec (exists_entireModel_of_statement h σ)
      obtain ⟨hc, hm⟩ := trace_and_finrank_prod ρ σ
      have h3 : isEntireArtinModel (representationTrace (ρ.prod σ)) (Module.finrank ℂ (ρ.prod σ).invariants)
          (Classical.choose (exists_entireModel_of_statement h ρ) * Classical.choose (exists_entireModel_of_statement h σ)) := by
        rw [hc, hm]
        exact entireModel_mul h1 h2
      have h4 := hN (V × W) (ρ.prod σ) _ h3
      rw [analyticOrderAt_mul (h1.1.analyticAt s₀) (h2.1.analyticAt s₀), hN V ρ _ h1,
        hN W σ _ h2] at h4
      exact_mod_cast h4.symm
  obtain ⟨W, _, _, _, τ, hτ⟩ := exists_representing_rep hAdditive
  refine ⟨W, inferInstance, inferInstance, inferInstance, τ, ?_, ?_⟩
  · intro V _ _ _ ρ P hP f hf hfEulerProd
    rw [hN V ρ f (entireModel_of_euler_product ρ P hP f hf hfEulerProd), hτ]
  · intro M Z hZEntire hZEqDedekind
    rw [hN _ _ Z (dedekindZeta_entire_model M Z hZEntire hZEqDedekind), hτ, finrank_invariants_permutation_hom_eq]

end

end ZetaTheory.ArtinHolomorphy3
