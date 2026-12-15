/- Reading edition
Derives the target holomorphy property from the global Artin statement, apparently by
treating analytic order at a point as an additive invariant of representations.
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
  have hProp : isAdditiveRepInvariant N := by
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
  obtain ⟨W, _, _, _, τ, hτ⟩ := exists_representing_rep hProp
  refine ⟨W, inferInstance, inferInstance, inferInstance, τ, ?_, ?_⟩
  · intro V _ _ _ ρ P hP f hf hFixes2
    rw [hN V ρ f (entireModel_of_euler_product ρ P hP f hf hFixes2), hτ]
  · intro M Z hMem hFixes
    rw [hN _ _ Z (dedekindZeta_entire_model M Z hMem hFixes), hτ, finrank_invariants_permutation_hom_eq]

end

end ZetaTheory.ArtinHolomorphy3
