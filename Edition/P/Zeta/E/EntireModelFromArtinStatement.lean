/- Reading edition
Assuming the global meromorphy statement, produces for each Galois representation an
entire model whose pole order equals the dimension of invariants.
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants
public import P.Zeta.E.EntireModelFromEulerProduct

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem exists_entireModel_of_statement (h : artinMeromorphyStatement) [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) :
    ∃ f : ℂ → ℂ, isEntireArtinModel (representationTrace ρ) (Module.finrank ℂ ρ.invariants) f := by
  obtain ⟨hex, hPart⟩ := h K L V ρ
  choose P hP using hex
  obtain ⟨f, hfd, hfSpec⟩ := hPart P hP
  exact ⟨f, entireModel_of_euler_product ρ P hP f hfd hfSpec⟩

end

end ZetaTheory.ArtinHolomorphy3
