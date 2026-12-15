/- Reading edition
Shows that a nonzero intertwiner from an irreducible representation into a product of
irreducibles forces it to be isomorphic to one of the factors.
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem exists_isomorphic_factor_of_ne_zero {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)]
    (ρ : Representation ℂ G V) (σ : ∀ i, Representation ℂ G (E i)) (hρ : ρ.IsIrreducible)
    (hσ : ∀ i, (σ i).IsIrreducible) (f : Representation.IntertwiningMap ρ (piRepresentation σ)) (hf : f ≠ 0) :
    ∃ i, Nonempty (ρ.Equiv (σ i)) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, LinearMap.proj i ∘ₗ f.toLinearMap ≠ 0 := by
    by_contra h
    push_neg at h
    apply hf
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    funext i
    exact LinearMap.congr_fun (h i) v
  let componentMap : Representation.IntertwiningMap ρ (σ i) :=
    (LinearMap.proj i ∘ₗ f.toLinearMap).intertwiningMap_of_isIntertwiningMap ρ (σ i) (by
      intro g v
      have hg := LinearMap.congr_fun (f.isIntertwining' g) v
      change f.toLinearMap (ρ g v) i = σ i g (f.toLinearMap v i)
      exact congrFun hg i)
  haveI := hρ
  haveI := hσ i
  rcases Representation.IsIrreducible.bijective_or_eq_zero componentMap with hb | h0
  · exact ⟨i, ⟨componentMap.ofBijective hb⟩⟩
  · exact absurd (congrArg Representation.IntertwiningMap.toLinearMap h0) hi

end

end ZetaTheory.ArtinHolomorphy3
