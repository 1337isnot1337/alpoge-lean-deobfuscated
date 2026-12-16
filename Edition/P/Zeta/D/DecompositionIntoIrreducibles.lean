/- Reading edition
P.M94837 · Decomposing a representation into finitely many irreducibles

project-zeros · imports `P.M64843` (`P.Zeta.A.ArtinEntireModelsAndRepInvariants`, source line 3)
and `P.M83032` (`P.Zeta.R.ReducibleRepresentationSplitting`, source line 4).

1. Bundled helpers in `ZetaTheory.ArtinHolomorphy3.Decomposition2` (`v628191`, source lines 8–90).
   The section assumes `{G : Type} [Group G]` (12); `[Fintype G]` is added only on
   `exists_equiv_sum_irreducible` (66).
   · `FiniteDimensionalRepresentation` (`w558414`, 14–19; instance attributes on line 21): bundles
     `E : Type`, its `AddCommGroup`, `Module ℂ` and `FiniteDimensional ℂ` instances, and
     `σ : Representation ℂ G E` so finite families can be indexed by `Fin k`.
   · `equiv_empty_pi_of_subsingleton` (`w873804`, 23–27): for `[Subsingleton V]` (without
     `[FiniteDimensional ℂ V]` or `[Fintype G]`) and any `P : Fin 0 → ...`, gives
     `Nonempty (ρ.Equiv (piRepresentation fun j => (P j).σ))` via `LinearEquiv.ofSubsingleton`.
   · `equiv_single_pi` (`w919891`, 29–39): for `[FiniteDimensional ℂ V]` (without `[Fintype G]`),
     equates `ρ` with the `Fin 1` product `piRepresentation` via `x ↦ (fun _ => x)` and `f ↦ f 0`.
   · `equiv_pi_append` (`w945671`, 41–64): without `[Fintype G]` or `[FiniteDimensional]` on
     `V, V₁, V₂`, lifts `ρ.Equiv (ρ₁.prod ρ₂)` and `Fin k₁`-, `Fin k₂`-product decompositions of
     `ρ₁, ρ₂` to a `Fin (k₁ + k₂)` decomposition indexed by `Sum.elim P₁ P₂ ∘ finSumFinEquiv.symm`,
     composing `prodCongr`, `LinearEquiv.sumPiEquivProdPi.symm` and `LinearEquiv.piCongrLeft`
     (47–50) and checking equivariance coordinatewise (51–64).
   · `exists_equiv_sum_irreducible` (`w302418`, 66–86): assumes `[Fintype G]`, `n : ℕ`,
     `[FiniteDimensional ℂ V]` and `Module.finrank ℂ V = n`. By `Nat.strong_induction_on n`
     (71–72), returns `k = 0` when `Subsingleton V` (74–75), `k = 1` when `ρ.IsIrreducible`
     (76–77), and otherwise splits `ρ` via `exists_proper_decomposition_of_not_irreducible`
     (`P.M83032`, 78), applies the induction hypothesis to both strictly smaller-dimensional
     factors (79–80), and concatenates via `equiv_pi_append` (81–86).

2. Exported unbundled wrapper in `ZetaTheory.ArtinHolomorphy3` (source lines 92–110).
   · `exists_irreducible_decomposition2` (`w985761`, 100–106): for `{G : Type} [Group G]
     [Fintype G]` (98) and any finite-dimensional complex representation `ρ` on `V : Type`,
     unpacks `exists_equiv_sum_irreducible` at `n = Module.finrank ℂ V` into `k : ℕ`,
     `E : Fin k → Type`, instances, and irreducible `σ : ∀ j, Representation ℂ G (E j)` with
     `Nonempty (ρ.Equiv (piRepresentation σ))`. `k` is `0` when `V` is trivial, and the factors
     `σ j` need not be pairwise non-isomorphic. Called by `P.M04028`.
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants
public import P.Zeta.R.ReducibleRepresentationSplitting

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3.Decomposition2

noncomputable section

variable {G : Type} [Group G]

structure FiniteDimensionalRepresentation (G : Type) [Group G] where
  E : Type
  [addCommGroup : AddCommGroup E]
  [module : Module ℂ E]
  [finiteDimensional : FiniteDimensional ℂ E]
  σ : Representation ℂ G E

attribute [instance] FiniteDimensionalRepresentation.addCommGroup FiniteDimensionalRepresentation.module FiniteDimensionalRepresentation.finiteDimensional

theorem equiv_empty_pi_of_subsingleton {V : Type} [AddCommGroup V] [Module ℂ V] [Subsingleton V]
    (ρ : Representation ℂ G V) (P : Fin 0 → FiniteDimensionalRepresentation G) :
    Nonempty (ρ.Equiv (piRepresentation fun j => (P j).σ)) :=
  ⟨Representation.Equiv.mk (LinearEquiv.ofSubsingleton V (∀ j, (P j).E))
    fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _⟩

theorem equiv_single_pi {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    Nonempty (ρ.Equiv (piRepresentation fun _ : Fin 1 => (FiniteDimensionalRepresentation.mk V ρ).σ)) := by
  let e : V ≃ₗ[ℂ] (Fin 1 → V) :=
    { toFun := fun x _ => x
      invFun := fun f => f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun j => by fin_cases j; rfl }
  exact ⟨Representation.Equiv.mk e fun _ => LinearMap.ext fun _ => funext fun _ => rfl⟩

theorem equiv_pi_append {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁]
    [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] (ρ : Representation ℂ G V)
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) {k₁ k₂ : ℕ}
    (P₁ : Fin k₁ → FiniteDimensionalRepresentation G) (P₂ : Fin k₂ → FiniteDimensionalRepresentation G) (e : ρ.Equiv (ρ₁.prod ρ₂))
    (e₁ : ρ₁.Equiv (piRepresentation fun j => (P₁ j).σ)) (e₂ : ρ₂.Equiv (piRepresentation fun j => (P₂ j).σ)) :
    Nonempty (ρ.Equiv (piRepresentation fun j => (Sum.elim P₁ P₂ (finSumFinEquiv.symm j)).σ)) := by
  let L : V ≃ₗ[ℂ] ∀ j, (Sum.elim P₁ P₂ (finSumFinEquiv.symm j)).E :=
    e.toLinearEquiv ≪≫ₗ (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv) ≪≫ₗ
      (LinearEquiv.sumPiEquivProdPi ℂ (Fin k₁) (Fin k₂) fun s => (Sum.elim P₁ P₂ s).E).symm ≪≫ₗ
      (LinearEquiv.piCongrLeft ℂ (fun s => (Sum.elim P₁ P₂ s).E) finSumFinEquiv.symm).symm
  refine ⟨Representation.Equiv.mk L fun g => LinearMap.ext fun x => funext fun j => ?_⟩
  have h := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x
  have h₁ := Representation.IntertwiningMap.isIntertwining _ _ e₁.toIntertwiningMap g (e x).1
  have h₂ := Representation.IntertwiningMap.isIntertwining _ _ e₂.toIntertwiningMap g (e x).2
  change (LinearEquiv.sumPiEquivProdPi ℂ (Fin k₁) (Fin k₂) fun s => (Sum.elim P₁ P₂ s).E).symm
      (e₁ (e (ρ g x)).1, e₂ (e (ρ g x)).2) (finSumFinEquiv.symm j) =
    (Sum.elim P₁ P₂ (finSumFinEquiv.symm j)).σ g
      ((LinearEquiv.sumPiEquivProdPi ℂ (Fin k₁) (Fin k₂) fun s => (Sum.elim P₁ P₂ s).E).symm
        (e₁ (e x).1, e₂ (e x).2) (finSumFinEquiv.symm j))
  simp only [Representation.Equiv.coe_toIntertwiningMap] at h h₁ h₂
  have hp : (ρ₁.prod ρ₂) g (e x) = (ρ₁ g (e x).1, ρ₂ g (e x).2) := rfl
  rw [h, hp, h₁, h₂]
  generalize finSumFinEquiv.symm j = s
  rcases s with i | i <;> rfl

theorem exists_equiv_sum_irreducible [Fintype G] (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n →
      ∃ (k : ℕ) (P : Fin k → FiniteDimensionalRepresentation G), (∀ j, (P j).σ.IsIrreducible) ∧
        Nonempty (ρ.Equiv (piRepresentation fun j => (P j).σ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hn
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, Fin.elim0, fun j => j.elim0, equiv_empty_pi_of_subsingleton ρ _⟩
  by_cases hirr : ρ.IsIrreducible
  · exact ⟨1, fun _ => FiniteDimensionalRepresentation.mk V ρ, fun _ => hirr, equiv_single_pi ρ⟩
  obtain ⟨V₁, V₂, _, _, _, _, _, _, ρ₁, ρ₂, hd₁, hd₂, ⟨e⟩⟩ := exists_proper_decomposition_of_not_irreducible ρ hirr
  obtain ⟨k₁, P₁, hi₁, ⟨e₁⟩⟩ := ih _ (hn ▸ hd₁) V₁ ρ₁ rfl
  obtain ⟨k₂, P₂, hi₂, ⟨e₂⟩⟩ := ih _ (hn ▸ hd₂) V₂ ρ₂ rfl
  refine ⟨k₁ + k₂, fun j => Sum.elim P₁ P₂ (finSumFinEquiv.symm j), fun j => ?_,
    equiv_pi_append ρ ρ₁ ρ₂ P₁ P₂ e e₁ e₂⟩
  show (Sum.elim P₁ P₂ (finSumFinEquiv.symm j)).σ.IsIrreducible
  generalize finSumFinEquiv.symm j = s
  rcases s with i | i
  exacts [hi₁ i, hi₂ i]

end

end ZetaTheory.ArtinHolomorphy3.Decomposition2

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem exists_irreducible_decomposition2 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ (k : ℕ) (E : Fin k → Type) (_ : ∀ j, AddCommGroup (E j)) (_ : ∀ j, Module ℂ (E j))
      (_ : ∀ j, FiniteDimensional ℂ (E j)) (σ : ∀ j, Representation ℂ G (E j)),
      (∀ j, (σ j).IsIrreducible) ∧ Nonempty (ρ.Equiv (piRepresentation σ)) := by
  obtain ⟨k, P, hirr, he⟩ := Decomposition2.exists_equiv_sum_irreducible _ V ρ rfl
  exact ⟨k, fun j => (P j).E, fun j => inferInstance, fun j => inferInstance, fun j => inferInstance,
    fun j => (P j).σ, hirr, he⟩

end

end ZetaTheory.ArtinHolomorphy3
