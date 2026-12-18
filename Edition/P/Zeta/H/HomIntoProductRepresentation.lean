/- Reading edition
P.M27406 · Why does dim Hom_G(ρ, ∏_i σ_i) split as a sum over the factors?

In project-zeros (namespace ZetaTheory.ArtinHolomorphy3, w920300.w842245), under
`variable {G : Type} [Group G] [Fintype G]` (source line 13), P.M64843 (line 3) defines the
coordinatewise product representation `piRepresentation` (w121098) on `∀ i, E i` for a family
`σ : ∀ i, Representation ℂ G (E i)` with `ι, V : Type` and `E : ι → Type` carrying
`[AddCommGroup]` and `[Module ℂ]`.

1. Coordinatewise evaluation (namespace `PiHomInvariants`, w922176, source lines 15–48):
   `piRepresentation_apply` (w817260, lines 17–19) records `piRepresentation σ g x i = σ i g (x i)`
   by `rfl`.
2. Linear equivalence without finiteness hypotheses: `piInvariantHomEquiv` (w194265, source lines
   21–46) requires neither `Fintype ι` nor `FiniteDimensional` on `V` or any `E i`, and builds
     (ρ.linHom (piRepresentation σ)).invariants ≃ₗ[ℂ] ∀ i, (ρ.linHom (σ i)).invariants
   directly on `.linHom.invariants` (without passing through `IntertwiningMap`). The forward map
   (lines 25–29) sends `f` to `i ↦ LinearMap.proj i ∘ₗ f.1`, deriving `G`-invariance at `v` and
   coordinate `i` from `f.2 g` via `congrArg` and `piRepresentation_apply`. The inverse (lines
   30–34) sends `F` to `LinearMap.pi (fun i => (F i).1)`, checking `G`-invariance coordinatewise
   from `(F i).2 g`. Linearity (`map_add'`, `map_smul'`) and `left_inv`/`right_inv` (lines 35–46)
   hold by `funext` (or `ext v i` at lines 41–43) and `rfl`.
3. Dimension sum over a finite index type: `finrank_hom_pi_invariants` (w944115, source lines
   50–55) adds `[FiniteDimensional ℂ V]`, `[Fintype ι]`, and `[∀ i, FiniteDimensional ℂ (E i)]`,
   and proves
     Module.finrank ℂ (ρ.linHom (piRepresentation σ)).invariants
       = ∑ i, Module.finrank ℂ (ρ.linHom (σ i)).invariants
   by rewriting with `(piInvariantHomEquiv ρ σ).finrank_eq` and `Module.finrank_pi_fintype`
   (line 55).

Small-case check and boundaries: for `ι = Fin 0`, `∀ i : Fin 0, E i` is `0`-dimensional and the
empty sum gives `0 = 0`; similarly if `V = 0`, both sides are `0`. For `G = 1`, `V = ℂ`,
`ι = Fin 2`, `E 0 = ℂ`, `E 1 = ℂ²`, the identity reads `3 = 1 + 2`. For an infinite index type
such as `ι = ℕ`, `piInvariantHomEquiv` still holds, whereas `Module.finrank_pi_fintype` requires
`[Fintype ι]` and finite-dimensionality of `V` and every `E i`.

Imported only by P.M09766 (AdditiveInvariantsAreHomDimensions), which applies
`finrank_hom_pi_invariants` twice to the nested product `∀ j : Fin k, Fin (a j) → E j` (including
`Fin 0` blocks whenever `a j = 0`).

Warning: the namespace `ArtinHolomorphy3` states no Artin holomorphy result in this
file. The contents are the product representation invariants above.
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

namespace PiHomInvariants

theorem piRepresentation_apply {ι : Type} {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    (σ : ∀ i, Representation ℂ G (E i)) (g : G) (x : ∀ i, E i) (i : ι) :
    piRepresentation σ g x i = σ i g (x i) := rfl

def piInvariantHomEquiv {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] (ρ : Representation ℂ G V)
    (σ : ∀ i, Representation ℂ G (E i)) :
    (ρ.linHom (piRepresentation σ)).invariants ≃ₗ[ℂ] ∀ i, (ρ.linHom (σ i)).invariants where
  toFun f i := ⟨LinearMap.proj i ∘ₗ f.1, fun g => by
    ext v
    have h := congrArg (fun F : V →ₗ[ℂ] (∀ j, E j) => F v i) (f.2 g)
    simpa only [Representation.linHom_apply, LinearMap.comp_apply, piRepresentation_apply,
      LinearMap.proj_apply] using h⟩
  invFun F := ⟨LinearMap.pi fun i => (F i).1, fun g => by
    ext v i
    have h := congrArg (fun F' : V →ₗ[ℂ] E i => F' v) ((F i).2 g)
    simpa only [Representation.linHom_apply, LinearMap.comp_apply, piRepresentation_apply,
      LinearMap.pi_apply] using h⟩
  map_add' f f' := by
    funext i
    rfl
  map_smul' c f := by
    funext i
    rfl
  left_inv f := by
    ext v i
    rfl
  right_inv F := by
    funext i
    rfl

end PiHomInvariants

theorem finrank_hom_pi_invariants {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)] (ρ : Representation ℂ G V)
    (σ : ∀ i, Representation ℂ G (E i)) :
    Module.finrank ℂ (ρ.linHom (piRepresentation σ)).invariants =
      ∑ i, Module.finrank ℂ (ρ.linHom (σ i)).invariants := by
  rw [(PiHomInvariants.piInvariantHomEquiv ρ σ).finrank_eq, Module.finrank_pi_fintype]

end

end ZetaTheory.ArtinHolomorphy3
