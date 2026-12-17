/- Reading edition
P.M89108 · Why is dim Hom_G(−, τ) additive in direct sums and invariant under isomorphism?

In project-zeros (namespace ZetaTheory.ArtinHolomorphy3, w920300.w842245), under
`variable {G : Type} [Group G] [Fintype G]` (source line 14), let `ρ`, `σ`, `τ` be complex
representations of `G` on `V, W, U : Type` (each with `[AddCommGroup]` and `[Module ℂ]`), with
`ρ.prod σ` acting on `V × W`. Two linear equivalences need no finite-dimensionality, and two
`finrank` corollaries add `[FiniteDimensional ℂ]` on `V`, `W`, and `U`.

1. Splitting a direct-sum domain: `prodIntertwiningEquiv` (w055034, source lines 16–35) constructs
     IntertwiningMap (ρ.prod σ) τ ≃ₗ[ℂ] IntertwiningMap ρ τ × IntertwiningMap σ τ.
   The forward map (line 20) sends `f` to `(f.comp inl, f.comp inr)`; the inverse (line 23) sends
   `p` to `p.1.comp fst + p.2.comp snd`. Linearity is at lines 21–22; `left_inv` (lines 24–28)
   rewrites `f (v.1, 0) + f (0, v.2) = f v` via `← map_add` and `simp`; `right_inv` (lines 29–35)
   simplifies `p.1 v + p.2 0 = p.1 v` and `p.1 0 + p.2 v = p.2 v`.
2. Transport in the domain: `intertwiningEquivOfEquiv` (w833376, source lines 37–52) takes
   `e : ρ.Equiv σ` and builds `IntertwiningMap ρ τ ≃ₗ[ℂ] IntertwiningMap σ τ` by precomposing with
   `e.symm.toIntertwiningMap` (line 41), with inverse `f ↦ f.comp e.toIntertwiningMap` (line 44).
   Linearity is at lines 42–43; `left_inv` and `right_inv` (lines 45–52) use `symm_apply_apply` and
   `apply_symm_apply`. (Contrast P.M08450, which post-composes in the codomain.)
3. Additivity of dimension: `finrank_hom_prod_invariants` (w885496, source lines 54–63) proves
     finrank ℂ ((ρ.prod σ).linHom τ).invariants
       = finrank ℂ (ρ.linHom τ).invariants + finrank ℂ (σ.linHom τ).invariants
   by converting all three invariant spaces via `invariantsEquivIntertwiningMap` (lines 60–62),
   applying `(prodIntertwiningEquiv ρ σ τ).finrank_eq` (line 62), and closing with
   `Module.finrank_prod` (line 63).
4. Invariance of dimension: `finrank_hom_invariants_of_equiv` (w024137, source lines 65–71) proves
   `finrank ℂ (ρ.linHom τ).invariants = finrank ℂ (σ.linHom τ).invariants` given `e : ρ.Equiv σ`,
   combining `invariantsEquivIntertwiningMap` (lines 70–71) with `intertwiningEquivOfEquiv`
   (line 71).

Small-case check and boundaries: for `G = 1` with `dim V = 1`, `dim W = 2`, `dim U = 2`, the
identity gives `6 = 2 + 4`; if `V = 0`, it gives `4 = 0 + 4`; if `U = 0`, `0 = 0 + 0`. Dropping
`FiniteDimensional` breaks step 3 because `Module.finrank` returns `0` on infinite-dimensional
spaces (for `G = 1`, `V = ℕ →₀ ℂ`, `W = U = ℂ`, `0 ≠ 0 + 1`). Note `w024137` takes an explicit
`e : ρ.Equiv σ`, whereas `isAdditiveRepInvariant` (P.M64843) takes `Nonempty (ρ.Equiv σ)`.

Imported only by P.M09766 (AdditiveInvariantsAreHomDimensions), which combines both `finrank`
theorems to prove `isAdditive_finrank_hom`.

Warning: the namespace `ArtinHolomorphy3` states no Artin or holomorphy result. The contents
are the representation Hom dimension results above.
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section


open NumberField IsDedekindDomain Representation

variable {G : Type} [Group G] [Fintype G]

def prodIntertwiningEquiv {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (τ : Representation ℂ G U) :
    IntertwiningMap (ρ.prod σ) τ ≃ₗ[ℂ] IntertwiningMap ρ τ × IntertwiningMap σ τ where
  toFun f := (f.comp (IntertwiningMap.inl ℂ ρ σ), f.comp (IntertwiningMap.inr ℂ ρ σ))
  map_add' f g := Prod.ext (IntertwiningMap.comp_add ..) (IntertwiningMap.comp_add ..)
  map_smul' a f := Prod.ext (IntertwiningMap.smul_comp ..) (IntertwiningMap.smul_comp ..)
  invFun p := p.1.comp (IntertwiningMap.fst ℂ ρ σ) + p.2.comp (IntertwiningMap.snd ℂ ρ σ)
  left_inv f := by
    refine IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    change f (v.1, 0) + f (0, v.2) = f v
    rw [← map_add]
    simp
  right_inv p := by
    refine Prod.ext (IntertwiningMap.ext (LinearMap.ext fun v => ?_))
      (IntertwiningMap.ext (LinearMap.ext fun v => ?_))
    · change p.1 v + p.2 0 = p.1 v
      simp
    · change p.1 0 + p.2 v = p.2 v
      simp

def intertwiningEquivOfEquiv {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (τ : Representation ℂ G U) (e : ρ.Equiv σ) :
    IntertwiningMap ρ τ ≃ₗ[ℂ] IntertwiningMap σ τ where
  toFun f := f.comp e.symm.toIntertwiningMap
  map_add' f g := IntertwiningMap.comp_add ..
  map_smul' a f := IntertwiningMap.smul_comp ..
  invFun f := f.comp e.toIntertwiningMap
  left_inv f := by
    refine IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    change f (e.symm (e v)) = f v
    rw [Representation.Equiv.symm_apply_apply]
  right_inv f := by
    refine IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    change f (e (e.symm v)) = f v
    rw [Representation.Equiv.apply_symm_apply]

theorem finrank_hom_prod_invariants {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (τ : Representation ℂ G U) :
    Module.finrank ℂ ((ρ.prod σ).linHom τ).invariants =
      Module.finrank ℂ (ρ.linHom τ).invariants + Module.finrank ℂ (σ.linHom τ).invariants := by
  rw [(invariantsEquivIntertwiningMap (ρ.prod σ) τ).finrank_eq,
    (invariantsEquivIntertwiningMap ρ τ).finrank_eq,
    (invariantsEquivIntertwiningMap σ τ).finrank_eq, (prodIntertwiningEquiv ρ σ τ).finrank_eq,
    Module.finrank_prod]

theorem finrank_hom_invariants_of_equiv {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (τ : Representation ℂ G U) (e : ρ.Equiv σ) :
    Module.finrank ℂ (ρ.linHom τ).invariants = Module.finrank ℂ (σ.linHom τ).invariants := by
  rw [(invariantsEquivIntertwiningMap ρ τ).finrank_eq,
    (invariantsEquivIntertwiningMap σ τ).finrank_eq, (intertwiningEquivOfEquiv τ e).finrank_eq]

end

end ZetaTheory.ArtinHolomorphy3
