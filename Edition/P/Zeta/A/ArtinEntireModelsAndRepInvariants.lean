/- Reading edition
P.M64843 · Entire Artin models, additive invariants and product representations

project-zeros · `ZetaTheory.ArtinHolomorphy3` (`w920300.w842245`, source line 12).
Defines the four foundational predicates and constructions for the `ArtinHolomorphy3` chain.
Publicly imports `P.M58662` (`P.Zeta.A.ArtinLFunctionStatements`, line 3; re-exported without
direct use in this file's body) and `P.M82919` (`P.Zeta.A.ArtinLogSeriesData`, line 4, supplying
`artinLogSeries`, `w258296`). No theorems are proved here beyond the monoid-homomorphism axioms
for `piRepresentation`. All four declarations are used by downstream `project-zeros` modules.

1. `isEntireArtinModel` (`w064071`, source lines 20–21).
   For number fields `K, L : Type` with `[Algebra K L]` (line 18; `IsGalois K L` is not assumed),
   `φ : (L ≃ₐ[K] L) → ℂ`, `m : ℕ`, and `f : ℂ → ℂ`, states that `f` is entire
   (`Differentiable ℂ f`) and satisfies
     f s = Complex.exp (artinLogSeries φ s) * (s - 1) ^ m
   for every `s : ℂ` with `1 < s.re`. Note that `φ` is not assumed to be a class function, the
   exponent `m` is a natural number (nonnegative), and the definition imposes no nonvanishing
   condition on `f 1`.

2. `RepInvariant` (`w432428`, source lines 23–24).
   For any `G : Type` with `[Group G]` (not assumed finite), the `Type 1` of assignments mapping
   every finite-dimensional complex representation `ρ : Representation ℂ G V` (`V : Type`) to `ℕ`.

3. `isAdditiveRepInvariant` (`w588024`, source lines 26–32).
   For `N : RepInvariant G`, requires:
   · isomorphism invariance: `Nonempty (ρ.Equiv ρ') → N V ρ = N V' ρ'` (27–29);
   · additivity on binary products: `N (V × W) (ρ.prod σ) = N V ρ + N W σ` (30–32).
   Vanishing on a zero-dimensional space is omitted from the definition; it follows from
   isomorphism invariance and additivity in `ℕ`.

4. `piRepresentation` (`w121098`, source lines 34–38).
   For any `G, ι : Type` with `[Group G]` (neither `G` nor `ι` is assumed finite) and `ℂ`-modules
   `E : ι → Type` (not assumed finite-dimensional), forms the coordinatewise representation of `G`
   on `∀ i, E i` sending `g` to `LinearMap.pi fun i => σ i g ∘ₗ LinearMap.proj i` (36–38).
-/

module

public import P.Zeta.A.ArtinLFunctionStatements
public import P.Zeta.A.ArtinLogSeriesData
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def isEntireArtinModel (φ : (L ≃ₐ[K] L) → ℂ) (m : ℕ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re → f s = Complex.exp (artinLogSeries φ s) * (s - 1) ^ m

abbrev RepInvariant (G : Type) [Group G] : Type 1 :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V], Representation ℂ G V → ℕ

def isAdditiveRepInvariant {G : Type} [Group G] (N : RepInvariant G) : Prop :=
  (∀ (V V' : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V']
    [Module ℂ V'] [FiniteDimensional ℂ V'] (ρ : Representation ℂ G V)
    (ρ' : Representation ℂ G V'), Nonempty (ρ.Equiv ρ') → N V ρ = N V' ρ') ∧
  ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W),
    N (V × W) (ρ.prod σ) = N V ρ + N W σ

def piRepresentation {G ι : Type} [Group G] {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    (σ : ∀ i, Representation ℂ G (E i)) : Representation ℂ G (∀ i, E i) where
  toFun g := LinearMap.pi fun i => σ i g ∘ₗ LinearMap.proj i
  map_one' := LinearMap.ext fun x => funext fun i => by simp
  map_mul' g h := LinearMap.ext fun x => funext fun i => by simp [Module.End.mul_apply]

end

end ZetaTheory.ArtinHolomorphy3
