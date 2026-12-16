/- Reading edition
P.M71743 · How do traces and invariant dimensions behave under products and equivalences?

In namespace ZetaTheory.ArtinHolomorphy3 (w920300.w842245, project-zeros), the first two results
work for any group G : Type (not required to be finite), while the last two specialize G to
L ≃ₐ[K] L for number fields K, L : Type with [Algebra K L] (source line 13; [IsGalois K L] is
not assumed anywhere in this file).

1. Product invariants (prodInvariantsEquiv, w864094, source lines 15–29). For arbitrary complex
   representations ρ on V and σ on W (neither required to be finite-dimensional), builds the
   ℂ-linear equivalence (ρ.prod σ).invariants ≃ₗ[ℂ] ρ.invariants × σ.invariants on V × W by
   splitting x ↦ (x.1, x.2) and pairing back; linearity and inverse laws hold by rfl.
2. Monotonicity under injective intertwiners (finrank_invariants_le_of_injective, w792691, source
   lines 31–44). Assumes [FiniteDimensional ℂ W] only (V is not assumed finite-dimensional). For
   an injective f : Representation.IntertwiningMap ρ σ, hMapsInvariants (w428092, lines 36–39)
   shows f maps ρ.invariants into σ.invariants; restricting f.toLinearMap yields an injection
   ρ.invariants →ₗ[ℂ] σ.invariants, so LinearMap.finrank_le_finrank_of_injective gives
   Module.finrank ℂ ρ.invariants ≤ Module.finrank ℂ σ.invariants (lines 40–44).
3. Additivity on products (trace_and_finrank_prod, w739834, source lines 46–55). Assuming both
   [FiniteDimensional ℂ V] and [FiniteDimensional ℂ W] for G = L ≃ₐ[K] L, proves
   representationTrace (ρ.prod σ) = representationTrace ρ + representationTrace σ (w682963, via
   LinearMap.trace_prodMap', lines 52–54) and Module.finrank ℂ (ρ.prod σ).invariants =
   Module.finrank ℂ ρ.invariants + Module.finrank ℂ σ.invariants (via prodInvariantsEquiv and
   Module.finrank_prod, line 55).
4. Isomorphism invariance (trace_and_finrank_of_equiv, w020089, source lines 57–65). Under the
   same hypotheses with e : ρ.Equiv σ, equates traces by Representation.Equiv.conj_apply_self
   and LinearMap.trace_conj' (lines 62–63), and equates invariant dimensions by le_antisymm
   applying finrank_invariants_le_of_injective to e and e.symm (lines 61, 64–65).

In step 2, [FiniteDimensional ℂ W] is essential in Lean because Module.finrank takes the value 0
on infinite-dimensional spaces (for G = 1, V = ℂ, and W = ℕ →₀ ℂ, the inclusion c ↦ single 0 c
injects a space of finrank 1 into one of finrank 0).

Small case. For G = ℤ/2ℤ with ρ trivial on ℂ (trace 1, 1; invariant dim 1) and σ the sign
representation on ℂ (trace 1, -1; invariant dim 0), ρ.prod σ on ℂ × ℂ has trace 2, 0 and
invariant dim 1 + 0 = 1. Setting W = 0 leaves both trace and invariant dim unchanged.

Imported directly only by P.M94670 (outside all 56 entry trees).
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def prodInvariantsEquiv {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    (ρ.prod σ).invariants ≃ₗ[ℂ] ρ.invariants × σ.invariants where
  toFun x :=
    (⟨x.1.1, (ρ.mem_invariants _).2 fun g => by
        simpa using congrArg Prod.fst (((ρ.prod σ).mem_invariants _).1 x.2 g)⟩,
      ⟨x.1.2, (σ.mem_invariants _).2 fun g => by
        simpa using congrArg Prod.snd (((ρ.prod σ).mem_invariants _).1 x.2 g)⟩)
  invFun y := ⟨(y.1.1, y.2.1), ((ρ.prod σ).mem_invariants _).2 fun g =>
    Prod.ext (by simpa using (ρ.mem_invariants _).1 y.1.2 g)
      (by simpa using (σ.mem_invariants _).1 y.2.2 g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_invariants_le_of_injective {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (f : Representation.IntertwiningMap ρ σ)
    (hf : Function.Injective f) :
    Module.finrank ℂ ρ.invariants ≤ Module.finrank ℂ σ.invariants := by
  have hMapsInvariants : ∀ x ∈ ρ.invariants, f.toLinearMap x ∈ σ.invariants := fun x hx =>
    (σ.mem_invariants _).2 fun g => by
      rw [Representation.IntertwiningMap.toLinearMap_apply, ← f.isIntertwining,
        (ρ.mem_invariants x).1 hx g]
  refine LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap.restrict hMapsInvariants) ?_
  intro a b hab
  apply Subtype.ext
  apply hf
  simpa [LinearMap.restrict_apply] using congrArg Subtype.val hab

theorem trace_and_finrank_prod {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (σ : Representation ℂ (L ≃ₐ[K] L) W) :
    representationTrace (ρ.prod σ) = representationTrace ρ + representationTrace σ ∧
      Module.finrank ℂ (ρ.prod σ).invariants =
        Module.finrank ℂ ρ.invariants + Module.finrank ℂ σ.invariants := by
  refine ⟨funext fun g => ?_, ?_⟩
  · show LinearMap.trace ℂ (V × W) ((ρ g).prodMap (σ g)) = representationTrace ρ g + representationTrace σ g
    exact LinearMap.trace_prodMap' _ _
  · rw [(prodInvariantsEquiv ρ σ).finrank_eq, Module.finrank_prod]

theorem trace_and_finrank_of_equiv {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {W : Type} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (σ : Representation ℂ (L ≃ₐ[K] L) W) (e : ρ.Equiv σ) :
    representationTrace ρ = representationTrace σ ∧ Module.finrank ℂ ρ.invariants = Module.finrank ℂ σ.invariants := by
  refine ⟨funext fun g => ?_, le_antisymm ?_ ?_⟩
  · simp only [representationTrace]
    rw [← Representation.Equiv.conj_apply_self g e, LinearMap.trace_conj']
  · exact finrank_invariants_le_of_injective e.toIntertwiningMap e.toLinearEquiv.injective
  · exact finrank_invariants_le_of_injective e.symm.toIntertwiningMap e.symm.toLinearEquiv.injective

end

end ZetaTheory.ArtinHolomorphy3
