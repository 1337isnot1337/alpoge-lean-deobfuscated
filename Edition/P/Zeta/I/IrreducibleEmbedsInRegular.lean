/- Reading edition
P.M23038 · Nonzero intertwiner from an irreducible into the regular representation

project-zeros · `ZetaTheory.ArtinHolomorphy3` (`w920300.w842245`, source line 7).
Imports `P.M64843` (`P.Zeta.A.ArtinEntireModelsAndRepInvariants`, source line 3).

Single theorem: `exists_nonzero_map_to_regular` (`w414597`, source lines 15–48).
· Assumes a finite group `{G : Type} [Group G] [Fintype G]` (13), a finite-dimensional complex
  vector space `{V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]`, a
  representation `ρ : Representation ℂ G V`, and `hρ : ρ.IsIrreducible` (15).
  (`[FiniteDimensional ℂ V]` is carried in the signature; the proof applies
  `Module.Projective.exists_dual_ne_zero ℂ` over the field `ℂ` rather than `finrank`.)
· Proves `∃ f : Representation.IntertwiningMap ρ (Representation.ofMulAction ℂ G G), f ≠ 0`
  (16), where `Representation.ofMulAction ℂ G G` is the left regular representation of `G` on
  `MonoidAlgebra ℂ G`. The statement asserts only `f ≠ 0`, not injectivity.

Proof outline (Frobenius-reciprocity / matrix-coefficient map):
1. Nonzero vector (18–23): rules out `Subsingleton V` because `hρ` supplies
   `(⊥ : Subrepresentation ρ) ≠ ⊤` (contradicting `Subrepresentation.toSubmodule_injective` on a
   subsingleton), giving `v : V` with `v ≠ 0` (`hVNeZero`, `w573381`).
2. Separating functional (24): `Module.Projective.exists_dual_ne_zero ℂ` picks `φ : V →ₗ[ℂ] ℂ`
   with `φ v ≠ 0`.
3. Definition of `F : V →ₗ[ℂ] MonoidAlgebra ℂ G` (25–36): sets `(F w).coeff g = φ (ρ g⁻¹ w)` via
   `Finsupp.equivFunOnFinite.symm` (using `[Fintype G]`).
4. Equivariance (37–42): for `h, x : G` and `w : V`, `Representation.coeff_ofMulAction` gives
   `(ofMulAction h (F w)).coeff x = (F w).coeff (h⁻¹ * x) = φ (ρ (h⁻¹ * x)⁻¹ w) =
   φ (ρ x⁻¹ (ρ h w)) = (F (ρ h w)).coeff x`, using `mul_inv_rev` and `inv_inv`.
5. Nonvanishing (43–48): taking the coefficient at `1 : G` of `F v` yields
   `φ (ρ 1⁻¹ v) = φ v ≠ 0`.

Called by `P.M04028`.
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem exists_nonzero_map_to_regular {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) :
    ∃ f : Representation.IntertwiningMap ρ (Representation.ofMulAction ℂ G G), f ≠ 0 := by
  classical
  obtain ⟨v, hVNeZero⟩ : ∃ v : V, v ≠ 0 := by
    by_contra h
    push_neg at h
    haveI : Subsingleton V := ⟨fun a b => by rw [h a, h b]⟩
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hVNeZero
  let F : V →ₗ[ℂ] MonoidAlgebra ℂ G :=
    { toFun := fun w => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => φ (ρ g⁻¹ w))
      map_add' := fun a b => by
        apply MonoidAlgebra.coeff_injective
        ext g
        simp [MonoidAlgebra.coeff_ofCoeff, MonoidAlgebra.coeff_add]
      map_smul' := fun c a => by
        apply MonoidAlgebra.coeff_injective
        ext g
        simp [MonoidAlgebra.coeff_ofCoeff, MonoidAlgebra.coeff_smul] }
  have hF : ∀ w g, (F w).coeff g = φ (ρ g⁻¹ w) := fun w g => by
    simp [F, MonoidAlgebra.coeff_ofCoeff]
  refine ⟨F.intertwiningMap_of_isIntertwiningMap ρ (Representation.ofMulAction ℂ G G)
    (fun h w => ?_), fun h0 => hφ ?_⟩
  · apply MonoidAlgebra.coeff_injective
    ext x
    rw [Representation.coeff_ofMulAction, hF, hF, ← Module.End.mul_apply, ← map_mul, smul_eq_mul,
      mul_inv_rev, inv_inv]
  · have h1 := congrArg (fun f : Representation.IntertwiningMap ρ
      (Representation.ofMulAction ℂ G G) => (f v).coeff 1) h0
    simp only [LinearMap.toIntertwiningMap, Representation.IntertwiningMap.coe_zero,
      Pi.zero_apply, MonoidAlgebra.coeff_zero, Finsupp.coe_zero] at h1
    rw [hF, inv_one, map_one, Module.End.one_apply] at h1
    exact h1

end

end ZetaTheory.ArtinHolomorphy3
