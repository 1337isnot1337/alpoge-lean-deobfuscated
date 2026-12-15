/- Reading edition
Uses the geometric torsion product identity to relate a Galois representation on the full
p-torsion to containment of the special linear group.
-/

module
public import P.Consequences.G.GaloisRepresentationOnTorsionPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



open Classical in
private theorem torsion_action_of_geometric_product_identity (hTorsionProduct4 : GeometricTorsionProductIdentity) {K L : Type} [Field K]
    [NumberField K] [Field L] [Algebra K L] [FiniteDimensional K L] (W : WeierstrassCurve K)
    (hΔ : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective e)
    (ρ : (L ≃ₐ[K] L) →* GL (Fin 2) (ZMod p))
    (hρ : ∀ (σ : L ≃ₐ[K] L) v,
      WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) =
        e ((ρ σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v))
    (hAllSLInRange : ∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ ρ.range) : GaloisImageContainsSL W p := by
  let ι : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure K) := ι.toRingHom.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  let f : (Fin 2 → ZMod p) →+ GeometricPoints W :=
    (WeierstrassCurve.Affine.Point.map (W' := W) ι).comp e
  have hf : Function.Injective f :=
    (WeierstrassCurve.Affine.Point.map_injective (W' := W) ι).comp he
  obtain ⟨e', hEPrime, -⟩ := hTorsionProduct4 K W p hΔ hp
  have hPTorsion : ∀ v, p • f v = 0 := fun v => by
    rw [← map_nsmul, show p • v = 0 from by ext i; simp, map_zero]
  choose g hg using fun v => (AddMonoidHom.mem_range).1 (hEPrime.2 (f v) (hPTorsion v))
  have hginj : Function.Injective g := fun v w hvw => hf (by rw [← hg v, ← hg w, hvw])
  refine ⟨f, ⟨hf, fun T hT => ?_⟩, fun s => ?_⟩
  · obtain ⟨w, rfl⟩ := (AddMonoidHom.mem_range).1 (hEPrime.2 T hT)
    obtain ⟨v, rfl⟩ := (Finite.injective_iff_surjective.1 hginj) w
    exact ⟨v, (hg v).symm⟩
  · obtain ⟨σ, hσ⟩ := hAllSLInRange s
    refine ⟨σ.liftNormal (AlgebraicClosure K), fun v => ?_⟩
    have hcomp :
        ((σ.liftNormal (AlgebraicClosure K) : AlgebraicClosure K →ₐ[K] AlgebraicClosure K).comp
          ι) = ι.comp (σ : L →ₐ[K] L) :=
      AlgHom.ext fun x => σ.liftNormal_commutes (AlgebraicClosure K) x
    have h1 := hρ σ v
    rw [hσ] at h1
    simp only [galoisAction, f, AddMonoidHom.comp_apply, WeierstrassCurve.Affine.Point.map_map, hcomp]
    rw [← WeierstrassCurve.Affine.Point.map_map, h1]
    rfl

open Classical in
theorem galois_image_contains_sl_of_torsion (hTorsionProduct4 : GeometricTorsionProductIdentity) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range)
    (ρ : (L ≃ₐ[K] L) →* GL (Fin 2) (ZMod p))
    (hρ : ∀ (σ : L ≃ₐ[K] L) v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) =
      e ((ρ σ : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v))
    (hNotGaloisImage : ¬ GaloisImageContainsSL W p) :
    ¬ ∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ ρ.range := by
  exact fun hAllSLInRange => hNotGaloisImage (torsion_action_of_geometric_product_identity hTorsionProduct4 W hΔ p hp e he.1 ρ hρ hAllSLInRange)

end ArithmeticResults
