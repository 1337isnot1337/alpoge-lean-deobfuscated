/- Reading edition
Develops matrix representations of Galois automorphisms on p-torsion, showing closure
under products and inverses, and that under a hypothesis the Galois image does not contain
all of SL2(ℤ/p).
-/

module
public import P.Consequences.E.ExceptionalPrimesAndTorsionGaloisDataPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma point_map_one {W : WeierstrassCurve F} (P : (W.baseChange L).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := W) ((1 : L ≃ₐ[F] L) : L →ₐ[F] L) P = P := by
  cases P <;> rfl

private lemma compatible_at_one_one {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) : RepresentsTorsionAction e 1 1 := by
  intro v
  rw [point_map_one, Matrix.one_mulVec]

private lemma represents_mul {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ τ : L ≃ₐ[F] L}
    {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : RepresentsTorsionAction e σ M)
    (hτ : RepresentsTorsionAction e τ N) : RepresentsTorsionAction e (σ * τ) (M * N) := by
  intro v
  have hc : ((σ * τ : L ≃ₐ[F] L) : L →ₐ[F] L) = (σ : L →ₐ[F] L).comp (τ : L →ₐ[F] L) := by
    ext x
    rfl
  rw [hc, ← WeierstrassCurve.Affine.Point.map_map, hτ v, hσ, Matrix.mulVec_mulVec]

private lemma represents_inv {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {g : GL (Fin 2) (ZMod p)} (hσ : RepresentsTorsionAction e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    RepresentsTorsionAction e σ⁻¹ ((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  intro v
  have hWitness : v = (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec
      (((g⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hc : ((σ⁻¹ : L ≃ₐ[F] L) : L →ₐ[F] L).comp (σ : L →ₐ[F] L) =
      ((1 : L ≃ₐ[F] L) : L →ₐ[F] L) := by
    ext x
    exact σ.symm_apply_apply x
  conv_lhs => rw [hWitness, ← hσ, WeierstrassCurve.Affine.Point.map_map, hc, point_map_one]

private lemma exists_aut_of_mem_galois_image {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {g : GL (Fin 2) (ZMod p)}
    (hg : g ∈ torsionGaloisImage e) :
    ∃ σ : L ≃ₐ[F] L, RepresentsTorsionAction e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨1, compatible_at_one_one e⟩
  | mul x y _ _ hx hy =>
    obtain ⟨σ, hσ⟩ := hx
    obtain ⟨τ, hτ⟩ := hy
    exact ⟨σ * τ, by rw [Units.val_mul]; exact represents_mul hσ hτ⟩
  | inv x _ hx =>
    obtain ⟨σ, hσ⟩ := hx
    exact ⟨σ⁻¹, represents_inv hσ⟩

private lemma torsion_basis_of_injective {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e₀ e : (Fin 2 → ZMod p) →+ GeometricPoints W} (h₀ : IsTorsionBasis W p e₀)
    (he : Function.Injective e) : IsTorsionBasis W p e := by
  have hsub : ∀ f : (Fin 2 → ZMod p) →+ GeometricPoints W,
      Set.range f ⊆ {T | p • T = 0} := by
    rintro f _ ⟨v, rfl⟩
    have hWitness : p • v = 0 := by
      ext i
      simp
    simp only [Set.mem_ofPred_eq, ← map_nsmul, hWitness, map_zero]
  have hRangeTorsion : Set.range e₀ = {T | p • T = 0} :=
    Set.Subset.antisymm (hsub e₀) fun T hT => h₀.2 T hT
  have heq : Set.range e = {T | p • T = 0} := by
    refine Set.eq_of_subset_of_ncard_le (hsub e) ?_ (hRangeTorsion ▸ Set.finite_range e₀)
    rw [← hRangeTorsion, Set.ncard_range_of_injective h₀.1, Set.ncard_range_of_injective he]
  refine ⟨he, fun T hT => ?_⟩
  have hT' : T ∈ Set.range e := by
    rw [heq]
    exact hT
  exact hT'

variable [NumberField F] [hL : NumberField L] [instFinite4 : FiniteDimensional F L] [IsGalois F L]
include hL instFinite4

theorem galois_image_not_contains_SL2 (hTorsionProduct3 : GeometricTorsionProductIdentity) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] (hp : 3 ≤ p) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e) (hTorsionRange : ∀ T, p • T = 0 → T ∈ e.range) (h : ¬ GaloisImageContainsSL W p) :
    ¬ ∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ torsionGaloisImage e := by
  have _ := hTorsionRange
  have _ := hL
  have _ := instFinite4
  intro hs
  apply h
  obtain ⟨e₀, he₀, -⟩ := hTorsionProduct3 F W p hΔ hp
  let ι : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure F) := ι.toRingHom.toAlgebra
  have : IsScalarTower F L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  refine ⟨(WeierstrassCurve.Affine.Point.map (W' := W) ι).comp e,
    torsion_basis_of_injective he₀
      ((WeierstrassCurve.Affine.Point.map_injective (W' := W) ι).comp he), fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_aut_of_mem_galois_image (hs g)
  refine ⟨σ.liftNormal (AlgebraicClosure F), fun v => ?_⟩
  have hc : ((σ.liftNormal (AlgebraicClosure F) : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp ι = ι.comp (σ : L →ₐ[F] L) := by
    ext x
    exact σ.liftNormal_commutes (AlgebraicClosure F) x
  simp only [galoisAction, AddMonoidHom.comp_apply, WeierstrassCurve.Affine.Point.map_map, hc]
  rw [← WeierstrassCurve.Affine.Point.map_map, hσ v]
  rfl

end ArithmeticResults
