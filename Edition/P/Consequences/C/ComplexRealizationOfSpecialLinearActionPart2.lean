/- Reading edition
Uses a Galois image containing SL2 to choose a complex p-torsion basis realizing every
special linear matrix through an automorphism fixing the embedded base field.
-/

module
public import P.Consequences.L.LatticeMultipliersAndTorsionCoordinatesPart2
public import P.Consequences.C.ComplexEmbeddingsAreConjugatePart2
public import P.Consequences.A.AlgebraicityOfEllipticTorsionCoordinatesPart2
public import P.Consequences.A.AlgebraicNumbersInEmbeddingRangePart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine
open scoped MatrixGroups

private theorem exists_point_preimage_of_algebraic_coords {K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (ι : K →+* ℂ) {W₀ : WeierstrassCurve K} {W' : WeierstrassCurve ℂ} (hW : W₀.map ι = W')
    {x y : ℂ} (hxy : W'.toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    ∃ P, mapAffinePointTo ι hW P = .some x y hxy := by
  subst hW
  obtain ⟨x', rfl⟩ := mem_range_of_is_algebraic_rat ι hx
  obtain ⟨y', rfl⟩ := mem_range_of_is_algebraic_rat ι hy
  exact ⟨.some x' y' ((W₀.toAffine.map_nonsingular ι.injective x' y').1 hxy), rfl⟩

open scoped Classical in
private theorem map_point_galois_action_compat {F : Type} [Field F] (W : WeierstrassCurve F)
    {W' : WeierstrassCurve ℂ} (ι : AlgebraicClosure F →+* ℂ)
    (hι : (W.baseChange (AlgebraicClosure F)).map ι = W')
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (τ : ℂ →+* ℂ) (hτ : W'.map τ = W')
    (hTauCommutes : ∀ x, τ (ι x) = ι (g x)) (P : GeometricPoints W) :
    mapAffinePointTo τ hτ (mapAffinePointTo ι hι P) = mapAffinePointTo ι hι (galoisAction W g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact (congrArg _ (map_zero _)).trans ((map_zero _).trans
      (((congrArg _ (map_zero (galoisAction W g))).trans (map_zero _)).symm))
  · obtain ⟨h₁, e₁⟩ := map_affine_point_to_some ι hι hxy
    obtain ⟨h₂, e₂⟩ := map_affine_point_to_some τ hτ h₁
    obtain ⟨h₃, hg⟩ : ∃ h₃, galoisAction W g (.some x y hxy) = .some (g x) (g y) h₃ := ⟨_, rfl⟩
    obtain ⟨h₄, e₄⟩ := map_affine_point_to_some ι hι h₃
    rw [e₁, e₂, hg, e₄]
    simp only [Point.some.injEq]
    exact ⟨hTauCommutes x, hTauCommutes y⟩

theorem exists_complex_torsion_basis_with_sl (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {p : ℕ}
    (hp : p.Prime) (h : GaloisImageContainsSL W p) :
    ∃ e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point, IsFullTorsionBasis (W.map σ) p e ∧
      ∀ g : SL(2, ZMod p), ∃ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
        (τ : ℂ →+* ℂ).comp σ = σ ∧ ∀ v,
          mapAffinePointTo (τ : ℂ →+* ℂ) h (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v) := by
  classical
  let K := AlgebraicClosure F
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : K →+* ℂ := (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).toRingHom
  have hEmbeddingComp : ι.comp (algebraMap F K) = σ := by
    ext a
    exact (IsAlgClosed.lift (R := F) (S := K) (M := ℂ)).commutes a
  have hρ : (W.baseChange K).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hEmbeddingComp]
  have : CharZero K := ι.charZero
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨e₀, ⟨he₀, hr₀⟩, hg₀⟩ := h
  refine ⟨(mapAffinePointTo ι hρ).comp e₀, ⟨(map_affine_point_to_injective ι hρ).comp he₀, ?_⟩, ?_⟩
  · rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := torsion_coords_algebraic_over_rat hU hF W σ hΔ hp.pos hxy hT
      obtain ⟨P, hP⟩ := exists_point_preimage_of_algebraic_coords ι hρ hxy hx hy
      have hpP : p • P = 0 :=
        map_affine_point_to_injective ι hρ (by rw [map_nsmul, hP, map_zero]; exact hT)
      obtain ⟨v, hWitness⟩ := hr₀ P hpP
      exact ⟨v, by simp [hWitness, hP]⟩
  · intro g
    obtain ⟨g', hg'⟩ := hg₀ g
    obtain ⟨τ, hτ⟩ := complex_embeddings_conjugate ι (ι.comp (g' : K →+* K))
    have hTauComp : (τ : ℂ →+* ℂ).comp σ = σ := by
      ext a
      rw [← hEmbeddingComp]
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hτ]
      exact congrArg ι (g'.commutes a)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, hTauComp]
    refine ⟨τ, hW, hTauComp, fun v => ?_⟩
    simp only [AddMonoidHom.comp_apply]
    rw [map_point_galois_action_compat W ι hρ g' (τ : ℂ →+* ℂ) hW (fun x => hτ x), hg' v]

end ArithmeticResults
