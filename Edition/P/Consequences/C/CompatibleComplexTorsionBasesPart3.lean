/- Reading edition
Transports a p-torsion basis over the algebraic closure into ℂ through an embedding, and
builds simultaneous torsion bases for two curves on which complex automorphisms fixing the
field act compatibly.
-/

module
public import P.Consequences.L.LatticeMultipliersAndTorsionCoordinatesPart3
public import P.Consequences.R.RestrictionOfComplexAutomorphismsPart3
public import P.Consequences.A.AlgebraicityOfEllipticTorsionCoordinatesPart3
public import P.Consequences.A.AlgebraicNumbersInEmbeddingRangePart3

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

private theorem map_comp_galois_point {F : Type} [Field F]
    [DecidableEq (AlgebraicClosure F)] (W : WeierstrassCurve F) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (hW : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    (τ : ℂ →+* ℂ) (h : (W.map σ).map τ = W.map σ)
    (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (hg : ∀ x, ι (g x) = τ (ι x))
    (P : (W.baseChange (AlgebraicClosure F)).toAffine.Point) :
    mapAffinePointTo τ h (mapAffinePointTo ι hW P) = mapAffinePointTo ι hW (Point.map (W' := W) g P) := by
  rcases P with _ | ⟨x, y, hxy⟩
  · change mapAffinePointTo τ h (mapAffinePointTo ι hW 0) = mapAffinePointTo ι hW (Point.map (W' := W) g 0)
    simp only [map_zero]
  · obtain ⟨h₁, e₁⟩ := map_affine_point_to_some ι hW hxy
    obtain ⟨h₂, e₂⟩ := map_affine_point_to_some τ h h₁
    obtain ⟨h₃, e₃⟩ := map_affine_point_to_some ι hW
      ((W.toAffine.baseChange_nonsingular g.injective x y).mpr hxy)
    rw [e₁, e₂, Point.map_some, e₃]
    simp only [Point.some.injEq]
    exact ⟨(hg x).symm, (hg y).symm⟩

private theorem embedded_torsion_basis_is_basis (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription)
    {F : Type} [Field F] [NumberField F] [DecidableEq (AlgebraicClosure F)]
    (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (hW : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) {p : ℕ} (hp : p.Prime)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) :
    IsFullTorsionBasis (W.map σ) p ((mapAffinePointTo ι hW).comp e) := by
  refine ⟨(map_affine_point_to_injective ι hW).comp he.1, ?_⟩
  rintro (_ | ⟨x, y, hxy⟩) hT
  · exact zero_mem _
  obtain ⟨hx, hy⟩ := torsion_coords_algebraic_over_rat hU hF W σ hΔ hp.pos hxy hT
  obtain ⟨x₀, rfl⟩ := RingHom.mem_range.mp (mem_range_of_is_algebraic_rat ι hx)
  obtain ⟨y₀, rfl⟩ := RingHom.mem_range.mp (mem_range_of_is_algebraic_rat ι hy)
  have hxy' := hxy
  rw [← hW] at hxy'
  have h₀ := (((W.baseChange (AlgebraicClosure F)).toAffine.map_nonsingular ι.injective x₀ y₀).1
    hxy')
  obtain ⟨h₁, e₁⟩ := map_affine_point_to_some ι hW h₀
  have hP : mapAffinePointTo ι hW (.some x₀ y₀ h₀) = .some (ι x₀) (ι y₀) hxy := e₁
  have hp₀ : p • (Point.some x₀ y₀ h₀ : (W.baseChange (AlgebraicClosure F)).toAffine.Point) = 0 :=
    map_affine_point_to_injective ι hW (by rw [map_nsmul, hP, hT, map_zero])
  obtain ⟨a, ha⟩ := he.2 _ hp₀
  exact ⟨a, by rw [AddMonoidHom.comp_apply, ha, hP]⟩

theorem exists_compatible_complex_torsion_bases (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (hDeltaTwoNeZero : W₂.Δ ≠ 0)
    (σ : F →+* ℂ) {p : ℕ} (hp : p.Prime) (h : HasCompatibleTorsionBases W₁ W₂ p) :
    ∃ (e₁ : (Fin 2 → ZMod p) →+ (W₁.map σ).toAffine.Point)
      (e₂ : (Fin 2 → ZMod p) →+ (W₂.map σ).toAffine.Point),
      IsFullTorsionBasis (W₁.map σ) p e₁ ∧ IsFullTorsionBasis (W₂.map σ) p e₂ ∧
      ∀ (τ : ℂ ≃+* ℂ) (h₁ : (W₁.map σ).map (τ : ℂ →+* ℂ) = W₁.map σ)
        (h₂ : (W₂.map σ).map (τ : ℂ →+* ℂ) = W₂.map σ), (τ : ℂ →+* ℂ).comp σ = σ →
        ∀ a b, mapAffinePointTo (τ : ℂ →+* ℂ) h₁ (e₁ a) = e₁ b →
          mapAffinePointTo (τ : ℂ →+* ℂ) h₂ (e₂ a) = e₂ b := by
  classical
  obtain ⟨e₁, e₂, hb₁, hb₂, hc⟩ := h
  let _ : Algebra F ℂ := σ.toAlgebra
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom
  have hι : ι.comp (algebraMap F _) = σ := by
    ext x
    exact (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).commutes x
  have hW (W : WeierstrassCurve F) : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hι]
  refine ⟨(mapAffinePointTo ι (hW W₁)).comp e₁, (mapAffinePointTo ι (hW W₂)).comp e₂,
    embedded_torsion_basis_is_basis hU hF W₁ hΔ₁ σ ι (hW W₁) hp e₁ hb₁,
    embedded_torsion_basis_is_basis hU hF W₂ hDeltaTwoNeZero σ ι (hW W₂) hp e₂ hb₂, ?_⟩
  intro τ h₁ h₂ hτ a b hab
  obtain ⟨g, hg⟩ := exists_alg_closure_aut_of_complex_aut σ ι hι τ hτ
  simp only [AddMonoidHom.comp_apply] at hab ⊢
  rw [map_comp_galois_point W₁ σ ι (hW W₁) _ h₁ g hg] at hab
  rw [map_comp_galois_point W₂ σ ι (hW W₂) _ h₂ g hg]
  exact congrArg _ (hc g a b (map_affine_point_to_injective ι (hW W₁) hab))

end ArithmeticResults
