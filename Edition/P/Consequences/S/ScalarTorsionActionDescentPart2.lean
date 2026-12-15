/- Reading edition
Transfers scalar action on a complex p-torsion basis by automorphisms fixing an embedded
number field to the geometric Galois action after base change.
-/

module
public import P.Consequences.L.LatticeMultipliersAndTorsionCoordinatesPart2
public import P.Consequences.C.ComplexEmbeddingsAreConjugatePart2
public import P.Consequences.A.AlgebraicityOfEllipticTorsionCoordinatesPart2
public import P.Consequences.A.AlgebraicNumbersInEmbeddingRangePart2
public import P.Consequences.A.AffinePointMapToEqualCurvePart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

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

theorem scalar_galois_action_of_complex_action (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) {K : Type}
    [Field K] [NumberField K] (κ : K →+* ℂ) (f : F →+* K) (hf : κ.comp f = σ) {p : ℕ}
    (hp : p.Prime) {e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point}
    (he : IsFullTorsionBasis (W.map σ) p e)
    (hMapIdentity : ∀ (τ : ℂ ≃+* ℂ) (h : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ),
      (∀ x, τ (κ x) = κ x) → ∃ c : ZMod p, ∀ v, mapAffinePointTo (τ : ℂ →+* ℂ) h (e v) = e (c • v)) :
    HasScalarTorsionGaloisAction (W.map f) p := by
  classical
  let L := AlgebraicClosure K
  let _ : Algebra K ℂ := κ.toAlgebra
  let ι : L →+* ℂ := (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).toRingHom
  have hMapKappaNeZero : ι.comp (algebraMap K L) = κ := by
    ext a
    exact (IsAlgClosed.lift (R := K) (S := L) (M := ℂ)).commutes a
  have hρ : ((W.map f).baseChange L).map ι = W.map σ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hMapKappaNeZero, WeierstrassCurve.map_map, hf]
  have : CharZero L := ι.charZero
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  have hex : ∀ T : (W.map σ).toAffine.Point, p • T = 0 → ∃ P, mapAffinePointTo ι hρ P = T := by
    rintro (_ | ⟨x, y, hxy⟩) hT
    · exact ⟨0, map_zero _⟩
    · obtain ⟨hx, hy⟩ := torsion_coords_algebraic_over_rat hU hF W σ hΔ hp.pos hxy hT
      exact exists_point_preimage_of_algebraic_coords ι hρ hxy hx hy
  have hvAux6 : ∀ v : Fin 2 → ZMod p, p • e v = 0 := fun v => by
    rw [← map_nsmul]
    convert map_zero e
    ext i
    simp
  choose g₀ hg₀ using fun v => hex (e v) (hvAux6 v)
  let e₀ : (Fin 2 → ZMod p) →+ GeometricPoints (W.map f) :=
    AddMonoidHom.mk' g₀ fun a b =>
      map_affine_point_to_injective ι hρ (by rw [map_add, hg₀, hg₀, hg₀, map_add])
  have he₀ : ∀ v, mapAffinePointTo ι hρ (e₀ v) = e v := hg₀
  refine ⟨e₀, ⟨fun a b hab => he.1 (by rw [← he₀, ← he₀, hab]), fun T hT => ?_⟩, fun g => ?_⟩
  · obtain ⟨v, hWitness⟩ := he.2 (mapAffinePointTo ι hρ T) (by rw [← map_nsmul, hT, map_zero])
    exact ⟨v, map_affine_point_to_injective ι hρ (by rw [he₀, hWitness])⟩
  · obtain ⟨τ, hτ⟩ := complex_embeddings_conjugate ι (ι.comp (g : L →+* L))
    have hKappaAction : ∀ x, τ (κ x) = κ x := fun x => by
      rw [← hMapKappaNeZero]
      simp only [RingHom.comp_apply, hτ]
      exact congrArg ι (g.commutes x)
    have hW : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := by
      rw [WeierstrassCurve.map_map, ← hf, ← RingHom.comp_assoc]
      congr 1
      ext x
      exact hKappaAction (f x)
    obtain ⟨c, hc⟩ := hMapIdentity τ hW hKappaAction
    refine ⟨c, fun v => map_affine_point_to_injective ι hρ ?_⟩
    rw [← map_point_galois_action_compat (W.map f) ι hρ g (τ : ℂ →+* ℂ) hW (fun x => hτ x), he₀, he₀, hc]

end ArithmeticResults
