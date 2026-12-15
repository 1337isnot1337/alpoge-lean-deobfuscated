/- Reading edition
Proves additivity and injectivity of the base-change map on affine points of a Weierstrass
curve and packages it as an additive monoid homomorphism.
-/

module
public import P.Consequences.W.WeierstrassPointConstructionAndMapPart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

variable {K K' : Type} [Field K] [Field K'] [DecidableEq K] [DecidableEq K'] (f : K →+* K')
  {W : WeierstrassCurve K}

theorem mapAffinePoint_add (P Q : W.toAffine.Point) :
    mapAffinePoint f (P + Q) = mapAffinePoint f P + mapAffinePoint f Q := by
  rcases P, Q with ⟨_ | ⟨x₁, y₁, h₁⟩, _ | ⟨x₂, y₂, h₂⟩⟩
  any_goals rfl
  have hneg : (W.map f).toAffine.negY (f x₂) (f y₂) = f (W.toAffine.negY x₂ y₂) :=
    map_negY f x₂ y₂
  simp only [mapAffinePoint]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.left hxy.right,
      Point.add_of_Y_eq (congr_arg f hxy.left) (by rw [hneg, hxy.right])]
  · have hxy' : ¬(f x₁ = f x₂ ∧ f y₁ = (W.map f).toAffine.negY (f x₂) (f y₂)) := fun h ↦
      hxy ⟨f.injective h.1, f.injective (h.2.trans hneg)⟩
    rw [Point.add_some hxy, Point.add_some hxy']
    simp only [← map_addX, ← map_addY, ← map_slope]

omit [DecidableEq K] [DecidableEq K'] in
theorem mapAffinePoint_injective : Function.Injective (mapAffinePoint f (W := W)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  any_goals cases h
  · rfl
  · obtain ⟨hx, hy⟩ := Point.some.inj h
    simp only [Point.some.injEq]
    exact ⟨f.injective hx, f.injective hy⟩

noncomputable def mapAffinePointHom : W.toAffine.Point →+ (W.map f).toAffine.Point where
  toFun := mapAffinePoint f
  map_zero' := rfl
  map_add' := mapAffinePoint_add f

end ArithmeticResults
