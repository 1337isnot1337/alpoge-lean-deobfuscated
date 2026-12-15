/- Reading edition
Defines when chart models of a homogeneous hypersurface classify field points up to
scaling, and assembles that with a result lifting homogeneous polynomial maps to scheme
endomorphisms.
-/

import P.AbelianHeights.S.SemistableEllipticModelPlan

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.chartMorphismFromPolys
open CategoryTheory AlgebraicGeometry MvPolynomial PeriodLatticeRealization

def HasProjectivePointDescription {O ι : Type} [CommRing O] {f : MvPolynomial ι O} (M : ProjectiveChartModel (Ideal.span {f})) : Prop :=
  ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), (∃ e y, hasChartCoords M Q e y) ∧
    ∀ e y, hasChartCoords M Q e y → y ≠ 0 ∧ eval₂ e y f = 0 ∧ Q ≫ M.space.hom = Spec.map (CommRingCat.ofHom e) ∧
      ∀ Q' y', hasChartCoords M Q' e y' → (Q' = Q ↔ ∃ t : F, y' = t • y)

def HomogeneousHypersurfacePointDescription : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : ProjectiveChartModel (Ideal.span {f})),
  f.IsHomogeneous d₀ → HasProjectivePointDescription M

def HomogeneousFamiliesInduceMorphism : Prop := ∀ (O ι : Type) [CommRing O] (f : MvPolynomial ι O) (d₀ : ℕ) (M : ProjectiveChartModel (Ideal.span {f})),
  f.IsHomogeneous d₀ → HasProjectivePointDescription M → ∀ (N : ℕ) (d : Fin N → ℕ) (p : Fin N → ι → MvPolynomial ι O),
    IsReduced M.space.left → (∀ α i, (p α i).IsHomogeneous (d α)) →
    (∀ (F : Type) [Field F] (e : O →+* F) (y : ι → F), y ≠ 0 → eval₂ e y f = 0 →
      (∃ z, eval₂ e z f = 0 ∧ ∀ α, ∃ t : F, (fun i => eval₂ e y (p α i)) = t • z) ∧ ∃ α i, eval₂ e y (p α i) ≠ 0) →
    ∃ g : M.space ⟶ M.space, ∀ (F : Type) [Field F] Q (e : O →+* F) y α, hasChartCoords M Q e y →
      (fun i => eval₂ e y (p α i)) ≠ 0 → hasChartCoords M (Q ≫ g.left) e fun i => eval₂ e y (p α i)

theorem of_point_description_and_morphism (hP : HomogeneousHypersurfacePointDescription) (hM : HomogeneousFamiliesInduceMorphism) : chartMorphismFromPolys := fun O ι _ f d₀ M hf =>
  ⟨hP O ι f d₀ M hf, hM O ι f d₀ M hf (hP O ι f d₀ M hf)⟩

end ArithmeticCore.AbelianHeights2.Semistable2.chartMorphismFromPolys
