/- Reading edition
Shows that scaled generic coordinate vectors reduce to their pointwise projective images
and applies this to both vectors in a height approximation.
-/

import P.Arithmetic.S.SpecializationValueWrappers

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly
open CurveDerivationScales

namespace ProjectiveCoordinateSpecialization

theorem representsResidueFiltrations_of_isImage {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] {C : SmoothCurveData K} (i : C.X ⟶ X) (x : C.RationalPoint2)
    {O : ValuationSubring C.field} (hO : O.toSubring = localRing2 x.centre2) {n' : ℕ} {s : Fin n' → X.functionField}
    {a : Fin n' → K} {A A₀ : Fin n' → C.field} (ha : IsImage2 (x.1 ≫ i) s a) (h₀ : IsImage2 (genericFieldPoint C.X ≫ i) s A₀)
    (c : C.field) (hc : ∀ j, A₀ j = c * A j) : GoodReductionCriterion2 O A a := by
  obtain ⟨a0, u, hu⟩ := ha
  have ex : ∀ j, ∃ α : C.field, HasValueAt (genericFieldPoint C.X ≫ i) (u * s j) α ∧ HasValueAt x.1 α (a j) := fun j => by
    have e : pointImage (x.1 ≫ i) = i x.centre2 := Scheme.Hom.comp_apply _ _ _
    have m : u * s j ∈ localRing2 (i x.centre2) := e ▸ mem_hom_iff_intertwines (q := x.1 ≫ i) (hu j)
    obtain ⟨α, h1, -, -, h2⟩ := (copy_family_assembly.functionExtension C.X X i).2 x.centre2 _ m
    exact ⟨α, h1, (h2 K x.1 _ rfl).1 (hu j)⟩
  choose α hα hWitness using ex
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 a0
  have n : α j₀ ≠ 0 := ((ne_zero_iff_isUnitAt2 (hWitness j₀)).1 hj).1
  obtain ⟨l, hl⟩ := (copy_family_assembly.linearRelation X C.field n' _ s).2 A₀ α h₀ ⟨Function.ne_iff.2 ⟨j₀, n⟩, u, hα⟩
  refine ⟨a0, l.1 * c, fun j => ?_⟩
  have e : l.1 * c * A j = α j := by rw [hl, mul_assoc, ← hc, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  rw [e]
  exact ((copy_family_assembly.vanishing_of_vanishing_on_generators K C _ O hO).1 _).1 (((copy_family_assembly.curvePointPair K C).2.2 x _ _).1 (hWitness j))

theorem exists_isImage_proportional {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : WeilFamily2} {d : Derivation K L L} (S : DifferentialWeilData Φ d) :
    (∃ A₀ c, IsImage2 S.q Φ.s A₀ ∧ ∀ i, A₀ i = c * S.A i) ∧ ∃ B₀ c, IsImage2 S.q Φ.r B₀ ∧ ∀ j, B₀ j = c * S.B j := by
  obtain ⟨f, hf, e, he, hSmooth⟩ := S.smooth
  obtain ⟨u, hs, hr⟩ := Φ.presentation (pointImage S.q)
  obtain ⟨α, hα, i₀, hi⟩ := exists_values_of_isFrame hs
  obtain ⟨β, hβ, j₀, hj⟩ := exists_values_of_isFrame hr
  obtain ⟨f', hf'⟩ := ex hf
  obtain ⟨e', hePrime⟩ := ex hSmooth.2.1
  have hOff := ((pointed_family_equation_compatibility copy_family_assembly Φ.toPointedFamily2).2.2 _).2.2 S.off
  obtain ⟨g', hg'⟩ := ex hOff.2.1
  have e0 := (ne_zero_iff_isUnitAt2 hePrime).2 hSmooth
  have hEq := (ne_zero_iff_isUnitAt2 hg').2 hOff
  have key : ∀ i j, S.A i * ((e' * g') ^ Φ.k * β j) = d f' ^ Φ.k * α i * S.B j := fun i j => by
    refine S.cross u f _ f' _ _ i j he hf' (hα i) ?_
    convert mul (pow (mul hePrime hg') Φ.k) (hβ j) using 1
    have := hOff.1
    simp only [PointedFamily2.chartRatio, mul_pow, div_pow]
    field_simp
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 S.hANe3
  replace hi₁ : S.A i₁ ≠ 0 := hi₁
  have n : d f' ^ Φ.k * α i₁ * S.B j₀ ≠ 0 :=
    key i₁ j₀ ▸ mul_ne_zero hi₁ (mul_ne_zero (pow_ne_zero _ (mul_ne_zero e0 hEq)) hj)
  have n1 := left_ne_zero_of_mul (left_ne_zero_of_mul n)
  have hNeZero := right_ne_zero_of_mul n
  refine ⟨⟨α, (e' * g') ^ Φ.k * β j₀ / (d f' ^ Φ.k * S.B j₀), ⟨Function.ne_iff.2 ⟨i₀, hi⟩, u, hα⟩, fun i => ?_⟩,
    β, d f' ^ Φ.k * α i₁ / (S.A i₁ * (e' * g') ^ Φ.k), ⟨Function.ne_iff.2 ⟨j₀, hj⟩, _, hβ⟩, fun j => ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n1 hNeZero)]
    linear_combination (key i j₀).symm
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hi₁ (pow_ne_zero _ (mul_ne_zero e0 hEq)))]
    linear_combination key i₁ j

end ProjectiveCoordinateSpecialization
open ProjectiveCoordinateSpecialization

theorem height_approximation_residue_vectors (_h : HypWithCurveSystem) : ResidueFiltrationCompatibility := by
  intro Φ K _ _ φ x d S O a b hq hO ha hb
  obtain ⟨⟨A₀, c, h1, h2⟩, B₀, c', h3, h4⟩ := exists_isImage_proportional S
  rw [hq] at h1 h3
  exact ⟨representsResidueFiltrations_of_isImage φ.i x hO ha h1 c h2, representsResidueFiltrations_of_isImage φ.i x hO hb h3 c' h4⟩

end ArithmeticCore.Pipeline.Localization5
