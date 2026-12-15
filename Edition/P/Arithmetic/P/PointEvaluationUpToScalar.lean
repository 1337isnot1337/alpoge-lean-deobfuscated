/- Reading edition
Converts a residue field point into a local evaluation point and shows that the specified
coordinate values agree with evaluation up to a nonzero scalar.
-/

module
public import P.Arithmetic.P.ProjectiveModelDivisorStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open AlgebraicGeometry CategoryTheory ArithmeticCore.V.SchemeSetting2

namespace PointCoordinatesProportional
variable {k : Type} [Field k] {V : SmoothProjModel k} {F : Type} [Field F] [Algebra k F]

private theorem map_germ_const (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial]
  rfl

private def toRationalPoint2 (P : V.RationalPoint2 F) : (toVariety3 V).RationalPoint2 F where
  pt := P.pt
  eval := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  isLocalHom := ⟨fun a ha => by
    have h : IsLocalRing.residue (V.X.presheaf.stalk P.pt) a ≠ 0 := fun h₀ => by
      have h₁ : (V.X.residue P.pt).hom a = 0 := h₀
      exact ha.ne_zero (show P.iso ((V.X.residue P.pt).hom a) = 0 by rw [h₁, map_zero])
    exact (IsLocalRing.residue_ne_zero_iff_isUnit a).1 h⟩
  eval_const c a h := by
    obtain rfl : a = V.X.presheaf.germ ⊤ P.pt trivial (V.const c) :=
      stalk_algebraMap_injective (X := V.X) P.pt (h.trans (map_germ_const P.pt c).symm)
    exact P.constResidue c

private theorem exists_scalar_of_coordinate_values (P : V.RationalPoint2 F) {ι E : Type} [AddCommGroup E] [Module V.K E]
    {e : E} {f : ι → V.K} (he : e ≠ 0)
    (hf : ∀ i, f i = 0 ∨ Variety2.IsUnitAt2 (V := toVariety3 V) P.pt (f i)) {w : E}
    {a : ι → V.X.presheaf.stalk P.pt} (hw : w ≠ 0)
    (hSmulEq14 : ∀ i, f i • e = algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) • w)
    (ha : ∃ i, IsUnit (a i)) :
    ∃ v : V.K, Variety2.IsUnitAt2 (V := toVariety3 V) P.pt v ∧
      ∀ i, algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) = f i * v := by
  obtain ⟨i₀, hi₀⟩ := ha
  have hα : Variety2.IsUnitAt2 (V := toVariety3 V) P.pt
      (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀)) :=
    (Variety2.isUnitAt_algebraMap_iff (V := toVariety3 V) (x := P.pt)).2 hi₀
  set u := (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀))⁻¹ * f i₀ with huEq4
  have hwu : w = u • e := by
    rw [huEq4, mul_smul, hSmulEq14 i₀, smul_smul, inv_mul_cancel₀ hα.1, one_smul]
  have hu : u ≠ 0 := fun h => hw (by rw [hwu, h, zero_smul])
  have hf₀ : f i₀ ≠ 0 := fun h => hu (by rw [huEq4, h, mul_zero])
  have hunit : Variety2.IsUnitAt2 (V := toVariety3 V) P.pt (f i₀) := (hf i₀).resolve_left hf₀
  refine ⟨u⁻¹, ?_, fun i => ?_⟩
  · rw [huEq4, mul_inv, inv_inv]
    exact hα.mul hunit.inv2
  · have h : f i • e = (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) * u) • e := by
      rw [hSmulEq14 i, hwu, smul_smul]
    rw [smul_left_injective V.K he h, mul_inv_cancel_right₀ hu]

end PointCoordinatesProportional

open PointCoordinatesProportional in
theorem point_evaluation_up_to_scalar : PointCoordinatesProportional := by
  intro k _ V F _ _ P
  refine ⟨toRationalPoint2 P, rfl, ?_⟩
  intro ι E _ _ e f z he hf ⟨w, a, hw, hSmulEq14, ha, hz⟩
  obtain ⟨v, hvMem, hav⟩ := exists_scalar_of_coordinate_values P he hf hw hSmulEq14 ha
  refine ⟨(toRationalPoint2 P).value2 v, ((toRationalPoint2 P).value_ne_zero_iff_isUnitAt).2 hvMem, funext fun i => ?_⟩
  have hreg : IsRegularAt2 P.pt (f i) :=
    (hf i).elim (fun h => h ▸ ⟨0, map_zero _⟩) (fun h => h.2.1)
  have hValueMul : (toRationalPoint2 P).value2 (f i * v) = (toRationalPoint2 P).eval (a i) := by
    rw [← hav i]
    exact (toRationalPoint2 P).value_algebraMap_stalk (a i)
  calc z i = (toRationalPoint2 P).eval (a i) := hz i
    _ = (toRationalPoint2 P).value2 (f i * v) := hValueMul.symm
    _ = (toRationalPoint2 P).value2 (f i) * (toRationalPoint2 P).value2 v := Variety2.RationalPoint2.value_mul7 _ hreg hvMem.2.1
    _ = ((toRationalPoint2 P).value2 v • ((toRationalPoint2 P).value2 ∘ f)) i := mul_comm _ _

end ArithmeticCore.Complete2
