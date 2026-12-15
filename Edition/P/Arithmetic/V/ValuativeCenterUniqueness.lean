/- Reading edition
Uses separatedness of the variety and the valuative criterion to show a valuation ring
dominating two stalks determines the same center point, via morphisms from the valuation
spectrum.
-/

module
public import P.Arithmetic.W.WeilFunctionReductionStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open AlgebraicGeometry CategoryTheory Limits IsLocalRing Variety2

namespace ValuativeCenterUnique

variable {k : Type} [Field k] {V : Variety2 k}

private lemma isSeparated (V : Variety2 k) : V.X.IsSeparated :=
  ⟨by rw [← terminal.comp_from V.toBase]; infer_instance⟩

private def stalkToValuationRing (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates2 O (algebraMap (V.X.presheaf.stalk x) V.K)) : V.X.presheaf.stalk x →+* O :=
  (algebraMap (V.X.presheaf.stalk x) V.K).codRestrict O h.1

private lemma stalkToValuationRing_isLocalHom (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates2 O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    IsLocalHom (stalkToValuationRing O x h) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal (V.X.presheaf.stalk x) := (mem_maximalIdeal a).2 hna
  have h1 := h.2 a hm
  have h2 := (O.valuation_eq_one_iff (stalkToValuationRing O x h a)).1 ha
  exact (ne_of_lt h1) h2

private def valuationSpecMorphism (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates2 O (algebraMap (V.X.presheaf.stalk x) V.K)) : Spec (CommRingCat.of O) ⟶ V.X :=
  Spec.map (CommRingCat.ofHom (stalkToValuationRing O x h)) ≫ V.X.fromSpecStalk x

private lemma valuationSpecMorphism_closedPoint (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates2 O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    valuationSpecMorphism O x h (closedPoint (CommRingCat.of O)) = x := by
  have := stalkToValuationRing_isLocalHom O x h
  exact (congrArg (V.X.fromSpecStalk x)
    (Spec_closedPoint (f := CommRingCat.ofHom (stalkToValuationRing O x h)))).trans
      Scheme.fromSpecStalk_closedPoint

private lemma valuationSpecMorphism_generic (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates2 O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    Spec.map (CommRingCat.ofHom (algebraMap O V.K)) ≫ valuationSpecMorphism O x h =
      V.X.fromSpecStalk (genericPoint V.X) := by
  rw [valuationSpecMorphism, ← Category.assoc, ← Spec.map_comp]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec V.X).specializes trivial)

end ValuativeCenterUnique

open ValuativeCenterUnique in
theorem valuative_center_unique : ValuativeCenterUnique := by
  intro k _ V O x y hx hy
  have := isSeparated V
  let S : ValuativeCommSq (terminal.from V.X) :=
    { R := O, K := V.K, i₁ := V.X.fromSpecStalk (genericPoint V.X), i₂ := terminal.from _,
      commSq := ⟨terminal.hom_ext _ _⟩ }
  have hS : Subsingleton S.commSq.LiftStruct := IsSeparated.valuativeCriterion _ S
  let l₁ : S.commSq.LiftStruct :=
    { l := valuationSpecMorphism O x hx, fac_left := valuationSpecMorphism_generic O x hx,
      fac_right := terminal.hom_ext _ _ }
  let l₂ : S.commSq.LiftStruct :=
    { l := valuationSpecMorphism O y hy, fac_left := valuationSpecMorphism_generic O y hy,
      fac_right := terminal.hom_ext _ _ }
  have hl : valuationSpecMorphism O x hx = valuationSpecMorphism O y hy :=
    congrArg (·.l) (Subsingleton.elim l₁ l₂)
  rw [← valuationSpecMorphism_closedPoint O x hx, ← valuationSpecMorphism_closedPoint O y hy, hl]

end ArithmeticCore.Complete2
