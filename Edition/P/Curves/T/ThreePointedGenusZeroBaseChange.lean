/- Reading edition
Constructs isomorphisms matching three distinct marked points on genus-zero curves and
uses base change and splitting to transfer the three-point family construction.
-/

import P.Curves.C.CurveIsomorphismsFromFunctionFields
import P.Curves.T.ThreePointLineFamilyConstruction
import P.Curves.P.PointedCurveHeightConjectures

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open CategoryTheory AlgebraicGeometry IntermediateField WeightedCopyFamily SmoothCurveData.MainAssembly SmoothCurveData.MainAssembly.DerivationExtension5

namespace ThreePointedGenusZero
variable {E : Type} [Field E] [NumberField E]

theorem exists_generator_of_three_points (b : CopyFamilyHypotheses) {C : SmoothCurveData E} (g : C.genus2 = 0) {W} (w : Construction4 (C := C) W) (y : Fin 3 → C.RationalPoint2)
    (hy : Function.Injective y) : ∃ v, Transcendental E v ∧ E⟮v⟯ = ⊤ ∧
      ∀ k, (W (y k).centre2).valuation (threeUnits v k) < 1 := by
  obtain ⟨u, f, hu, pole, -⟩ : ∃ (u : C.field) (f : Polynomial E), E⟮u⟯ = ⊤ ∧ u ∉ localRing2 (y 2).centre2 ∧ _ :=
    ((b.genus_zero_monic_model E).1 ⟨C, y 2, ∅, by simp, by simp⟩).1.1 g
  replace pole := mt (w.mem _ _).2 pole
  have ne : ∀ j k, W (y j).centre2 = W (y k).centre2 → j = k := fun j k e => hy (w.centre _ _ (w.inj e))
  have val : ∀ k ≠ 2, ∃ a, (W (y k).centre2).valuation (u - algebraMap E _ a) < 1 := fun k hk => by
    have m : u ∈ W (y k).centre2 := by_contra fun n =>
      hk (ne _ _ (unique2 (adjoin_inv_eq_top3 hu) (w.base _) (w.base _) (valuation_inv_lt_one2 n) (valuation_inv_lt_one2 pole)))
    obtain ⟨a, ha⟩ := exists_hasValueAt (p := (y k).1) ((w.mem _ _).2 m)
    have m' := (w.mem _ _).2 (sub_mem m (w.base _ a))
    exact ⟨a, (w.valuation_lt_one_iff3 m').2 fun h =>
      (((b.localEquation C.X).1 _).2.2 _ m').1 h (((b.curvePointPair E C).2.2 (y k) u a).1 ha)⟩
  obtain ⟨α, hα⟩ := val 0 (by decide)
  obtain ⟨β, hβ⟩ := val 1 (by decide)
  have n : β - α ≠ 0 := fun e => by
    obtain rfl := sub_eq_zero.1 e
    exact absurd (ne _ _ (unique2 (degLeCoeff_sub hu β) (w.base _) (w.base _) hα hβ)) (by decide)
  have n' : algebraMap E C.field (β - α) ≠ 0 := (map_ne_zero _).2 n
  obtain ⟨v, hWitness⟩ : ∃ v, v = (u - algebraMap E _ α) / algebraMap E _ (β - α) := ⟨_, rfl⟩
  have e : u = algebraMap E _ (β - α) * v + algebraMap E _ α := by
    rw [hWitness, mul_div_cancel₀ _ n', sub_add_cancel]
  have hvNotMem : v ∉ W (y 2).centre2 := fun h => pole (e ▸ add_mem (mul_mem (w.base _ _) h) (w.base _ _))
  refine ⟨v, fun h => ?_, ?_, fun k => ?_⟩
  · obtain ⟨c, rfl⟩ := b.hScalarAux2 E C v h
    exact hvNotMem (w.base _ _)
  · rw [eq_top_iff, ← hu, adjoin_simple_le_iff, e]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self E v))
      (IntermediateField.algebraMap_mem _ _)
  · fin_cases k
    · change (W (y 0).centre2).valuation v < 1
      rwa [hWitness, map_div₀, valuation_algebraMap_eq_one3 (w.base _) n, div_one]
    · change (W (y 1).centre2).valuation (v - 1) < 1
      rwa [hWitness, div_sub_one n', map_div₀, valuation_algebraMap_eq_one3 (w.base _) n, div_one, map_sub (algebraMap E _), sub_sub, add_sub_cancel]
    · exact valuation_inv_lt_one2 hvNotMem

theorem exists_algEquiv_of_generators {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] {u : K} {v : L}
    (huTrans : Transcendental F u) (hvTrans : Transcendental F v) (hu : F⟮u⟯ = ⊤) (hWitness : F⟮v⟯ = ⊤) :
    ∃ e : K ≃ₐ[F] L, e u = v := by
  let a := ((RatFunc.algEquivOfTranscendental u huTrans).trans (equivOfEq hu)).trans topEquiv
  let c := ((RatFunc.algEquivOfTranscendental v hvTrans).trans (equivOfEq hWitness)).trans topEquiv
  have ha : a RatFunc.X = u := RatFunc.algEquivOfTranscendental_X u huTrans
  have hc : c RatFunc.X = v := RatFunc.algEquivOfTranscendental_X v hvTrans
  exact ⟨a.symm.trans c, by rw [← hc, AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq a).2 ha.symm]⟩

theorem exists_iso_of_three_points (b : CopyFamilyHypotheses) (c : FieldIsoExtends) {C C' : SmoothCurveData E} (g : C.genus2 = 0) (g' : C'.genus2 = 0)
    (y : Fin 3 → C.RationalPoint2) (y' : Fin 3 → C'.RationalPoint2) (hy : Function.Injective y) (hy' : Function.Injective y') :
    ∃ f : C.X ≅ C'.X, f.hom ≫ C'.hom = C.hom ∧ ∀ k, (y k).1 ≫ f.hom = (y' k).1 := by
  obtain ⟨W, w⟩ := DerivationExtension5.valuationRingsAt b.toBaseIngredients C
  obtain ⟨W', w'⟩ := DerivationExtension5.valuationRingsAt b.toBaseIngredients C'
  obtain ⟨v, t, top, h⟩ := exists_generator_of_three_points b g w y hy
  obtain ⟨v', t', top', h'⟩ := exists_generator_of_three_points b g' w' y' hy'
  obtain ⟨e, rfl⟩ := exists_algEquiv_of_generators t' t top' top
  obtain ⟨f, h₁, h₂⟩ := c E C C' e
  refine ⟨f, h₁, fun k => h₂ _ _ fun a => ?_⟩
  have eq : e (threeUnits v' k) = threeUnits (e v') k := by fin_cases k <;> simp [threeUnits]
  have : (W (y k).centre2).comap (e : C'.field →+* C.field) = W' (y' k).centre2 := by
    refine unique2 (adjoin_three_point_coord_eq_top top' k) (fun a => ?_) (w'.base _) ?_ (h' k)
    · change e (algebraMap E _ a) ∈ W _
      rw [e.commutes]
      exact w.base _ _
    · rcases eq_or_ne (threeUnits v' k) 0 with z | z
      · rw [z, map_zero]
        exact one_pos
      · rw [← inv_inv (threeUnits v' k)]
        refine valuation_inv_lt_one2 fun m => not_valuation_inv_lt_one_of_mem (u := e (threeUnits v' k)⁻¹) (by simpa using z) m ?_
        rw [map_inv₀ e, inv_inv, eq]
        exact h k
  rw [w.mem, w'.mem, ← this]
  rfl

theorem change (b : CopyFamilyHypotheses) (c : FieldIsoExtends) {F : Type} [Field F] [NumberField F] [Algebra F E] {C₀ : SmoothCurveData F}
    {C : SmoothCurveData E} (g₀ : C₀.genus2 = 0) (g : C.genus2 = 0) (y₀ : Fin 3 → C₀.RationalPoint2) (y : Fin 3 → C.RationalPoint2)
    (hy₀ : Function.Injective y₀) (hy : Function.Injective y) : ∃ p : C.X ⟶ C₀.X, IsBaseChange2 p ∧
      p ⁻¹' (Set.range fun k => (y₀ k).centre2) = Set.range fun k => (y k).centre2 := by
  obtain ⟨⟨C', p, hp⟩, H⟩ := b.curve_base_change_properties F E C₀
  obtain ⟨g', e, he, -⟩ := H C' p hp
  obtain ⟨W, w⟩ := DerivationExtension5.valuationRingsAt b.toBaseIngredients C₀
  have hPEq : ∀ x, p (e x).centre2 = x.centre2 := fun x => (he x).ge rfl
  obtain ⟨f, h₁, h₂⟩ := exists_iso_of_three_points b c g (g'.trans g₀) y (e ∘ y₀) hy fun j k h =>
    hy₀ (w.centre _ _ (by rw [← hPEq, ← hPEq (y₀ k)]; exact congrArg (fun x : C'.RationalPoint2 => p x.centre2) h))
  have h₃ : ∀ k, f.hom (y k).centre2 = (e (y₀ k)).centre2 := fun k =>
    congrArg (fun q : Spec (.of E) ⟶ C'.X => q (IsLocalRing.closedPoint E)) (h₂ k)
  refine ⟨f.hom ≫ p, ?_, Set.ext fun x => exists_congr fun k => ⟨fun h => ?_, ?_⟩⟩
  · have : IsPullback f.hom C.hom C'.hom (𝟙 _) := .of_horiz_isIso ⟨by rw [h₁, Category.comp_id]⟩
    simpa [IsBaseChange2] using this.paste_horiz hp
  · refine f.hom.isOpenEmbedding.injective ((h₃ k).trans (Eq.symm ((he (y₀ k)).le ?_)))
    exact h.symm
  · rintro rfl
    exact ((congrArg p (h₃ k)).trans (hPEq _)).symm

end ThreePointedGenusZero

theorem three_point_family_of_split_line (b : CopyFamilyHypotheses) (c : FieldIsoExtends) (split : SplittingProperties2) (final_consequence : ThreePointLineFamilyExists) : GenusZeroFourPointHeightExists := by
  classical
  obtain ⟨Φ, s, hPhiAux, hSAux, hRest, H⟩ := final_consequence
  obtain ⟨P₀, σ₀, t, i, g₀, hi, hz, -⟩ := H 2 (by norm_num) (by norm_num)
  have g₁ := (((b.curve_base_change_properties _ _ P₀.C).2 _ _ σ₀.change).1).trans g₀
  have key : ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), ∃ w, P.C.genus2 = 0 → P.degree3 = 3 →
      Φ.HasHeight2 s ![1] 1 3 P w := fun F _ _ P => by
    by_cases h : P.C.genus2 = 0 ∧ P.degree3 = 3
    swap
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
    obtain ⟨E, _, _, _, -, -, hσ⟩ := (split F P F).2
    rw [h.2] at hσ
    obtain ⟨σ⟩ := hσ
    obtain ⟨p, hp, hy⟩ := ThreePointedGenusZero.change b c g₁ ((((b.curve_base_change_properties _ _ P.C).2 _ _ σ.change).1).trans h.1) σ₀.y σ.y
      σ₀.injective σ.injective
    obtain ⟨u, h₁, h₂⟩ := hRest ((σ.x.1 ≫ p ≫ i) (IsLocalRing.closedPoint E))
    obtain ⟨a, ha⟩ := (b.linearRelation _ E _ _ _).1.2 ⟨_, h₁⟩
    obtain ⟨a', ha'⟩ := (b.linearRelation _ E _ _ _).1.2 ⟨_, h₂⟩
    refine ⟨_, fun _ _ => ⟨E, _, inferInstance, _, σ, _, p ≫ i, a, a', hp.paste_horiz hi, ?_, ha, ha', rfl⟩⟩
    rw [σ.divisor, ← hy, ← σ₀.divisor, ← hz]
    rfl
  choose h hh using key
  exact ⟨h, Φ, _, _, s, ![1], 1, 0, hPhiAux, hSAux, one_pos, hRest, fun F _ _ P h₁ h₂ => ⟨_, hh F P h₁ h₂, by simp⟩⟩

theorem three_point_family_of_auxiliary_data (b : BaseIngredients) (S : WeightedCopyFamily.AuxiliaryParameterEstimates) (split : SplittingProperties2) : GenusZeroFourPointHeightExists :=
  three_point_family_of_split_line (copy_family_assembly S b) (curve_iso_of_function_field_equiv (copy_family_assembly S b)) split (three_point_line_family_exists b S)

end ArithmeticCore.SmoothCurveData
