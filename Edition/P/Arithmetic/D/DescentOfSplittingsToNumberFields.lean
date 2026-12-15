/- Reading edition
Extends field embeddings across algebraic extensions and descends splittings to number
fields, proving the valuation domination property from the generic sequence bundle.
-/

import P.Arithmetic.C.CurveBaseChangeAndPoleSpaces
import P.Arithmetic.R.RealizationSubfieldDescent

noncomputable section
namespace ArithmeticCore.Pipeline
open IntermediateField SmoothCurveData coordinateData.V

namespace Descent3

theorem exists_ring_hom_extending_constants {E₀ N₀ E N k M : Type} [Field E₀] [PerfectField E₀] [Field N₀] [Field E] [Field N] [Field k]
    [Field M] [Algebra E₀ N₀] [Algebra E N] [Algebra k M] [Algebra E₀ E] [Algebra E k] [Algebra E₀ k]
    [IsScalarTower E₀ E k] [ha : Algebra.IsAlgebraic E₀ E] (hN : IsFunctionField2 E₀ N₀) {i : N₀ →+* N} {i' : N₀ →+* M}
    (h : ∀ a, i (algebraMap E₀ _ a) = algebraMap E _ (algebraMap E₀ E a)) (ht : adjoin E (Set.range i) = ⊤)
    (h' : ∀ a, i' (algebraMap E₀ _ a) = algebraMap k _ (algebraMap E₀ k a)) :
    ∃ θ : N →+* M, (∀ f, θ (i f) = i' f) ∧ ∀ a, θ (algebraMap E N a) = algebraMap k M (algebraMap E k a) := by
  let _ : Algebra N₀ N := i.toAlgebra
  let _ : Algebra E₀ N := ((algebraMap E N).comp (algebraMap E₀ E)).toAlgebra
  let _ : Algebra E₀ M := ((algebraMap k M).comp (algebraMap E₀ k)).toAlgebra
  have : IsScalarTower E₀ E N := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E₀ N₀ N := .of_algebraMap_eq fun a => (h a).symm
  have : IsScalarTower E₀ k M := .of_algebraMap_eq fun _ => rfl
  have := (weighted_copy_family_properties.hSecondCompanion2 E₀ N₀ E N hN ha ht).1
  let f : N₀ →ₐ[E₀] M := { i' with commutes' := h' }
  let g : E →ₐ[E₀] M := (IsScalarTower.toAlgHom E₀ k M).comp (IsScalarTower.toAlgHom E₀ E k)
  exact ⟨(Algebra.pushoutDesc N f g fun _ _ => mul_comm _ _).toRingHom, Algebra.pushoutDesc_left N f g _,
    Algebra.pushoutDesc_right N f g _⟩

theorem split (h : Pipeline.IntegralClosureProperties) {F E₀ : Type} (k : Type) [Field F] [Field E₀] [NumberField E₀] [Field k]
    [IsAlgClosed k] [CharZero k] [Algebra F E₀] [Algebra E₀ k] [Algebra.IsAlgebraic E₀ k] {P : Pair F} {m : ℕ}
    (τ : P.Split2 E₀ m) : ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : hasGraphSizeBound k M) (y : Fin m → Place2 k M),
    coordinateData.V.genus2 k M = τ.C.genus2 ∧ Function.Injective y ∧ ∀ σ : PointedAtlas m,
      σ.HasRelativeHeightBounds k (Set.range fun j => (y j).1.valuationSubring) → ∃ (E : Type) (_ : Field E) (_ : NumberField E)
        (_ : Algebra F E) (τ : P.Split2 E m),
          σ.HasRelativeHeightBounds E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = localRing2 (τ.y j).centre2} := by
  obtain ⟨C', p', i', e', hp', hg', hi', ht', hBaseFirst, hBaseSecond⟩ := exists_refinement5 (E' := k) τ.C
  obtain ⟨hF, -, hG, -⟩ := curveFieldComparison k C'
  have fn : hasGraphSizeBound k C'.field := ⟨hF.1⟩
  obtain ⟨y, hy, hy'⟩ := exists_refinement4 C'
  refine ⟨C'.field, inferInstance, inferInstance, fn, fun j => y (e' (τ.y j)), (genus_eq_of_has_riemann_roch_genus h hG).trans hg', ?_,
    fun σ ⟨Φ⟩ => ?_⟩
  · let _ : Algebra F k := ((algebraMap E₀ k).comp (algebraMap F E₀)).toAlgebra
    have : IsScalarTower F E₀ k := .of_algebraMap_eq fun _ => rfl
    exact hy.comp (baseChangeSplit τ e' hp' hBaseFirst).injective
  obtain ⟨s, hs, hΦ⟩ := finite_preimage Φ ht'
  have := hs.to_subtype
  have fin : FiniteDimensional E₀ (adjoin E₀ s) :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hsSubAdjoin : s ⊆ adjoin E₀ s := subset_adjoin _ _
  generalize adjoin E₀ s = E at fin hsSubAdjoin
  have hNumberFieldE : NumberField E := .of_module_finite E₀ E
  let algFE : Algebra F E := ((algebraMap E₀ E).comp (algebraMap F E₀)).toAlgebra
  have : IsScalarTower F E₀ E := .of_algebraMap_eq fun _ => rfl
  obtain ⟨C, p, i, e, hp, -, hi, ht, he, hO⟩ := exists_refinement5 (E' := E) τ.C
  obtain ⟨θ, h1, h2⟩ := exists_ring_hom_extending_constants (curveFieldComparison E₀ τ.C).1 hi ht hi'
  refine ⟨E, inferInstance, hNumberFieldE, algFE, baseChangeSplit τ e hp he, ?_⟩
  let _ : Algebra C.field C'.field := θ.toAlgebra
  have : IsScalarTower E C.field C'.field := .of_algebraMap_eq fun a => (h2 a).symm
  have r : Set.range i' ⊆ Set.range θ := by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, h1 f⟩
  obtain ⟨a, b, c⟩ := hΦ E.toSubfield θ.fieldRange hsSubAdjoin r fun a ha => ⟨_, h2 ⟨a, ha⟩⟩
  refine nonempty_realization_descent (N := C.field) (curveFieldComparison E C).1 (top_unique (ht'.ge.trans (adjoin.mono _ _ _ r))) Φ
    (fun x => ⟨⟨_, a x⟩, rfl⟩) b c fun O O' o o' d => exists_congr fun j => ?_
  refine .trans ?_ (hO (τ.y j) O o).symm
  refine .trans ?_ ((hBaseSecond (τ.y j) O' o').trans (forall_congr' fun f => by rw [← d, ← h1]; exact Iff.rfl))
  rw [← hy']
  exact ⟨fun z => z ▸ rfl, fun z => (ValuationSubring.toSubring_injective z).symm⟩

end Descent3

theorem valuation_domination_of_generic_sequence (h : HypGenericSequence) : SplitPairRelativeHeightBounds := by
  rintro F _ _ P _ rfl
  obtain ⟨E₀, _, _, _, -, -, ⟨τ⟩⟩ := (importedSplittingProperties F P F).2
  have : Module.Finite F E₀ := .of_restrictScalars_finite ℚ F E₀
  let _ : Algebra E₀ (AlgebraicClosure ℚ) := (IsAlgClosed.lift : E₀ →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom.toAlgebra
  have : Algebra.IsAlgebraic E₀ (AlgebraicClosure ℚ) := .tower_top (K := ℚ) E₀
  rw [← ((curve_base_change_properties F E₀ P.C).2 τ.C τ.p τ.change).1]
  exact Descent3.split h.closure _ τ

end ArithmeticCore.Pipeline
