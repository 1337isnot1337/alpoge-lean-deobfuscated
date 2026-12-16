/- Reading edition
Produces a generating relation for a point over a transcendence basis, identifies regular
elements with a graded section space, and derives a scaled bound statement from
coefficient data.
-/

import P.UniformPoints.S.SpecializationOfGeneralTypeSubfields
import P.AdditionalResults.B.BoundedDegreeFieldGenerators
import P.UniformPoints.R.RationalFunctionFiberFiniteness
import P.UniformPoints.G.GeneratingBasesAndDegreeEstimates
import P.UniformPoints.M.MinimalRelationDegreeBounds
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.RelationDegreeFromGrowth.S
open MvPolynomial IntermediateField Set Module GT
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem hyp {n : ℕ} {w : Option (Fin n) → L} (tb : IsTranscendenceBasis k (w ∘ some)) :
    ∃ R : MvPolynomial (Fin (n + 1)) k, aeval (w ∘ finSuccEquiv n) R = 0 ∧ ∀ P, aeval (w ∘ finSuccEquiv n) P = 0 → R ∣ P := by
  have hElimEq : (fun o : Option (Fin n) => o.elim (w none) (w ∘ some)) = w := funext (by rintro (_ | _) <;> rfl)
  have hNotIndep : ¬ AlgebraicIndependent k w := fun i => (tb.1.option_iff_transcendental (w none)).1 (hElimEq.symm ▸ i) (tb.isAlgebraic.1 _)
  obtain ⟨R, z, p⟩ := (RingHom.ker_isPrime (aeval (R := k) w)).exists_mem_prime_of_ne_bot (mt algebraicIndependent_iff_ker_eq_bot.2 hNotIndep)
  have a := UniformPoints2.Specialization18.S.prob (a := w none) tb.1 p (hElimEq.symm ▸ z)
  rw [hElimEq] at a
  refine ⟨rename (finSuccEquiv n).symm R, ?_, fun P u => ?_⟩
  · rw [aeval_rename, Function.comp_assoc, Equiv.self_comp_symm]; exact z
  · have := map_dvd (rename (finSuccEquiv n).symm) (a.1 (rename (finSuccEquiv n) P) (by rwa [aeval_rename]))
    rwa [rename_rename, Equiv.symm_comp_self, rename_id_apply] at this
theorem regular_iff_mem_in_width {n : ℕ} (D : Fin n → Derivation k L L) (j : ℕ) (g : L) : Regular2 D j g ↔ g ∈ UniformBounds2.inWidth D j := by
  refine ⟨fun h => UniformBounds2.mem_weightedDerivationSpace_iff.2 fun O o => ?_, fun h O o o' => ?_⟩
  · obtain ⟨a, u, e⟩ := h O o.1 o.2
    refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
    rw [one_mul, ← map_pow]
    exact (O.valuation_le_iff _ _).2 ⟨a, e.symm⟩
  · obtain ⟨u, hu, l⟩ := UniformBounds2.mem_weightedDerivationSpace_iff.1 h O ⟨o, o'⟩
    rw [one_mul, ← map_pow] at l
    obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 l
    exact ⟨a, fun i => ⟨u i, hu i⟩, e.symm⟩
theorem restricts_of_homogeneous_coefficients (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) : UniformPoints2.S.SectionGrowthBoundsFromAffinePresentation := by
  intro va hAux k L _ _ _ _ _ n v z D gt tb hDiagOne ev
  have coordForm : UniformBounds2.TranscendenceBasisWithDualDerivations z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun hDiagOne a) b).trans Matrix.one_apply⟩
  have sp : ∀ j, Submodule.span k {g | Regular2 D j g} = UniformBounds2.inWidth D j := fun j => by
    rw [show {g | Regular2 D j g} = (UniformBounds2.inWidth D j : Set L) from Set.ext (regular_iff_mem_in_width D j), Submodule.span_eq]
  have lv := derivation_space_properties_proof k L gt.1 (Fin n) z D coordForm
  have : SetLike.GradedMonoid (UniformBounds2.inWidth D) :=
    { one_mem := (regular_iff_mem_in_width D 0 1).1 fun O _ _ => ⟨1, fun _ => 1, by rw [pow_zero, mul_one]; rfl⟩
      mul_mem := fun i j _ _ a b => (lv i).2.1 j (Submodule.mul_mem_mul a b) }
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (n + 12) := ⟨_, rfl⟩
  obtain ⟨g, hRegular, a, w, hWidthBound, hDistLe, ternaryWeights⟩ := UniformPoints2.BoxSectionComparison.S.embed2 gt.1 tb (va n k L z D gt.1 UniformBounds2.BoundedFieldRepresentations.interp tb hDiagOne gt m hm.ge)
    fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  simp only [sp] at ternaryWeights
  obtain ⟨R, z, h⟩ := hyp hWidthBound
  have d := add_two_pow_two_pow_le hm (indexWeight (hm ▸ Nat.two_pow_pos _) _ h (UniformBounds2.inWidth D) (fun j => (lv j).1) (ev.mono fun j u => by rwa [sp] at u) hRegular ((regular_iff_mem_in_width D m g).1 a) fun i => ternaryWeights _)
  have f := hAux k L (n + 1) R.totalDegree _ (w ∘ finSuccEquiv n) ⟨{R}, fun A e => (congrArg _ e).le, rfl⟩ (gen z h)
    (by rwa [(finSuccEquiv n).surjective.range_comp])
  have l := (Nat.cast_le (α := ℕ∞)).2 (Nat.pow_le_pow_right two_pos d)
  exact ⟨f.1.trans l, fun W _ _ q => (f.2 W q).trans l⟩
end UniformPoints2.RelationDegreeFromGrowth.S
