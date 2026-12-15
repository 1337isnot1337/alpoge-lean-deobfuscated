/- Reading edition
Constructs component valuation rings for an ultraproduct valuation problem, treating the
whole field separately by choosing the whole field in every component.
-/

import P.Arithmetic.H.HeightComparisonHypothesisLadder
import P.Arithmetic.P.PointValuesUnitsAndUltraproducts

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

theorem exists_component_valuation_rings (_ : HypWithMatrixDescent) : ValuationLiftsFromFactors := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc hE hK M fn O hO
  by_cases top : O = ⊤
  · exact ⟨fun _ => ⊤, fun _ _ => trivial, fun z _ _ _ => top ▸ trivial⟩
  obtain ⟨u, u1, huSpec⟩ := copy_family_assembly.hDiscriminant2 K M fn.ex ⟨fn.ex, fun x hx =>
    (minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K
      (minpoly.irreducible hx.isIntegral)))⟩ O hO top
  obtain ⟨w, hw⟩ := hl.1 u
  have : ∀ k, ∃ (P : ValuationSubring (L k)) (c : E k), Over (E k) P ∧ (w k ∈ P → w k = algebraMap _ _ c) := fun k => by
    by_cases a : IsIntegral (E k) (w k)
    · obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one (E k) _ (IsAlgClosed.degree_eq_one_of_irreducible _
        (minpoly.irreducible a))
      exact ⟨⊤, c, fun _ => trivial, fun _ => hc.symm⟩
    · have m : w k ∉ (integralClosure (E k) (L k)).toSubring := a
      have : IsIntegrallyClosedIn (integralClosure (E k) (L k)).toSubring (L k) :=
        inferInstanceAs (IsIntegrallyClosedIn (integralClosure (E k) (L k)) (L k))
      obtain ⟨V, v1, v2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn m
      exact ⟨V, 0, fun c => v1 (Subalgebra.algebraMap_mem _ c), fun h => (v2 h).elim⟩
  choose P c p1 p2 using this
  obtain ⟨R, hR, -⟩ := copy_family_assembly.uniformBound3 𝒰 L Ω ℓ (fun k _ => P k) hl fun k => ⟨fun _ _ => le_rfl,
    fun _ _ _ a _ => mul_mem a, fun _ _ _ a _ => add_mem a, (P k).mem_or_inv_mem,
      fun N => by simpa using p1 k ((N : ℕ) : E k)⁻¹⟩
  simp only [exists_const, SetLike.mem_coe] at hR
  have eq : R.comap (algebraMap M Ω) = O := by
    by_contra n
    have := huSpec _ n fun a => by
      obtain ⟨a, rfl⟩ := he.1 a
      exact (congrArg (· ∈ R) (hc a)).mpr ((hR _).2 (.of_forall fun k => p1 k _))
    have := (PointValuesAndUnits.ultraproduct_eq_iff_eventually_eq hl).2 (((hR w).1 (hw ▸ this)).mono p2)
    rw [← hc, hw] at this
    exact u1 ((Subtype.ext this : u = algebraMap K M (e c)) ▸ hO _)
  refine ⟨P, p1, fun z w a b => eq ▸ ?_⟩
  exact (congrArg (· ∈ R) a).mpr ((hR w).2 b)

end ArithmeticCore.Pipeline.Localization5
