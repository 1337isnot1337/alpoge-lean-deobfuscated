/- Reading edition
Proves that the model inputs imply the arithmetic descent statement. It also records an
iterated growth bound composition and shows that the specialisation predicate is stable
under ring homomorphisms.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.H.HypersurfaceModelStatementsGeneric
import P.AdditionalResults.B.BoundedPolynomialRelationsAndQuotients
set_option autoImplicit false

namespace ValuationHeights3.M
end ValuationHeights3.M
namespace DynamicalHeightDescent.M
open ValuationHeights3 ValuationHeights3.M
variable [HeightEliminationData]
open MvPolynomial BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta SupplementaryConsequences.B.Z
attribute [local irreducible] SupplementaryConsequences.slotDegree

theorem baseMultiplicity (a b k : ℕ) : T a (T b k) ≤ T (a + b + 1) k := boostedConfig (a + 1) b (Le.T a (j := 0) (.pairSub le_rfl))
theorem IsBoundedSpecialisation.map {ι K F K' F' : Type} [Field K] [Field F] [Field K'] [Field F'] {g : ℕ} {β : ι → K} {b : ι → F} (h : IsBoundedSpecialisation g β b)
    (φ : K →+* K') (ψ : F →+* F') : IsBoundedSpecialisation g (φ ∘ β) (ψ ∘ b) := by
  refine ⟨fun R => ?_, fun R r => ?_⟩ <;> rw [← aeval_mem_of_total_degree_le, ← aeval_mem_of_total_degree_le, map_eq_zero φ, map_eq_zero ψ]
  exacts [h.1 R, h.2 R r]
theorem model_inputs_give_descent_data : PeriodDomainReduction := fun sc chartData hBnd hIntLift hTransfer hInterp hPeriodPoints M κ δ D k G ok hG U G₀ u1 lo weightedMonomial hRegularOfDiff => by
  obtain ⟨σ, b, l, lb, hChartProps⟩ := chartData M κ δ D k G ok hG U u1 lo
  obtain ⟨hy, hm, hBndRest⟩ := hBnd M κ δ D σ _ hChartProps
  have id : ∀ x, x ≤ G₀ x := fun x => (self_le_T 60 x).trans (hRegularOfDiff x)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ T 30 k := l
  have t1 : 2 * T 30 k + 2 ≤ T 40 k := boostedConfig 2 30 (.add (.mul (j := 0) .discriminant_estimates_le_bound (.pairSub le_rfl)) .discriminant_estimates_le_bound)
  obtain ⟨k', S, hkLeNew, hSSpec, ne, al⟩ := sc G₀^[2] (weightedMonomial.iterate 2) (fun x => (id x).trans (id _)) BaseField _ b (T 40 k) (by omega)
  have up : ∀ a ≤ 60, T a k' ≤ G₀ k' := fun a h => (T_mono h le_rfl).trans (hRegularOfDiff k')
  rw [Fintype.card_fin] at hSSpec
  obtain ⟨Ω, _, _, β, top, hBetaSpec, ty⟩ := hIntLift _ b S k' (T 20 k') (by rw [Fintype.card_fin]; omega) (T_mono (by omega) le_rfl) al
    fun h => ne (exceptional_mono3 h (((baseMultiplicity 10 20 k').trans (up _ (by omega))).trans (id _)))
  have hAb : σ.Ab β := fun L _ _ _ =>
    have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
    hTransfer M κ δ σ L Qbar k' _ _ (l'.trans (by omega)) (ty.map _ (algebraMap BaseField Qbar)) hy
  obtain ⟨I, hOneLeITwo, hAlphaAddThree, hOneLeSecond, hScaledSecondLe, hSecondCubicLe⟩ := hInterp M κ δ σ Ω β hAb
  let ε := S.equivFin.symm
  let S' : Fin S.card ↪ Fin σ.s := ε.toEmbedding.trans (.subtype _)
  have hGoodFrom : ∀ j, T 2 k' ≤ j → B.StructuralData j (β ∘ S') β := fun j h => ⟨hBetaSpec.1.comp ε ε.injective, by
    have := hBetaSpec.2.1
    rw [Fintype.card_coe] at this
    rw [Fintype.card_fin]; omega, fun i => reductionDefect (f := Option.map ε.symm) (Option.map_injective ε.symm.injective) (by
      refine Eq.mpr (congrArg (Exceptional2 _) (funext ?_)) (hBetaSpec.2.2 i)
      rintro (_ | o)
      exacts [rfl, congrArg (fun t : S => β t) (ε.apply_symm_apply o)]) h⟩
  have hSelfLeT := self_le_T 2 k'
  refine ⟨T 30 k', hkLeNew.trans (self_le_T _ _), ?_, ⟨⟨σ.s, σ.t, _, by omega, b, lb, S', fun h => ne (reductionDefect (t := fun t : S => b t) ε.injective h
    (weightedMonomial (up _ (by omega)))), Ω, β, top, hGoodFrom _ (T_mono (by omega) le_rfl), I, hOneLeITwo.1, hAlphaAddThree, hOneLeSecond, σ.f, σ.c, hScaledSecondLe, hSecondCubicLe, hChartProps.sp, σ.e, hChartProps.par.ind, _,
    ⟨hChartProps.par.off, _, by omega, hm⟩, fun m => ?_⟩⟩⟩
  · refine ((up _ (by omega)).trans (weightedMonomial (hSSpec.trans ((weightedMonomial.iterate 2).iterate _ ((T_mono (by omega) le_rfl).trans (hRegularOfDiff k)))))).trans ?_
    rw [← Function.iterate_mul, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply' G₀]
    exact Function.monotone_iterate_of_id_le id (le_trans (by omega) (T_mono (j := 40) (by omega) le_rfl)) k
  obtain ⟨L, _, _, _, _, x, a1, a2, a3, hPointsSpec, hPointsRest⟩ := hPeriodPoints M κ δ σ Ω β hAb I hOneLeITwo _ S' (T 2 k') m (l'.trans (by omega)) (hGoodFrom _ le_rfl)
  exact ⟨L, _, ‹_›, ‹_›, _, x, a1, a2, a3, fun i l => exceptional_mono3 (hPointsSpec i l) ((baseMultiplicity 25 2 k').trans (T_mono (by omega) le_rfl)), fun z h =>
    hPointsRest _ z (ty.map (RingHom.id Ω) (algebraMap BaseField Qbar)).1 fun i => hBndRest _ (h i).1 (h i).2.1 (h i).2.2⟩

end DynamicalHeightDescent.M
