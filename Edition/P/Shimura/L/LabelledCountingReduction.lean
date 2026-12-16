/- Reading edition
States the counting to family bound reduction in a version parametrized by an extended
label, assuming the auxiliary analytic and counting inputs.
-/

import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.Shimura.C.CountingFamilyBoundReduction

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura3.J
open PureShimura2 MixedShimura3.L MixedDatum Siegel2.F Matrix Metric MvPolynomial
open Siegel2 (NonzeroScalarProportional HasTranscendenceDegreeAtMost)
open MixedShimura2 (modular_uniform_below_budget FixesLowVectors toFiltration_smul2)
open MixedShimura2.N (subset_of_closed6 mem_closed_of_proportional projectively_equivalent_symm monomial_map_apply)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {κ κ' S : Type} (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (h3 : 3 ∣ M)
include a x₀ trace_mul_neg l1 h3
omit trace_mul_neg l1 h3
theorem _root_.MixedCoordinateModels.counting_family_reduction {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (y₀ : AuxiliaryConstructionInputs) (routing_lower_bound : SpecialLocalParametrization) (finite_integralChange_cover : integralBaseChangeFinite) (product_integralChange_input : integralChangeProduct) : MixedCoordinateModels.CountingAndFamilyBoundReduction level8 := fun am trace_mul_neg _ l1 routing_index_count_le_two_pow_T normExponent quadratic_limit_of_bounded_defect al two ju cn => by
  have key : ∀ g, ZilberPink3.holdsAtLevel level8 g fun M => ∀ r 𝔲 (D : MixedShimura2.AsympMonotone g r M 𝔲), 3 ∣ M → ∀ (B : MixedDatum g) (κ : Type) [Fintype κ] (θ : Vec2 B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => ZilberPink3.holdsAtLevel.mono (ZilberPink3.holdsAtLevel.conj2 (ZilberPink3.holdsAtLevel.conj2 (lb.good g) (al g)) (ZilberPink3.holdsAtLevel.conj2 (ZilberPink3.holdsAtLevel.conj2 (normExponent g) (quadratic_limit_of_bounded_defect g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨normExponent, quadratic_limit_of_bounded_defect⟩, ju⟩ r 𝔲 D h3 B κ _ θ hTheta hb => show (∀ V (ε : ℝ), Closed2 (B.X r) (coordForm (stateAt D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (coordForm (stateAt D.θ θ)) (toFamily2 M 𝔲 p) = k ∧
          MixedShimura2.Special2.smallAdmissibleCorrespondence 𝔲 N s.1 p.1 ∧ levelPowerOperator B.E N (B.flipFirstBlock p) (B.flipFirstBlock s)) → (∀ p ∈ F, ∀ q ∈ F, NonzeroScalarProportional (stateAt D.θ θ p) (stateAt D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, IsOptimalAt (B.X r) (stateAt D.θ θ) (toFamily2 M 𝔲) V p) ∧ largeCountForcesFamily (B.X r) (stateAt D.θ θ) (toFamily2 M 𝔲) (KernelTestBounds M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, FixesLowVectors γ ∧ ∃ δ ∈ B.D.level2 3, LevelFunction PP (min c₀ c₁) (modularAction γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.hSymmetricInput g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => MixedShimura2.N.integralChange_mono_const c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.hSubstitutionInput _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, hMem, hBound⟩ := quadratic_limit_of_bounded_defect r 𝔲 D h3 B κ θ hTheta hb
    have hTop := fun S Q => top (S := S) (Q := Q) a x₀ trace_mul_neg l1 h3 hg D hb.model.ne M0 (normExponent r 𝔲 D h3 B κ θ hTheta hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ hTheta hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((hMem ⊤).1 W).1 h).1) hBound (ju r 𝔲 D h3 B κ θ hTheta hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := exists_degree_bound a l1 D.symm x₀ y₀ trace_mul_neg two q
      refine (hTop _ _ (curveFromCount_of_product_approx a x₀ l1 D.symm q y₀ two (a.b.hMLeB2 g r M _ _ hg) hb fun β _ δ ε hε => localApprox_product_levels a x₀ l1 routing_lower_bound c0 hε finite_integralChange_cover product_integralChange_input q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, hScaleEq22, hUCondition, v6, hVConclusion⟩ := hF p m
      exact (nb _ s hs p (subset_of_closed6 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, hScaleEq22, hUCondition, Nat.cast_le.2 (Nat.le_floor v6), hVConclusion⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, mono7 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (hTop _ _ (curveFromCount_of_localApprox a l1 D.symm fun β _ δ ε hε => localApprox_of_level c0 hε finite_integralChange_cover cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, hScaleEq22⟩ := hF p m
    obtain ⟨hZMem, hZCondition, -⟩ := vertical_locus_preserves_hull_and_dim a l1 D.symm (subset_of_closed6 hV v) u
    rw [toFamily2, ← hZCondition] at hScaleEq22
    obtain ⟨γ₀, g1, δ₀, g2, w, hWMem, hZEqTransform⟩ := hScaleEq22.le (mem_orbit_hull ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z hZMem).1).1).1)
    obtain ⟨hWDomain, hSubset, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w hWMem
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((trace_mul_neg g r B).1 γ₀ (MixedShimura2.fixes_low_of_mem_level_group a.l g1) δ₀ (roundedWeight_le_scaled x₀.lv _ h3 g2)) ((trace_mul_neg g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, hRefinedCondition, hRefinedConclusion⟩ := t' l'
    obtain ⟨hTransformedMem, hTransformedCondition, hTransformedSpec, -⟩ := t2 w hWDomain
    rw [← show z = modularAction γ₀ δ₀ w from hZEqTransform] at hTransformedMem hTransformedCondition hTransformedSpec
    obtain ⟨-, t8, t9, -⟩ := hRefinedConclusion z hTransformedMem
    refine ⟨l'', t8 (hTransformedCondition ((((L _ _).1 v2).2 w).1 hWMem)), mono7 (hRefinedCondition _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (eval2 a x₀ trace_mul_neg l1 h3 routing_lower_bound routing_index_count_le_two_pow_T D.symm hTransformedMem (hTransformedSpec.ge.trans ?_))).trans (modular_action_preserves_canonical trace_mul_neg l1 D.symm i d hZMem).2.1.le)⟩
    rintro _ ⟨o, hOMem, rfl⟩
    exact hScaleEq22.ge ⟨γ₀, g1, δ₀, g2, o, hSubset.le hOMem, rfl⟩
  exact ⟨fun g => ZilberPink3.holdsAtLevel.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => ZilberPink3.holdsAtLevel.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩
end MixedShimura3.J
end
