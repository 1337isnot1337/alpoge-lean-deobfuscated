/- Reading edition
Gives label parametrized versions of the product model orbit criterion and the coordinate
comparison statement for the mixed Shimura setting.
-/

import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.Shimura.T.ThetaModelsAndOrbitCriteria

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura3.M
open MvPolynomial PureShimura2 MixedShimura3.T MixedShimura3.L MixedDatum
open Finsupp (degree mapDomain)
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (Closed2 formsOver coordForm)
open MixedShimura2 (Over over_iff_exists_map over_X over_C eval_bind kerFixedField co)
open MixedShimura2.C (over_rename2 over_monomial_one normExponent eval_monomial_eq_mul weightCharacter co_ne_zero)
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}
theorem _root_.MixedCoordinateModels.product_model_criterion {level8 : ℕ} (a : OptimalSubvarietyInputs) : MixedCoordinateModels.ProductModelAndOrbitCriterion level8 := fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(stateAt _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := proportional_of_segre_proportional p (tensor_ne_zero4 (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (mem_unipotent_slice_iff a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    tensor_proportional2 ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (act2 δ) ((mem_unipotent_slice_iff a D.symm u).1 t).2)⟩)⟩⟩
theorem _root_.MixedCoordinateModels.coordinate_comparison_holds {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) : MixedCoordinateModels.CoordinateComparisonAndActionGraphs level8 := fun g => ZilberPink3.holdsAtLevel.mono (lb.good g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
  have hBoundAux := a.b.hMLeB2 g r M c 𝒮 hg
  obtain ⟨_, m⟩ := (a.b.hDefMatrix g r M c 𝒮 hg).1
  obtain ⟨N, hN⟩ := MixedShimura2.C.exists_common_monomial_degree D
  have mm : ∀ {γ δ}, MixedShimura2.FixesLowVectors γ → δ ∈ B.D.level2 3 → ∀ p ∈ B.X r, modularAction γ δ p ∈ B.X r := fun u v p h =>
    ⟨MixedShimura2.arithmeticAction_mem_of_terms a.G a.l u h.1, HasLocalProductExpansion.arithmeticAction_mem_of_terms x.lv v h.2⟩
  have fwd : ∀ {γ δ}, MixedShimura2.FixesLowVectors γ → δ ∈ B.D.level2 3 → ∀ f ∈ coordForm (MixedDatum.stateAt D.θ θ), ∃ f' ∈ coordForm (MixedDatum.stateAt D.θ θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (modularAction γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨c, ι, h⟩ := mono a hBoundAux D u
    obtain ⟨G, g1, g2⟩ := ratio_scalar_descends x b (HasLocalProductExpansion.mem_level_one_of_isAut x.lv (HasLocalProductExpansion.isAut_unipotent_real x.lv v))
    refine ⟨_, ⟨_, bind₁ (fun i => C (c i.1) * rename (ι i.1, ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    refine (homogeneous_zero_iff_of_proportional hP (tensor_proportional2 (h _ w.1) (g2 _ w.2))).symm.trans (Eq.congr_left ((eval_bind _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, htPos2, mul_assoc]
    exact congrArg _ ((eval_segre_rename_right (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  refine ⟨(stateAt _ _ _ _ _ _ _ _ _ _ m b.model).1, fun K => ⟨fun W => ⟨fun h => ⟨segre_closed_of_polynomial_maps (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2)
    (φ' := fun p => D.θ p.1) (ψ' := fun p => θ p.2) (fun i => monomial (D.α i) 1) .X (fun _ => over_monomial_one K _) (over_X K)
      (fun p w => ⟨⟨co_ne_zero hBoundAux w.1, b.model.ne _ w.2⟩, fun t t0 => ⟨?_, proportional_eval_scaled_variables _ t0⟩⟩) h, fun p w z u => ?_⟩, fun ⟨h, st⟩ =>
      closed_theta_of_closed_coordinates a D Prod.fst (ψ := fun p => θ p.2) (fun p w => ⟨w.1, b.model.ne _ w.2⟩) (fun p w T u =>
        ⟨(T, p.2), st p w ((mem_unipotent_slice_iff a D.symm ((closed_iff_common_zero_locus.1 h).1 w)).2 ⟨u, rfl⟩), rfl, rfl⟩) h⟩, fun p w => ?_⟩, fun γ u δ v =>
    ⟨fun p z h => ⟨h.1, h.2 ▸ mm u v p h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mm (MixedShimura2.fixes_low_inv a.l u) (inv_mem v) p h, by
      simpa only [inv_inv] using (action_inv_cancel4 a (MixedShimura2.fixes_low_inv a.l u) δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y =>
        ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩, fun f h => (fwd (MixedShimura2.fixes_low_inv a.l u) (inv_mem v) f h).imp fun f' y =>
        ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mm u v p h.1), action_inv_cancel4 a u δ h.1]⟩⟩⟩
  · simp only [eval_monomial_eq_mul, one_mul]
    exact MixedShimura2.C.proportional_homogeneous_monomials hN ⟨t, t0, rfl⟩
  · obtain ⟨s, h⟩ := closed_iff_common_zero_locus.1 h
    obtain ⟨u1, hU1Eq⟩ := (mem_unipotent_slice_iff a D.symm (s w)).1 u
    exact h z ⟨u1.1, hU1Eq ▸ (s w).2⟩ fun f y e => (MixedShimura2.eq_zero_iff_of_proportional y (tensor_proportional2 ((D.sep _ (s w).1 _ u1.1).2 (MixedShimura2.mem_orbit_hull _ u1))
      ⟨1, one_ne_zero, by rw [hU1Eq, one_smul]⟩)).2 (e p w)
  · have e1 : MixedShimura2.growthRate K (MixedDatum.stateAt D.θ θ p) = _ := segre_growth_rate_add a.k.hRK (D.model.ne _ w.1) (b.model.ne _ w.2)
    have e2 : MixedShimura2.growthRate K (MixedDatum.stateAt (co M) θ p) = _ := segre_growth_rate_add a.k.hRK (co_ne_zero hBoundAux w.1) (b.model.ne _ w.2)
    obtain ⟨bounded_preds_definable, exists_scalars_is_formula, -, hDefinable⟩ := ((a.b.hBoundInput3 g r M c 𝒮 hg 𝔲 D).2.1 (kerFixedField K (θ p.2))).2.2 _ w.1
    rw [e1, e2, add_assoc]
    refine ⟨Nat.add_le_add_left bounded_preds_definable _, Nat.add_le_add_left exists_scalars_is_formula _, fun s => congrArg _ (hDefinable fun T u => ⟨u.1, ?_⟩)⟩
    rintro _ ⟨n, P, hP, o, rfl⟩
    exact vanishing_on_fixed_second_fiber (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2) (q := (T, p.2)) (s ((mem_unipotent_slice_iff a D.symm w).2 ⟨u, rfl⟩)) rfl
      (tensor_ne_zero4 (co_ne_zero hBoundAux u.1) (b.model.ne _ w.2)) hP o
end MixedShimura3.M
end
