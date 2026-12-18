/- Reading edition
Shows sets cut out over ℂ descend to a countable field when Galois stable, and that
proportional coordinate vectors give equivalent theta coordinates under the invariance
hypothesis.
-/

import P.SpecialPoints.L.LocalEquivalenceHeightBoundStatements
import P.SpecialPoints.O.OptimalBoundsUnderCoordinateChanges
import P.SpecialPoints.T.ThetaLevelCountingTransfer
import P.Siegel.G.GaloisTorsionFieldStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FinitenessProof.ProjectiveImageBounds
open PureShimura2 PureShimura2.Datum2 MvPolynomial PureShimuraBounds2.termModel Closure3 Closure3.CoordinateBoundTransfer
open Siegel2 (NonzeroScalarProportional)
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)
section
variable {B κ μ : Type} {X V : Set B} {θ : B → κ → ℂ}
theorem projective_descent_of_finite_coords [Fintype κ] (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) {K : Subfield ℂ} {δ : ℕ} (n : Countable K) (c : IsCutOutByHomogeneousEquations X θ Set.univ δ V)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, NonzeroScalarProportional (σ ∘ θ y) (θ y')) : IsCutOutByHomogeneousEquations X θ K δ V := by
  have d := dq B κ V θ K n fun σ s y m => (h σ s y m).imp fun _ u => ⟨m, u.1, u.2⟩
  obtain ⟨𝒢, g, e⟩ := c
  refine ⟨{Q | CoordDual K δ Q ∧ ∀ y ∈ V, eval (θ y) Q = 0}, fun _ q => q.1, Set.ext fun y =>
    ⟨fun m => ⟨(e.le m).1, fun Q q => q.2 y m⟩, fun m => e.ge ⟨m.1, fun P p => ?_⟩⟩⟩
  obtain ⟨⟨k, l, v⟩, -⟩ := g P p
  refine Submodule.span_induction (p := fun Q _ => eval (θ y) Q = 0) (fun Q q => m.2 Q ⟨⟨⟨k, l, q.1⟩, q.2.1⟩, q.2.2⟩) (map_zero _)
    (fun _ _ _ _ a b => ?_) (fun _ _ _ a => ?_) (d k P v fun x u => (e.le u).2 P p)
  · rw [map_add, a, b, add_zero]
  · rw [smul_eval, a, mul_zero]
theorem equiv_of_proportional_coords {p : B → μ → ℂ} (h : IsAdmissible14 X θ p) {x y : B} (u : x ∈ X) (v : y ∈ X) {τ : ℂ} (e : p x = τ • p y) : NonzeroScalarProportional (θ x) (θ y) := by
  obtain ⟨-, t, n, P, p1, p2, hIffAll⟩ := h x u
  have a := (hIffAll x u).2 p2
  have b := (hIffAll x u).1
  simp only [e, fun i => MixedShimura2.toFiltration_smul2 (p1 i) τ (p y)] at p2 b
  refine ⟨θ y t / θ x t, div_ne_zero ((hIffAll y v).2 (right_ne_zero_of_mul p2)) a, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a]
  exact mul_right_cancel₀ p2 (by linear_combination τ ^ n * θ x t * (hIffAll y v).1 i - θ y t * b i)
theorem fixed_data_transfer (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : ∀ m, σ (P.coeff m) = P.coeff m) (x : κ → ℂ) : eval (σ ∘ x) P = σ (eval x P) := by
  have := map_eval σ.toRingHom x P
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (h n)] at this
  exact this.symm
end
theorem countable_of_finitely_generated {d : ℕ} {K : IntermediateField ℚ ℂ} (h : FinitelyGeneratedOfDegree2 d K) : Countable K.toSubfield := by
  obtain ⟨m, t, L, -, h1, -, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (Set.range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact this
theorem projective_equiv_of_conjugate_cone_eq {D : Datum2} {κ : Type} {r k l : ℕ} {θ : Vec2 D.n ℝ → κ → ℂ} {θ' : Fin r → Frame2 D.L D.y₀ → ℂ} {Θ a} (ch : ThetaCoordinateChange D θ θ' Θ k l a)
    {σ : ℂ ≃+* ℂ} (s : ∀ m i, σ ((a m).coeff i) = (a m).coeff i) {x y y'} (u : x ∈ D.X) (v : y ∈ D.X) (v' : y' ∈ D.X)
    (p : NonzeroScalarProportional (σ ∘ θ y) (θ x)) (e : (σ ∘ ·) '' cone2 D.L D.y₀ θ' {y} = cone2 D.L D.y₀ θ' {y'}) : NonzeroScalarProportional (σ ∘ θ y) (θ y') := by
  rw [ch.cone y v, ch.cone y' v'] at e
  obtain ⟨_, rfl, t, -, e : σ ∘ Θ y = _⟩ := e.le ⟨Θ y, ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩, rfl⟩
  obtain ⟨⟨c, c0, p⟩, ⟨s₁, -, e₁⟩, s₂, s0, e₂⟩ := And.intro p (And.intro (ch.par y v) (ch.par x u))
  obtain ⟨j, z : Θ x j ≠ 0⟩ := Function.ne_iff.1 (ch.inv x u).1
  obtain ⟨c', c1, p'⟩ := equiv_of_proportional_coords ch.inv u v' (τ := c ^ k * (σ s₁ * σ (Θ y j) ^ l) / (s₂ * Θ x j ^ l) * t) (by
    rw [mul_smul, ← e]
    refine funext fun i => ?_
    have a1 : eval (θ y) (a (i, j)) = s₁ * (Θ y i * Θ y j ^ l) := congrFun e₁ (i, j)
    have a2 : eval (θ x) (a (i, j)) = s₂ * (Θ x i * Θ x j ^ l) := congrFun e₂ (i, j)
    rw [p, MixedShimura2.toFiltration_smul2 (ch.hom.2 _), fixed_data_transfer σ (s _), a1, map_mul, map_mul, map_pow] at a2
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero s0 (pow_ne_zero l z)), Function.comp_apply]
    linear_combination -a2)
  exact ⟨c' * c, mul_ne_zero c1 c0, by rw [p', p, smul_smul]⟩

theorem algebraic_of_fiber_relation (dq : Siegel2.uniformHeightOrSubspace.galoisClosedDescent) (lv : PureShimura2.F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion) (hIL : UniformHomogeneousDependence) (dim : coordinateDependenceTransfer) : scaledIntegralityTransitivity :=
    fun D M κ _ θ 𝒯 _ _ B r θ' Θ k l a ζ b C kappa ch hNOneLeKZero hTagCapacity hIndexCardLe hCostLeSize al co powAct h Λ u g V δ d e K e0 f ⟨T, t1, t2⟩ st => by
  obtain ⟨-, h⟩ := h Λ u g V ⟨T, fun f m => (t1 f m).imp fun _ => And.right, t2⟩
  have hVSubX : V ⊆ D.X := fun y m => (t2.le m).1
  obtain ⟨d0, K', f', z', hPrimElt, rk⟩ := exists_bounded_extension_containing f al
  have hCoeffMem : ∀ m i, (a m).coeff i ∈ K' := fun m i => IntermediateField.adjoin_simple_le_iff.2 z' (co m i)
  have hBPos : 0 < b := by omega
  obtain ⟨prodB2, ω, o, n, h⟩ := h δ _ (b * e) K' (Nat.mul_pos hBPos e0) f' z' (projective_descent_of_finite_coords dq (K := K'.toSubfield) (countable_of_finitely_generated f') (F.hDet5 lv fr ho hOrderAux B
    ⟨T, fun f m => (t1 f m).imp fun _ z => ⟨z.1, z.2.1, z.2.2, fun γ i => z.2.3 γ (u i), z.2.4⟩, t2⟩) fun σ s y m =>
      let ⟨y', m', q⟩ := st σ (fun z i => s z (hPrimElt i)) y m
      let ⟨_, hMax2, p⟩ := powAct σ (s ζ z') y (hVSubX m)
      ⟨y', m', projective_equiv_of_conjugate_cone_eq ch (fun j i => s _ (hCoeffMem j i)) hMax2 (hVSubX m) (hVSubX m') p q⟩)
  have o' := slotDegree_mul_pow_le_mul_rpow (c' := slotDegree 3 b * (C δ (b * e) + C δ 1 + 1) ^ b) d0 hBPos e0 o (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b))
  refine ⟨prodB2, (Nat.cast_le.2 (n.trans ((ω.le_succ.trans (Nat.le_self_pow hBPos.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))).trans o', fun W m => ?_⟩
  obtain ⟨⟨w, hWidthBound, hWeightSpec, weights, hScaleLe⟩, S, s, A, s1, s2⟩ := h W m
  choose P p0 p1 p2 using fun c : Fin (w + 2) → Fin r => hIL _ κ (Fin r) θ K K' w ω k b W (fun j i => a (c i, j)) hPrimElt rk hTagCapacity
    ((Fintype.card_fin r).trans_le hIndexCardLe) (hWidthBound.trans hTagCapacity) hCostLeSize hNOneLeKZero weights fun j i => ⟨ch.hom.2 _, hCoeffMem _⟩
  refine ⟨⟨_, cut_out_over_field_of_theta_equations ch ⟨Set.range fun c => rename c (P c), Set.forall_mem_range.2 fun c => F.polynomial_bound_rename2 (K := K.toSubfield) (p1 c) c, rfl⟩ o',
    hScaleLe _ (fun y m => ⟨hWeightSpec m, Set.forall_mem_range.2 fun c => (eval_rename _ _ _).trans
      ((p1 c).1.elim fun n v => (finiteness_branch_of_auxiliary_results ch (hWeightSpec m) c v.2).1 (p2 c y m))⟩) fun Y hY y2 => dim D κ r θ θ' Θ k l a ch Y w _ y2 fun c =>
        ⟨P c, p0 c, ⟨(p1 c).1, fun _ => trivial⟩, fun y m => (eval_rename _ _ _).symm.trans ((hY m).2 _ ⟨c, rfl⟩)⟩⟩,
    S, s, A, fun x m i => (s1 x m i).trans ?_, s2⟩
  have : C δ 1 * (d * b) ≤ slotDegree 3 b * (C δ (b * 1) + C δ 1 + 1) ^ b * d := by
    rw [mul_comm d, ← mul_assoc, mul_comm _ b]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (slot_degree_mul_le_next b))
      (le_trans (by omega) (Nat.le_self_pow hBPos.ne' _)))
  exact_mod_cast Nat.pow_le_pow_left this kappa

end PureShimuraBounds2.FinitenessProof.ProjectiveImageBounds
