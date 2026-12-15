/- Reading edition
Combines field extension estimates, polynomial pullbacks, and coordinate dependence
transfer to obtain uniform bounds for optimal subvarieties in a new theta model.
-/

import P.SpecialPoints.T.ThetaCoordinateTransferCriteria
import P.SpecialPoints.C.CoordinateBoundsFromProjectiveRelations
import P.SpecialPoints.A.AlgebraicPolynomialEquationDescent

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Closure3.CoordinateBoundTransfer
open PureShimura2 PureShimura2.Datum2 MvPolynomial PureShimuraBounds2.termModel
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)

open IntermediateField in
theorem exists_bounded_extension_containing {d b : ℕ} {K : IntermediateField ℚ ℂ} (h : FinitelyGeneratedOfDegree2 d K) {ζ : ℂ} (a : flagWeightsSatisfy b ζ) :
    0 < d ∧ ∃ K', FinitelyGeneratedOfDegree2 (d * b) K' ∧ ζ ∈ K' ∧ K ≤ K' ∧ K.relrank K' ≤ b := by
  obtain ⟨m, t, L, a1, a2, a3, rfl⟩ := h
  obtain ⟨P, p0, p1, -, p2⟩ := a
  have q0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ L).injective_int).2 p0
  have hEvalMapEq := (Polynomial.aeval_map_algebraMap L ζ P).trans p2
  have i : IsIntegral L ζ := IsAlgebraic.isIntegral ⟨_, q0, hEvalMapEq⟩
  have := adjoin.finiteDimensional i
  have := Module.Free.of_divisionRing L L⟮ζ⟯
  have := Module.Free.of_divisionRing (adjoin ℚ (Set.range t)) L
  have f : Module.finrank L L⟮ζ⟯ ≤ b := (adjoin.finrank i).trans_le
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ ζ hEvalMapEq) q0).trans (Polynomial.natDegree_map_le.trans p1))
  have le : L.restrictScalars ℚ ≤ (L⟮ζ⟯.restrictScalars (adjoin ℚ (Set.range t))).restrictScalars ℚ :=
    fun z m => L⟮ζ⟯.algebraMap_mem ⟨z, m⟩
  have fd : FiniteDimensional (adjoin ℚ (Set.range t)) L⟮ζ⟯ := Module.Finite.trans L L⟮ζ⟯
  refine ⟨Module.finrank_pos.trans_le a3, _, ⟨m, t, L⟮ζ⟯.restrictScalars _, a1, fd,
    (Module.finrank_mul_finrank (adjoin ℚ (Set.range t)) L L⟮ζ⟯).ge.trans (Nat.mul_le_mul a3 f), rfl⟩, mem_adjoin_simple_self L ζ, le, ?_⟩
  rw [relrank_eq_rank_of_le le]
  exact (Module.finrank_eq_rank L L⟮ζ⟯).ge.trans (Nat.cast_le.2 f)
theorem exists_field_containing_finset (s : Finset ℂ) : ∃ d K, FinitelyGeneratedOfDegree2 d K ∧ ∀ z ∈ s, z ∈ K := by
  obtain ⟨r, e, b, hb, H⟩ := GrowthBounds.nonzeroPointFinset.exists_transcendence_basis_bound s
  obtain ⟨a1, a2⟩ := H 1 ⊥ inferInstance IntermediateField.finrank_bot.le _ fun x hx =>
    IntermediateField.mem_bot.2 ⟨⟨x, Subfield.subset_closure hx⟩, rfl⟩
  exact ⟨_, _, ⟨r, b, _, hb, a1, a2, rfl⟩, fun z m => IntermediateField.subset_adjoin (IntermediateField.adjoin ℚ (Set.range b)) _ m⟩
theorem slot_degree_mul_le_next (b : ℕ) : slotDegree 2 b * b ≤ slotDegree 3 b := by
  have h := Nat.lt_two_pow_self (n := b)
  have := Nat.mul_le_pow (a := 2) (by decide) (2 ^ b)
  exact (Nat.mul_le_mul_left _ h.le).trans ((pow_add 2 (2 ^ b) b).ge.trans
    (Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ 2 ^ b by omega)))
theorem discriminant_estimates_le_bound {ω c c' d b e : ℕ} (d0 : 0 < d) (exists_injective_family_of_distinct_fibers : 0 < b) (e0 : 0 < e) (o : (ω : ℝ) ≤ c * ((d * b : ℕ) : ℝ) ^ (1 / ((b * e : ℕ) : ℝ)))
    (l : slotDegree 3 b * (c + 1) ^ b ≤ c') : ((slotDegree 2 b * (ω + 1) ^ b : ℕ) : ℝ) ≤ c' * (d : ℝ) ^ (1 / (e : ℝ)) := by
  have x1 : 1 ≤ ((d * b : ℕ) : ℝ) ^ (1 / ((b * e : ℕ) : ℝ)) := Real.one_le_rpow (Nat.one_le_cast.2 (Nat.mul_pos d0 exists_injective_family_of_distinct_fibers)) (by positivity)
  have hPowMulLe := pow_le_pow_left₀ (by positivity) ((add_le_add o x1).trans_eq (add_one_mul _ _).symm) (b * e)
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (Nat.mul_pos exists_injective_family_of_distinct_fibers e0).ne'] at hPowMulLe
  have hOmegaPowLe : (ω + 1) ^ (b * e) ≤ (c + 1) ^ (b * e) * (d * b) := by exact_mod_cast hPowMulLe
  refine GrowthBounds.HeightBounds13.real_le_of_pow_le e0 (le_trans ?_ (Nat.mul_le_mul_right d (Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ (slot_degree_mul_le_next b)).trans l) e)))
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  refine (Nat.mul_le_mul_left _ (hOmegaPowLe.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d (Nat.le_self_pow e0.ne' b))))).trans_eq ?_
  ring

section
variable {D : Datum2} {κ : Type} {r k l n δ : ℕ} {θ : Vec2 D.n ℝ → κ → ℂ} {θ' : Fin r → Frame2 D.L D.y₀ → ℂ} {Θ : Vec2 D.n ℝ → Fin r → ℂ}
  {a : Fin r × Fin r → MvPolynomial κ ℂ} (h : ThetaCoordinateChange D θ θ' Θ k l a) {y : Vec2 D.n ℝ} {V : Set (Vec2 D.n ℝ)} {K K' : IntermediateField ℚ ℂ}
include h
theorem coeff_succ_two_mul_X_mul_derivative (u : y ∈ D.X) (P : MvPolynomial (Fin r) ℂ) :
    (∀ x ∈ cone2 D.L D.y₀ θ' {y}, eval x P = 0) ↔ ∀ s : ℂ, s ≠ 0 → eval (s • Θ y) P = 0 := by
  rw [h.cone y u]
  refine ⟨fun w s z => w _ ⟨y, rfl, s, z, rfl⟩, ?_⟩
  rintro w _ ⟨_, rfl, s, z, rfl⟩
  exact w s z
theorem finiteness_branch_of_auxiliary_results (u : y ∈ D.X) {ι : Type} (c : ι → Fin r) {P : MvPolynomial ι ℂ} (v : P.IsHomogeneous n) :
    (∀ j, eval (evalFamily4 (fun i => a (c i, j)) (θ y)) P = 0) ↔ eval (Θ y ∘ c) P = 0 := by
  obtain ⟨s, s0, e⟩ := h.par y u
  have t : ∀ j, evalFamily4 (fun i => a (c i, j)) (θ y) = (s * Θ y j ^ l) • (Θ y ∘ c) := fun j => funext fun i =>
    (congrFun e (c i, j)).trans (by simp only [Pi.smul_apply, smul_eq_mul, Function.comp]; ring)
  obtain ⟨j, z⟩ := Function.ne_iff.1 (h.inv y u).1
  simp only [t, MixedShimura2.toFiltration_smul2 v]
  exact ⟨fun w => (mul_eq_zero.1 (w j)).resolve_left (pow_ne_zero _ (mul_ne_zero s0 (pow_ne_zero _ z))),
    fun w j => mul_eq_zero_of_right _ w⟩
theorem cut_out_over_field_of_theta_equations {ω : ℝ} (c : IsCutOutByHomogeneousEquations D.X Θ K δ V) (o : δ ≤ ω) : CutOutOverField2 D.L D.y₀ θ' K ω V := by
  obtain ⟨𝒢, g, rfl⟩ := c
  refine ⟨𝒢, fun P m => ⟨(g P m).1.elim fun n v => (Nat.cast_le.2 (v.2.totalDegree_le.trans v.1)).trans o, (g P m).2⟩,
    Set.ext fun y => and_congr_right fun u => forall₂_congr fun P m => (g P m).1.elim fun n v => .trans ?_ (coeff_succ_two_mul_X_mul_derivative h u P).symm⟩
  exact ⟨fun w s _ => (MixedShimura2.toFiltration_smul2 v.2 s _).trans (mul_eq_zero_of_right _ w), fun w => one_smul ℂ (Θ y) ▸ w 1 one_ne_zero⟩
theorem theta_equations_of_cut_out_over_field (le : K ≤ K') (valuation_condition_algebraic_iff : ∀ m, a m ∈ Corresponds κ K') (c : CutOutOverField2 D.L D.y₀ θ' K δ V) : IsCutOutByHomogeneousEquations D.X θ K' (k * δ) V := by
  obtain ⟨𝒮, g, rfl⟩ := c
  refine ⟨{Q | ∃ P ∈ 𝒮, ∃ n ≤ P.totalDegree, ∃ j, Q = bind₁ (fun i => a (i, j)) (homogeneousComponent n P)}, ?_,
    Set.ext fun y => and_congr_right fun u => ⟨fun w => ?_, fun w P m => (coeff_succ_two_mul_X_mul_derivative h u P).2 ((joinedRays P _).2 fun n o =>
      (finiteness_branch_of_auxiliary_results h u id (homogeneousComponent_isHomogeneous n P)).1 fun j => (MixedShimura2.eval_bind _ _ _).symm.trans (w _ ⟨P, m, n, o, j, rfl⟩))⟩⟩ <;>
    rintro _ ⟨P, m, n, o, j, rfl⟩
  · exact ⟨⟨_, Nat.mul_le_mul_left _ (o.trans (Nat.cast_le.1 (g P m).1)), (homogeneousComponent_isHomogeneous n P).aeval _
      fun i => h.hom.2 _⟩, mem_coeff_subring_iff.1 (bind_mem_coeff_subring (homogeneous_component_mem_subring n (mem_coeff_subring_iff.2 fun i => le ((g P m).2 i))) fun i => valuation_condition_algebraic_iff _)⟩
  · exact (MixedShimura2.eval_bind _ _ _).trans ((finiteness_branch_of_auxiliary_results h u id (homogeneousComponent_isHomogeneous n P)).2 ((joinedRays P _).1 ((coeff_succ_two_mul_X_mul_derivative h u P).1 (w P m)) n o) j)
theorem homogeneous_vanishes_at_point (c : IsCutOutByHomogeneousEquations D.X θ Set.univ δ V) : ∃ δ' d K, FinitelyGeneratedOfDegree2 d K ∧ IsCutOutByHomogeneousEquations D.X Θ K δ' V := by
  classical
  obtain ⟨𝒢, g1, g2⟩ := exists_finite_homogeneous_generators (θ := Θ) (Y := V) (L := Set.univ) fun _ _ v w => Submodule.subset_span ⟨v, fun _ => trivial, w⟩
  obtain ⟨𝒮, g, rfl⟩ := c
  choose! j hFirstCond using fun G m => (g1 G m).1
  obtain ⟨d, K, hDCondition, hKSpec⟩ := exists_field_containing_finset (𝒢.biUnion coeffs)
  refine ⟨𝒢.sup j, d, K, hDCondition, 𝒢, fun G m => ⟨⟨j G, Finset.le_sup (f := j) m, hFirstCond G m⟩, fun ν => ?_⟩, Set.ext fun y =>
    ⟨fun w => ⟨w.1, fun G m => (g1 G m).2.2 y w⟩, fun w => ⟨w.1, fun G m => ?_⟩⟩⟩
  · by_cases z : G.coeff ν = 0
    · exact z ▸ K.zero_mem
    · exact hKSpec _ (Finset.mem_biUnion.2 ⟨G, m, coeff_mem_coeffs ν z⟩)
  obtain ⟨-, t, e, P, p1, p2, hInversePolySpec⟩ := h.inv y w.1
  obtain ⟨⟨n, -, v⟩, -⟩ := g G m
  have key : ∀ x ∈ D.X, eval (Θ x) (P t) ≠ 0 → (eval (Θ x) (bind₁ P G) = 0 ↔ eval (θ x) G = 0) := fun x u z => by
    have z' := (hInversePolySpec x u).2 z
    rw [MixedShimura2.eval_bind, show (fun i => eval (Θ x) (P i)) = (eval (Θ x) (P t) / θ x t) • θ x from funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff z', mul_comm, ← (hInversePolySpec x u).1 i, mul_comm], MixedShimura2.toFiltration_smul2 v]
    exact mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero z z'))
  have := g2 _ w.2 _ _ ((v.aeval P p1).mul (p1 t)) fun x u => (map_mul _ _ _).trans
    (mul_eq_zero.2 (or_iff_not_imp_right.2 fun z => (key x u.1 z).2 (u.2 G m)))
  exact (key y w.1 p2).1 ((mul_eq_zero.1 ((map_mul _ _ _).symm.trans this)).resolve_right p2)
end

theorem component_bounds_assembly (hIL : UniformHomogeneousDependence) (dim : coordinateDependenceTransfer) : UniformBoundsOfThetaCoordinateChange := fun D M κ _ r θ θ' Θ k l a ζ ζ' b C C' kappaAux ch hScaleBound hCapacityBound hIndexCardBound hCostBound al hEvalEq co h le Γ u g V hV => by
  obtain ⟨⟨δ, c⟩, h⟩ := h Γ u g V hV
  refine ⟨?_, fun δ d e K e0 f z c => ?_⟩
  · obtain ⟨δ', d, K, f, 𝒢, g1, g2⟩ := homogeneous_vanishes_at_point ch c
    obtain ⟨d', K', f', z, o⟩ := F.extend_field_by_algebraic_element f hEvalEq
    exact ⟨δ', d', K', f', z, cut_out_over_field_of_theta_equations ch ⟨𝒢, fun P m => ⟨(g1 P m).1, fun ν => o ((g1 P m).2 ν)⟩, g2⟩ le_rfl⟩
  obtain ⟨d0, K', f', z', hFieldSpec, rk⟩ := exists_bounded_extension_containing f al
  have valuation_condition_algebraic_iff : ∀ m, a m ∈ Corresponds κ K' := fun m => mem_coeff_subring_iff.2 fun i => IntermediateField.adjoin_simple_le_iff.2 z' (co m i)
  have exists_injective_family_of_distinct_fibers : 0 < b := by omega
  obtain ⟨degreeBound, ω, o, n, h⟩ := h _ _ (b * e) K' (Nat.mul_pos exists_injective_family_of_distinct_fibers e0) f' z' (theta_equations_of_cut_out_over_field ch hFieldSpec valuation_condition_algebraic_iff c)
  have o' := discriminant_estimates_le_bound d0 exists_injective_family_of_distinct_fibers e0 o ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b)).trans (le δ e))
  refine ⟨degreeBound, (Nat.cast_le.2 (n.trans ((ω.le_succ.trans (Nat.le_self_pow exists_injective_family_of_distinct_fibers.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))).trans o', fun W m => ?_⟩
  obtain ⟨⟨w, hWidthBound, hWeightSpec, weights, hScaleLe⟩, S, s, A, s1, s2⟩ := h W m
  choose P p0 p1 p2 using fun c : Fin (w + 2) → Fin r => hIL _ κ (Fin r) θ K K' w ω k b W (fun j i => a (c i, j)) hFieldSpec rk hCapacityBound
    ((Fintype.card_fin r).trans_le hIndexCardBound) (hWidthBound.trans hCapacityBound) hCostBound hScaleBound weights fun j i => ⟨ch.hom.2 _, mem_coeff_subring_iff.1 (valuation_condition_algebraic_iff _)⟩
  refine ⟨⟨_, cut_out_over_field_of_theta_equations ch ⟨Set.range fun c => rename c (P c), Set.forall_mem_range.2 fun c => F.polynomial_bound_rename2 (K := K.toSubfield) (p1 c) c, rfl⟩ o',
    hScaleLe _ (fun y m => ⟨hWeightSpec m, Set.forall_mem_range.2 fun c => (eval_rename _ _ _).trans
      ((p1 c).1.elim fun n v => (finiteness_branch_of_auxiliary_results ch (hWeightSpec m) c v.2).1 (p2 c y m))⟩) fun Y hY y2 => dim D κ r θ θ' Θ k l a ch Y w _ y2 fun c =>
        ⟨P c, p0 c, ⟨(p1 c).1, fun _ => trivial⟩, fun y m => (eval_rename _ _ _).symm.trans ((hY m).2 _ ⟨c, rfl⟩)⟩⟩,
    S, s, A, fun x m i => (s1 x m i).trans ?_, s2⟩
  have : C (k * δ) 1 * (d * b) ≤ C' δ 1 * d := by
    rw [mul_comm d, ← mul_assoc, mul_comm _ b]
    exact Nat.mul_le_mul_right d ((Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (slot_degree_mul_le_next b))
      (le_trans (by omega) (Nat.le_self_pow exists_injective_family_of_distinct_fibers.ne' _))).trans (le δ 1))
  exact_mod_cast Nat.pow_le_pow_left this kappaAux
end PureShimuraBounds2.Closure3.CoordinateBoundTransfer
