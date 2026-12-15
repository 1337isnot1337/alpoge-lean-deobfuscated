/- Reading edition
Uses growth estimates and homogeneous rational representations to construct a linear
coordinate comparison between a basis of forms and a projective theta model.
-/

import P.SpecialPoints.P.ProjectiveModelReductionCriteria
import P.SpecialPoints.I.ImportedThetaModelComparison

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ProjectiveModelReduction.LinearThetaComparison
open PureShimura2 MvPolynomial ThetaEval Closure3.Coordinates3
open Closure3 (natSmulCancels evalFamily4 IsAdmissible14)
open HasLocalProductExpansion (AutomorphyHypothesis)
variable {D : Datum2} {M k r : ℕ} {θ : Vec2 D.n ℝ → Fin r → ℂ} {𝒯 : Finset (Finset (Fin r))}
theorem theta_coordinate_transformation (wt : HasLocalProductExpansion.LaurentPoly D M θ k) (i) : AutomorphyHypothesis D (D.level2 M) k (θ · i) := fun γ g y v => by
  have := ((wt.2 1 (θ · i)).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => by simp⟩).2 γ g y v
  rw [Nat.mul_one] at this
  exact this
theorem rowSchedule (lv : PureShimura2.F.CanonicalHeights2) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (nu : HasLocalProductExpansion.NumericalBounds) (M0 : 0 < M) (bs : D.Base M θ 𝒯) (wt : HasLocalProductExpansion.LaurentPoly D M θ k) {p} (v : {p} ∈ 𝒯) {n : ℕ}
    {f : _ → ℂ} {E : ℝ} (h : ∀ y ∈ D.X, ‖f y‖ ≤ ‖θ y p‖ * (E * ‖θ y‖ ^ n)) : EntrywiseAnalyticAt.Control D (k * (n + 1)) f := by
  have : ∀ i, EntrywiseAnalyticAt.Control D (k * (n + 1)) fun y => θ y p * θ y i ^ n := fun i => HasLocalProductExpansion.termModel.cusp_of_orders_11223 lv ch nu M0 bs v (HasLocalProductExpansion.eval_poly_mem_holomorphic_growth bs.holomorphic (X i ^ n)).2
    (fun γ g y v => by have := fun i => theta_coordinate_transformation wt i γ g y v; simp only [this]; ring) fun y => by simp
  choose c hc using fun i => HasLocalProductExpansion.isLinearApproach_iff_bounded.1 (this i)
  refine HasLocalProductExpansion.isLinearApproach_iff_bounded.2 ⟨|E| * ∑ i, |c i|, fun y v => ?_⟩
  have : Nonempty (Fin r) := ⟨p⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖θ y i‖
  refine (mul_le_mul_of_nonneg_right ((h y v).trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self E) (pow_le_pow_left₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) _) (by positivity) (abs_nonneg E)) (norm_nonneg _))) (by positivity)).trans
    (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left ((hc i y v).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))) (abs_nonneg E)))
  rw [norm_mul, norm_pow]
  ring
theorem one2 {B ι μ : Type} [Finite ι] {Y : Set B} {ξ : B → ι → ℂ} {Θ : B → μ → ℂ} {N : ℕ} (h : ∀ x ∈ Y, Θ x ≠ 0 ∧ ξ x ≠ 0 ∧ ∃ χ : B → ℂ, χ x ≠ 0 ∧
    ∀ i, ∃ (e : ℕ) (P Q : MvPolynomial μ ℂ), P.IsHomogeneous (e + N) ∧ Q.IsHomogeneous e ∧ eval (Θ x) Q ≠ 0 ∧
      ∀ y ∈ Y, χ y * ξ y i * eval (Θ y) Q = eval (Θ y) P) : IsAdmissible14 Y ξ Θ := fun x u => by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a, b, χ, o, h⟩ := h x u
  obtain ⟨t, b⟩ := Function.ne_iff.1 b
  choose e P Q s1 s2 mulVec_eq_zero_of_det_ne_zero hEvalProd3 using h
  have q : ∀ y ∈ Y, ∀ i, eval (Θ y) (P i * ∏ j ∈ Finset.univ.erase i, Q j) = χ y * ξ y i * ∏ j, eval (Θ y) (Q j) := fun y w i => by
    rw [map_mul, map_prod, ← hEvalProd3 i y w, mul_assoc, Finset.mul_prod_erase _ (fun j => eval (Θ y) (Q j)) (Finset.mem_univ i)]
  refine ⟨a, t, ∑ j, e j + N, fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j, fun i => ?_,
    (q x u t).trans_ne (mul_ne_zero (mul_ne_zero o b) (Finset.prod_ne_zero_iff.2 fun j _ => mulVec_eq_zero_of_det_ne_zero j)),
    fun y w => ⟨fun i => ?_, fun z => right_ne_zero_of_mul (left_ne_zero_of_mul ((q y w t).symm.trans_ne z))⟩⟩
  · rw [← Finset.add_sum_erase _ e (Finset.mem_univ i), add_right_comm]
    exact (s1 i).mul (IsHomogeneous.prod _ _ _ fun j _ => s2 j)
  · rw [q y w, q y w]; ring
theorem linear_theta_coordinate_comparison (lv : PureShimura2.F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (nu : HasLocalProductExpansion.NumericalBounds) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion) : linearThetaCoordinateComparison := by
  rintro D M k n θ 𝒯 M0 - b wt on Γ lm j m η r θ' s R ζ hZetaCondition hFactorialDvd B hSizeCondition ⟨-, hEtaProperties, full⟩ ⟨E, hE⟩ hFinMod
  have le : Γ ≤ D.level2 1 := fun _ u => HasLocalProductExpansion.mem_level_one_of_isAut lv (HasLocalProductExpansion.isAut_unipotent_real lv (lm u))
  obtain ⟨d, d0, hFrameRelation, up, hDescent⟩ := HasLocalProductExpansion.termModel.hAuxHeight lv fr ho le
  obtain ⟨k', hKPrimePos, hKPrimeLe, f1, f2⟩ := hFinMod.form
  obtain ⟨c, hj⟩ := (Nat.dvd_factorial hKPrimePos hKPrimeLe).trans hFactorialDvd
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos wt.1 (Nat.pos_of_mul_pos_left (hj ▸ hZetaCondition : 0 < k' * c)))
  have e1 : k * j = k' * (l + 1) := by rw [hj, ← hl]; ring
  have lR : l ≤ R := by have := Nat.le_mul_of_pos_left (l + 1) hKPrimePos; omega
  choose φ p1 p2 using fun i => up _ _ (f1 i)
  obtain ⟨Θ, rfl⟩ : ∃ Θ : Vec2 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have hThetaCoordMem : ∀ i, (Θ · i) ∈ HasLocalProductExpansion.hFinMod D := fun i => (hOrderAux D _ le).1 ⟨_, p1 i⟩
  have hThetaFrameEq : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → Θ y = d F ^ k' • (θ' · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have hDPowNeZero := fun y F h => pow_ne_zero k' (d0 y F h)
  have cn : ∀ W ⊆ D.X, cone2 D.L D.y₀ θ' W = natSmulCancels W Θ := fun W hW => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (hDPowNeZero y F h), by rw [hThetaFrameEq y F h, smul_smul, div_mul_cancel₀ _ (hDPowNeZero y F h)]; exact e⟩,
      fun ⟨y, a, t, t0, e⟩ => (hFrameRelation y (hW a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (hDPowNeZero y F h), by rw [e, hThetaFrameEq y F h, smul_smul]; rfl⟩⟩
  have mem : ∀ y ∈ D.X, Θ y ∈ cone2 D.L D.y₀ θ' D.X := fun y u => cn _ le_rfl ▸ ⟨y, u, 1, one_ne_zero, (one_smul _ _).symm⟩
  choose α a2 using fun m : Fin r × Fin r => full (fun y => Θ y m.1 * Θ y m.2 ^ l) (mul_mem (hThetaCoordMem m.1) (pow_mem (hThetaCoordMem m.2) l) :) fun γ g y v => by
    have := fun i => (p1 i).2.1 γ g y v
    simp only [this, e1]; ring
  obtain ⟨a, a1, a3⟩ : ∃ a : Fin r × Fin r → MvPolynomial (Fin m) ℂ, (∀ m, (a m).IsHomogeneous 1) ∧
      ∀ y ∈ D.X, ∀ m, evalFamily4 a (η y) m = Θ y m.1 * Θ y m.2 ^ l := ⟨fun m => ∑ i, C (α m i) * X i,
    fun m => IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _, fun y u m => Eq.trans (by simp [evalFamily4, dotProduct]) (a2 m y u).symm⟩
  have hThetaHolomorphic : ∀ i, (θ · i) ∈ HasLocalProductExpansion.hFinMod D := b.holomorphic
  have hWeightedFamilyEstimate : ∀ (ι : Type) [Finite ι] (ξ : Vec2 D.n ℝ → ι → ℂ) (w : ℕ) (E : ℝ), w < 3 * j → (∀ i, (ξ · i) ∈ HasLocalProductExpansion.holomorphic D ∧ AutomorphyHypothesis D Γ (k * w) (ξ · i)) →
      (∀ y ∈ D.X, (∀ i, ‖ξ y i‖ ≤ E * ‖θ y‖ ^ w) ∧ ∀ p, {p} ∈ 𝒯 → ξ y = 0 → θ y p = 0) → IsAdmissible14 D.X ξ Θ := fun ι _ ξ w E lt h h' =>
    one2 (N := 3 * (l + 1)) fun x u => by
      obtain ⟨T, v, o⟩ := b.model.ratIndicator x u
      obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (on T v)
      rw [Finset.prod_singleton] at o
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_lt lt
      refine ⟨fun z => hFinMod.ne (z ▸ mem x u), mt ((h' x u).2 t v) o, fun y => θ y t ^ (z + 1), pow_ne_zero _ o, fun i => ?_⟩
      obtain ⟨f, hFCondition, hFRepresentation⟩ := hDescent (fun y => θ y t ^ (z + 1) * ξ y i) (k * (w + z + 1)) (mul_mem (pow_mem (hThetaHolomorphic t).1 _) (h i).1 : _ ∈ HasLocalProductExpansion.holomorphic D)
        (fun γ g y v => by have := theta_coordinate_transformation wt t γ (lm g) y v; have := (h i).2 γ g y v; simp only [*]; ring) (rowSchedule lv ch nu M0 b wt v (E := E) fun y v => by
          rw [norm_mul, norm_pow, pow_succ', mul_assoc, pow_add, ← mul_assoc E, mul_comm (E * _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ t) _) ((h' y v).1 i) (norm_nonneg _)
            (by positivity)) (norm_nonneg _))
      rw [show k * (w + z + 1) = k' * (3 * (l + 1)) by rw [← hz, mul_left_comm, e1, mul_left_comm]] at hFCondition hFRepresentation
      obtain ⟨e, P, Q, s1, s2, mulVec_eq_zero_of_det_ne_zero, hEvalProd3⟩ := f2 _ f hFCondition _ (mem x u)
      refine ⟨e, P, Q, s1, s2, mulVec_eq_zero_of_det_ne_zero, fun y w => (hFrameRelation y w).elim fun F h => ?_⟩
      have := d0 y F h
      rw [hThetaFrameEq y F h, MixedShimura2.toFiltration_smul2 s1, MixedShimura2.toFiltration_smul2 s2, ← hEvalProd3 y F h, hFRepresentation y F h, pow_add _ e, pow_mul _ k']
      field_simp
  have hEtaEstimate := hWeightedFamilyEstimate _ η j E (by omega) (fun i => ⟨(hEtaProperties i).1.1, (hEtaProperties i).2⟩) fun y u => ⟨fun i => (norm_le_pi_norm _ i).trans (hE y u), fun p _ z => by
    obtain ⟨c, h⟩ := full (fun y => θ y p ^ j) (pow_mem (hThetaHolomorphic p) j :) fun γ g y v => by
      have := theta_coordinate_transformation wt p γ (lm g) y v
      simp only [this]; ring
    exact pow_eq_zero_iff hZetaCondition.ne' |>.1 ((h y u).trans (z ▸ dotProduct_zero c))⟩
  refine ⟨Θ, l, a, lR, ⟨fun y u => cn _ (Set.singleton_subset_iff.2 u), ⟨one_pos, a1⟩,
    fun y u => ⟨1, one_ne_zero, (funext (a3 y u)).trans (one_smul _ _).symm⟩, hEtaEstimate⟩, projective_inverse_mul_pow hEtaEstimate a3, ?_, hWeightedFamilyEstimate _ _ 2 1 (by omega) ?_ fun y u => ⟨?_, fun p v z =>
      mul_self_eq_zero.1 ((congrArg (· * θ y p) (pow_one _).symm).trans (congrFun z (⟨p, v⟩, .inl p)))⟩⟩
  rotate_left
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    refine ⟨(mul_mem (pow_mem (hThetaHolomorphic p).1 1) (hThetaHolomorphic i).1 : _ ∈ HasLocalProductExpansion.holomorphic D), fun γ g y v => ?_⟩
    have := fun i => theta_coordinate_transformation wt i γ (lm g) y v
    simp only [augmentedCoords, Sum.elim_inl, this]; ring
  · rintro ⟨p, i | ⟨_, ⟨⟩⟩⟩
    show ‖θ y p ^ 1 * θ y i‖ ≤ _
    rw [norm_mul, pow_one, one_mul, sq]
    gcongr <;> exact norm_le_pi_norm _ _
  obtain ⟨P₀, z0, hPolynomialBound, hPolynomialRelation⟩ := hFinMod.alg
  obtain ⟨𝓔, 𝓧, hEquationBounds, hEquationDescription⟩ := hFinMod.eqn
  replace hSizeCondition : s ≤ R := by omega
  have ev : ∀ (v : Option (Fin r) → ℂ) P, eval v (map (algebraMap ℤ ℂ) P) = aeval v P := fun _ _ => eval_map _ _ _
  have := K.P.predicate_bound_mono (complex_invariant_of_bounded_image (l := l) (Setup6.hundred_le_lam (j := 2) B) (Setup6.standardProductBasis (hFinMod.card.trans hSizeCondition)) (Setup6.standardProductBasis lR)
    (bounded_root_of_integer_equation B z0 ⟨hPolynomialBound.1.trans hSizeCondition, fun m => (hPolynomialBound.2 m).trans (Nat.cast_le.2 hSizeCondition)⟩ hPolynomialRelation) fun P h =>
    ⟨Setup6.standardProductBasis ((hEquationBounds P h).1.trans hSizeCondition), fun m => ((hEquationBounds P h).2 m).trans (Nat.cast_le.2 (Setup6.standardProductBasis hSizeCondition))⟩) (Setup6.A_comp_eq_add.trans_le (Setup6.ack_iterate_mono_index (k := 9) (by omega)))
  simp only [ev, Subtype.forall, Subtype.exists, exists_prop] at this
  convert this using 2 with u
  constructor
  · rintro ⟨y, w, s, s0, rfl⟩
    exact ⟨fun o => o.elim ζ (Θ y), s, rfl, hEquationDescription.le (mem y w), s0, fun m => congrArg (s * ·) (a3 y w m)⟩
  · rintro ⟨v, s, rfl, h, s0, e⟩
    rw [show v = fun o => o.elim (v none) fun i => v (some i) from funext fun o => by cases o <;> rfl] at h
    obtain ⟨y, w, t, t0, q⟩ := (cn _ le_rfl).le (hEquationDescription.ge h)
    refine ⟨y, w, s * t ^ (l + 1), mul_ne_zero s0 (pow_ne_zero _ t0), funext fun m => ?_⟩
    rw [e, congrFun q m.1, congrFun q m.2, Pi.smul_apply _ (evalFamily4 a _), a3 y w]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
end PureShimuraBounds2.ProjectiveModelReduction.LinearThetaComparison
