/- Reading edition
Proves that closedness of point sets in projective coordinates is preserved by tensoring
with nonvanishing factors, by homogeneous polynomial substitutions and by passing between
theta coordinates of products.
-/

import P.Shimura.P.ProportionalThetaProducts

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.T
open MvPolynomial PureShimura2 PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace
open Finsupp (mapDomain)
open Siegel2 (CoordinateFamily NonzeroScalarProportional)
open Siegel2.F (Closed2 coordForm)
open MixedShimura2.C (normExponent eval_monomial_eq_mul)
variable {A κ κ' ι : Type} {X W : Set A} {φ : A → κ → ℂ} {φ' : A → κ' → ℂ} {ψ : A → ι → ℂ}

theorem lift (c : Closed2 X (coordForm φ) W) (h : ∀ p ∈ X, ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial κ' ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) : Closed2 X (coordForm φ') W := closed_iff2.2 ⟨(closed_iff2.1 c).1, fun p a b => by
  obtain ⟨n, P, hP, z, z0⟩ := (closed_iff2.1 c).2 p a b
  obtain ⟨m, μ, m0, k⟩ := h p a
  choose Q hQ hQEq8 using k
  have e : ∀ q ∈ X, eval (φ' q) (bind₁ Q P) = μ q ^ n * eval (φ q) P := fun q u => by
    rw [MixedShimura2.eval_bind, ← TranscendenceData.toFiltration_smul2 hP]
    exact congrArg (eval · P) (funext fun i => hQEq8 i q u)
  exact ⟨_, bind₁ Q P, hP.aeval _ hQ, fun q w => by rw [e q ((closed_iff2.1 c).1 w), z q w, mul_zero],
    (e p a).trans_ne (mul_ne_zero (pow_ne_zero _ m0) z0)⟩⟩
theorem closed_of_homogeneous_change_left (c : Closed2 X (coordForm fun p => htPos2 (φ p) (ψ p)) W) (h : ∀ p ∈ X, φ' p ≠ 0 ∧ ψ p ≠ 0 ∧ ∃ (m : ℕ) (μ : A → ℂ), μ p ≠ 0 ∧
    ∀ i, ∃ Q : MvPolynomial κ' ℂ, Q.IsHomogeneous m ∧ ∀ q ∈ X, eval (φ' q) Q = μ q * φ q i) :
    Closed2 X (coordForm fun p => htPos2 (φ' p) (ψ p)) W := lift c fun p a => by
  obtain ⟨u, v, m, μ, m0, k⟩ := h p a
  obtain ⟨i, u⟩ := Function.ne_iff.1 u
  obtain ⟨j, v⟩ := Function.ne_iff.1 v
  refine ⟨m + 1, fun q => ψ q j ^ m * φ' q i ^ 1 * μ q, mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)) m0, fun t => ?_⟩
  obtain ⟨Q, hQ, hQEq8⟩ := k t.1
  obtain ⟨G, hG, e⟩ := exists_homogeneous_product_eval_sum {()} (fun _ => Q) (fun _ => MvPolynomial.X t.2) (fun _ _ => ⟨hQ, isHomogeneous_X _ _⟩) i j
  exact ⟨G, hG, fun q w => by rw [e, Finset.sum_singleton, hQEq8 q w, eval_X, htPos2]; ring⟩
theorem closed_tensor_of_ne_zero (c : Closed2 X (coordForm φ) W) (h : ∀ p ∈ X, ψ p ≠ 0) : Closed2 X (coordForm fun p => htPos2 (φ p) (ψ p)) W := lift c fun p a =>
  let ⟨j, v⟩ := Function.ne_iff.1 (h p a)
  ⟨1, fun q => ψ q j, v, fun i => ⟨MvPolynomial.X (i, j), isHomogeneous_X _ _, fun _ _ => (eval_X _).trans (mul_comm _ _)⟩⟩
theorem closed_of_const_left_factor {v : κ → ℂ} (c : Closed2 X (coordForm fun p => htPos2 v (ψ p)) W) : Closed2 X (coordForm ψ) W := lift c fun _ _ =>
  ⟨1, 1, one_ne_zero, fun i => ⟨C (v i.1) * MvPolynomial.X i.2, isHomogeneous_C_mul_X _ _, fun _ _ => by simp⟩⟩
theorem weightLevelSet {v : κ → ℂ} (v0 : v ≠ 0) (h : ∀ p ∈ X, φ p ≠ 0) : Closed2 X (coordForm φ) {p ∈ X | NonzeroScalarProportional v (φ p)} :=
  closed_iff2.2 ⟨fun _ h => h.1, fun p a b => by_contra fun c => by
    obtain ⟨i, u⟩ := Function.ne_iff.1 v0
    have e : φ p = (φ p i / v i) • v := _root_.funext fun j => by_contra fun n => c ⟨1, C (v i) * MvPolynomial.X j - C (v j) * MvPolynomial.X i,
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _), fun q ⟨_, s, _, w⟩ => by
        simp only [w, map_sub, map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul]; ring, fun z => n (by
        simp only [map_sub, map_mul, eval_C, eval_X] at z
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff u]
        linear_combination z)⟩
    exact b ⟨a, _, fun z => h p a (by rw [e, z, zero_smul]), e⟩⟩
theorem mem_of_proportional (c : Closed2 X (coordForm φ) W) {p q : A} (m : p ∈ W) (a : q ∈ X) (h : NonzeroScalarProportional (φ p) (φ q)) : q ∈ W := by
  obtain ⟨T, s, rfl⟩ := c
  exact ⟨a, fun f u => (MixedShimura2.eq_zero_iff_of_proportional (s u) h).2 (m.2 f u)⟩
theorem closed_coefficients_of_theta {g r M : ℕ} {𝔲 : MixedShimura2.Sub r} (D : MixedShimura2.AsympMonotone g r M 𝔲) (t : A → CoordinateFamily (g + r)) (h : ∀ p ∈ X, MixedShimura2.co M (t p) ≠ 0 ∧ ψ p ≠ 0)
    (c : Closed2 X (coordForm fun p => htPos2 (D.θ (t p)) (ψ p)) W) : Closed2 X (coordForm fun p => htPos2 (MixedShimura2.co M (t p)) (ψ p)) W :=
  let ⟨N, hN⟩ := MixedShimura2.C.exists_common_monomial_degree D
  closed_of_homogeneous_change_left c fun p a => ⟨(h p a).1, (h p a).2, N, 1, one_ne_zero, fun i =>
    ⟨monomial (D.α i) 1, isHomogeneous_monomial _ (hN i), fun _ _ => eval_monomial_eq_mul _ _ _⟩⟩
variable (x : LieAndAnalyticInputs) {D E : Datum2} {e : Fin D.n ⊕ Fin D.n ≃ Fin E.n} (h : IsProductDatum e) {M : ℕ} (base_ad_cube_mul_vec : 3 ∣ M)
include x h base_ad_cube_mul_vec
theorem homogeneous_coefficients_external_mul {w : ℕ} {f f' : Vec2 D.n ℝ → ℂ} (u : D.IsAutomorphicForm M w f) (u' : D.IsAutomorphicForm M w f') :
    E.IsAutomorphicForm M w fun z => f (fun i => z (e (.inl i))) * f' fun i => z (e (.inr i)) :=
  ⟨EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn ((EntrywiseAnalyticAt.P.relMatrix E).mul_mem (x := fun z => f fun i => z (e (.inl i))) (y := fun z => f' fun i => z (e (.inr i)))
    (growth_pullback_left h x.ch u.1) (growth_pullback_right h x.ch u'.1)) fun _ _ => rfl, fun γ g z b => by
    obtain ⟨α, a, β, a', rfl⟩ := (mem_congruence_product_iff h x.lv base_ad_cube_mul_vec γ).1 g
    obtain ⟨y, y', rfl⟩ := exists_concat_eq e z
    obtain ⟨c, c'⟩ := (concat_mem_domain_iff h y y').1 b
    dsimp only
    rw [action_pair_concat, concat_left_part, concat_right_part, concat_left_part, concat_right_part, pair_map_intCast, point_map_block_diag_concat h x.ch c c', u.2 α a y c, u'.2 β a' y' c']
    ring⟩
theorem closed_product_theta_of_pair [Fintype κ] [Fintype κ'] {θ : Vec2 D.n ℝ → κ → ℂ} {Θ : Vec2 E.n ℝ → κ' → ℂ} {𝒯 𝒮} (B : D.Base M θ 𝒯) (B₂ : E.Base M Θ 𝒮)
    (y y' : A → Vec2 D.n ℝ) (hy : ∀ p ∈ X, y p ∈ D.X ∧ y' p ∈ D.X ∧ ψ p ≠ 0)
    (c : Closed2 X (coordForm fun p => htPos2 (htPos2 (θ (y p)) (θ (y' p))) (ψ p)) W) : Closed2 X (coordForm fun p => htPos2 (Θ (hJT e (y p) (y' p))) (ψ p)) W := by
  obtain ⟨s, c⟩ := closed_iff2.1 c
  obtain ⟨k, -, hKFull⟩ := B.full
  obtain ⟨l, hLMem, hLFull⟩ := B₂.full
  have m := fun p a => (concat_mem_domain_iff h _ _).2 ⟨(hy p a).1, (hy p a).2.1⟩
  refine sub2 (fun p => htPos2 (θ (y p)) (θ (y' p))) s fun p a b => ?_
  obtain ⟨j, P, hP, z, z0⟩ := c p a b
  refine ⟨B₂.model.ne _ (m p a), (hy p a).2.2, (P ^ l).support, fun d => (P ^ l).coeff d, j * l, k * j, 1, one_ne_zero,
    fun d w => ⟨degree_eq_of_mem_support2 (hP.pow _) w, ?_⟩, fun q w => by rw [← eval_eq_sum_coeff_mul_monomial, map_pow, z q w, zero_pow hLMem.ne'],
    by rw [← eval_eq_sum_coeff_mul_monomial, map_pow]; exact pow_ne_zero _ z0⟩
  have f : ∀ π : κ × κ → κ, D.IsAutomorphicForm M (k * (j * l)) fun u => normExponent (θ u) (mapDomain π (mapDomain Prod.fst d)) := fun π => (hKFull _ _).2
    ⟨_, isHomogeneous_monomial 1 ((degree_map_domain _ _).trans ((degree_map_domain _ d).trans (degree_eq_of_mem_support2 (hP.pow _) w))), fun _ _ => by rw [eval_monomial_eq_mul, one_mul]⟩
  have f := homogeneous_coefficients_external_mul x h base_ad_cube_mul_vec (f Prod.fst) (f Prod.snd)
  rw [show k * (j * l) = l * (k * j) by ring] at f
  obtain ⟨Q, hQ, hQEq8⟩ := (hLFull _ _).1 f
  exact ⟨Q, hQ, fun q w => by rw [← hQEq8 _ (m q w), concat_left_part, concat_right_part, monomial_tensor, Pi.one_apply, one_mul]⟩
end MixedShimura3.T
