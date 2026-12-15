/- Reading edition
Proves algebraic identities for exterior and interior multiplication operators on a
spinor-like module, including anticommutation, induction over iterated exterior products,
determinant scaling and spanning, then derives the structure axioms from linear algebra
facts.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates
import P.Varieties.E.ExteriorProductDeterminantSmoothness

set_option autoImplicit false

noncomputable section

open Complex
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel
namespace Model3
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V)

theorem induction_on_wedge_span {P : V → Prop} (h0 : P G.pairing_gamma_eq_det_mul) (z : P 0) (ad : ∀ u v, P u → P v → P (u + v)) (hSmul18 : ∀ (c : ℂ) u, P u → P (c • u))
    (he : ∀ ξ u, P u → P (G.e ξ u)) (u : V) : P u :=
  (G.cyc ⟨⟨⟨{u | P u}, fun {a b} => ad a b⟩, z⟩, fun c {a} => hSmul18 c a⟩ h0 he).ge Submodule.mem_top

theorem gamma_wedge_intertwine (A : E n →L[ℝ] E n) (ξ : E n →L[ℝ] ℂ) (u : V) : G.Γ A (G.e ξ u) = G.e (ξ ∘L A) (G.Γ A u) :=
  DFunLike.congr_fun (G.conj4 A ξ) u

theorem hInjective4 (ξ : E n →L[ℝ] ℂ) (X : E n) (u : V) : G.i X (G.e ξ u) = ξ X • u - G.e ξ (G.i X u) :=
  eq_sub_of_add_eq' (DFunLike.congr_fun (G.anticomm_eq_smul_one ξ X) u)

theorem wedge_anticomm (ξ ζ : E n →L[ℝ] ℂ) (u : V) : G.e ξ (G.e ζ u) = -G.e ζ (G.e ξ u) :=
  eq_neg_of_add_eq_zero_left (DFunLike.congr_fun (G.wedge_anticomm ξ ζ) u)

theorem ext {S T : V →L[ℂ] V} (h0 : S G.pairing_gamma_eq_det_mul = T G.pairing_gamma_eq_det_mul) (he : ∀ ξ u, S u = T u → S (G.e ξ u) = T (G.e ξ u)) : S = T :=
  ContinuousLinearMap.ext (induction_on_wedge_span G (P := fun u => S u = T u) h0 ((map_zero S).trans (map_zero T).symm)
    (fun u v (a : S u = T u) (b : S v = T v) => show S (u + v) = T (u + v) by rw [map_add, map_add, a, b])
    (fun c u (a : S u = T u) => show S (c • u) = T (c • u) by rw [map_smul, map_smul, a]) he)

theorem gamma_mul_contraction_comm (A : E n →L[ℝ] E n) (X : E n) : G.Γ A * G.i (A X) = G.i X * G.Γ A := by
  refine ext G ?_ fun ξ u h => ?_
  · rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, G.fixVacuum, G.annihilateVacuum, G.annihilateVacuum, map_zero]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [hInjective4, map_sub, map_smul, gamma_wedge_intertwine, gamma_wedge_intertwine, hInjective4, h]
    rfl

def wedgeVector {m : ℕ} (ξ : Fin m → E n →L[ℝ] ℂ) : V := (List.ofFn fun j => G.e (ξ j)).prod G.pairing_gamma_eq_det_mul

theorem wedgeVector_zero (ξ : Fin 0 → E n →L[ℝ] ℂ) : wedgeVector G ξ = G.pairing_gamma_eq_det_mul := by
  rw [wedgeVector, List.ofFn_zero]
  rfl

theorem exterior_product_succ {m : ℕ} (ξ : Fin (m + 1) → E n →L[ℝ] ℂ) : wedgeVector G ξ = G.e (ξ 0) (wedgeVector G fun j => ξ j.succ) := by
  rw [wedgeVector, List.ofFn_succ]
  rfl

theorem gamma_wedgeVector (A : E n →L[ℝ] E n) (m : ℕ) : ∀ ξ : Fin m → E n →L[ℝ] ℂ, G.Γ A (wedgeVector G ξ) = wedgeVector G fun j => ξ j ∘L A := by
  induction m with
  | zero => exact fun ξ => by rw [wedgeVector_zero, wedgeVector_zero, G.fixVacuum]
  | succ m ih => exact fun ξ => by rw [exterior_product_succ, exterior_product_succ, gamma_wedge_intertwine, ih]

theorem wedgeVector_linear_comb_eq_det_smul {m : ℕ} (ξ ζ : Fin m → E n →L[ℝ] ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (h : ∀ j, ζ j = ∑ k, C j k • ξ k) :
    wedgeVector G ζ = C.det • wedgeVector G ξ := by
  rw [show ζ = _ from funext h]
  exact DFunLike.congr_fun (list_prod_linear_comb_eq_det_smul G.e.toLinearMap (fun x => (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1
    ((two_smul ℂ _).trans (G.wedge_anticomm x x))) ξ C) G.pairing_gamma_eq_det_mul

theorem mem_span_exterior_products (u : V) : u ∈ Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = wedgeVector G ξ} := by
  refine (G.cyc (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = wedgeVector G ξ})
    (Submodule.subset_span ⟨0, 0, (wedgeVector_zero G _).symm⟩) fun ζ v hMem => ?_).ge Submodule.mem_top
  have le : Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = wedgeVector G ξ} ≤
      (Submodule.span ℂ {v | ∃ (m : ℕ) (ξ : Fin m → E n →L[ℝ] ℂ), v = wedgeVector G ξ}).comap (G.e ζ).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨m, ξ, rfl⟩
      exact Submodule.subset_span ⟨m + 1, Fin.cons ζ ξ, (exterior_product_succ G (Fin.cons ζ ξ)).symm⟩)
  exact le hMem

theorem pairing_gamma_eq_det_mul (A : E n →L[ℝ] E n) (v : V) : G.q G.pairing_gamma_eq_det_mul (G.Γ A v) = (A.det : ℝ) * G.q G.pairing_gamma_eq_det_mul v := by
  obtain ⟨m, X, η, h1, h2, h3⟩ := exists_basis_dual_det_mul (E n)
  have num : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), ∑ k, G.e (η k) (G.i (X k) (wedgeVector G ξ)) = (r : ℂ) • wedgeVector G ξ := fun r => by
    induction r with
    | zero => exact fun ξ => by simp [wedgeVector_zero, G.annihilateVacuum]
    | succ r ih =>
      intro ξ
      have a : ∀ u, ∑ k, ξ 0 (X k) • G.e (η k) u = G.e (ξ 0) u := fun u => by
        conv_rhs => rw [h2 (ξ 0)]
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
      rw [exterior_product_succ]
      simp only [hInjective4, map_sub, map_smul, fun k => wedge_anticomm G (η k) (ξ 0), sub_neg_eq_add, Finset.sum_add_distrib]
      rw [a, ← map_sum, ih, map_smul, Nat.cast_succ, add_smul, one_smul, add_comm]
  have low : ∀ (r : ℕ) (ξ : Fin r → E n →L[ℝ] ℂ), r ≠ m → G.q G.pairing_gamma_eq_det_mul (wedgeVector G ξ) = 0 := fun r ξ ne => by
    have a := congrArg (G.q G.pairing_gamma_eq_det_mul) (num r ξ)
    have b : ∀ k u, G.q G.pairing_gamma_eq_det_mul (G.e (η k) (G.i (X k) u)) = G.q G.pairing_gamma_eq_det_mul u := fun k u => by
      have c := G.contraction_symm (X k) G.pairing_gamma_eq_det_mul (G.e (η k) u)
      rw [G.annihilateVacuum, map_zero, ContinuousLinearMap.zero_apply, hInjective4, h1, one_smul, map_sub] at c
      exact (sub_eq_zero.1 c.symm).symm
    simp only [map_sum, b, map_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at a
    exact (mul_eq_mul_right_iff.1 a).resolve_left fun e => ne (Nat.cast_injective e).symm
  refine LinearMap.eqOn_span (f := (G.q G.pairing_gamma_eq_det_mul).toLinearMap ∘ₗ (G.Γ A).toLinearMap)
    (g := ((A.det : ℝ) : ℂ) • (G.q G.pairing_gamma_eq_det_mul).toLinearMap) ?_ (mem_span_exterior_products G v)
  rintro _ ⟨r, ξ, rfl⟩
  change G.q G.pairing_gamma_eq_det_mul (G.Γ A (wedgeVector G ξ)) = (A.det : ℝ) * G.q G.pairing_gamma_eq_det_mul (wedgeVector G ξ)
  rw [gamma_wedgeVector]
  by_cases e : r = m
  · subst e
    rw [wedgeVector_linear_comb_eq_det_smul G η _ (Matrix.of fun j k => ξ j (A (X k))) fun j => h2 _, wedgeVector_linear_comb_eq_det_smul G η ξ (Matrix.of fun j k => ξ j (X k)) fun j => h2 _,
      h3, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  · rw [low r _ e, low r _ e, mul_zero]

theorem pair2 (A : E n →L[ℝ] E n) (u : V) : ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v := by
  refine induction_on_wedge_span G (P := fun u => ∀ v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) (fun v => ?_) (fun v => ?_)
    (fun u u' a b v => ?_) (fun c u a v => ?_) (fun ξ u a v => ?_) u
  · rw [G.fixVacuum, pairing_gamma_eq_det_mul]
  · simp
  · simp only [map_add, ContinuousLinearMap.add_apply, a v, b v, mul_add]
  · rw [map_smul, map_smulₛₗ, map_smulₛₗ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, a, smul_eq_mul,
      smul_eq_mul, mul_left_comm]
  · rw [gamma_wedge_intertwine, G.adjoint_powAct, G.adjoint_powAct, ← a, gamma_wedge_intertwine]
    rfl

end Model3

open Model3 in
theorem structure_of_linear_algebra_facts : ComplexLinearPullFacts → PullbackActionProperties := by
  intro hExtLemma n V _ _ _ G
  refine ⟨ext G (G.fixVacuum _) fun ξ u h => ?_, fun A B => ext G ?_ fun ξ u h => ?_, contDiff_of_contDiff_apply _ fun u => ?_, gamma_mul_contraction_comm G, pair2 G,
    fun A hA => ⟨(gamma_wedgeVector G A n coordProj2).trans (wedgeVector_linear_comb_eq_det_smul G coordProj2 _ _ fun j => ContinuousLinearMap.ext fun w => ?_), ((hExtLemma n).1 A hA).1,
      fun w => ?_, fun B g _ => (((hExtLemma n).1 A hA).2.2.2.2.2 g).1 B⟩⟩
  · rw [gamma_wedge_intertwine, h]
    rfl
  · rw [ContinuousLinearMap.mul_apply, G.fixVacuum, G.fixVacuum, G.fixVacuum]
  · simp only [ContinuousLinearMap.mul_apply] at h ⊢
    rw [gamma_wedge_intertwine, gamma_wedge_intertwine, gamma_wedge_intertwine, h]
    rfl
  · refine induction_on_wedge_span G (P := fun u => ContDiff ℝ ∞ fun A => G.Γ A u) ?_ ?_ (fun u v a b => ?_) (fun c u a => ?_) (fun ξ u a => ?_) u
    · simp only [G.fixVacuum]
      exact contDiff_const
    · simp only [map_zero]
      exact contDiff_const
    · simp only [map_add]
      exact a.add b
    · simp only [map_smul]
      exact a.const_smul c
    · simp only [gamma_wedge_intertwine]
      exact contDiff_wedge_comp G.e ξ _ a
  · rw [ContinuousLinearMap.comp_apply, ((hExtLemma n).1 A hA).2.1, ContinuousLinearMap.sum_apply]
    rfl
  · rw [FormFiberModel.conjLinearPart, FormFiberModel.conjLinearPart, ← hA, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, gamma_mul_contraction_comm, gamma_mul_contraction_comm]

end ProjectiveVarieties2.OperatorModel
