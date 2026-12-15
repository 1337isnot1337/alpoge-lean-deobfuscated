/- Reading edition
Defines recursive polynomial substitution along a rooted chart tree, proves linearity and
stabilization at node depth, and relates evaluations through Jacobian powers.
-/

import P.ExplicitBounds.S.ScaledChartRowSubstitution
import P.ExplicitBounds.B.BoundedAlgebraicSpecializationData

noncomputable section

namespace ArithBounds.WeightedMonomials

open MvPolynomial Construction6

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def treeSubstitution {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
    {Φ : PolynomialGrowthFiltration K R s H} {B : Type} [DecidableEq B] (𝒯 : CoordinateExchangeTree p K Φ g B)
    (η : B → Fin m → WittChartPoly R s m) (N : ℕ) (Q₀ : WittChartPoly R s m) :
    ℕ → B → WittChartPoly R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      substituteChart (𝒯.pos β) (η β) (𝒯.exchange β h).inverseExchangeDerivative N
        (treeSubstitution 𝒯 η N Q₀ n (𝒯.parent β))

variable {p K} {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ}
  {Φ : PolynomialGrowthFiltration K R s H} {B : Type} [DecidableEq B] (𝒯 : CoordinateExchangeTree p K Φ g B)
  (η : B → Fin m → WittChartPoly R s m) (N : ℕ)

omit [CharP K p] [DecidableEq B] in
private theorem eq_root_of_depth_eq_zero {β : B} (h : 𝒯.depth β = 0) : β = 𝒯.root := by
  by_contra hβ
  have := (𝒯.step β hβ).1
  omega

omit [CharP K p] in
theorem treeSubstitution_root (Q₀ : WittChartPoly R s m) (n : ℕ) :
    treeSubstitution p K 𝒯 η N Q₀ n 𝒯.root = Q₀ := by
  cases n <;> simp [treeSubstitution]

omit [CharP K p] in
private theorem treeSubstitution_succ (Q₀ : WittChartPoly R s m) (n : ℕ) {β : B}
    (h : β ≠ 𝒯.root) :
    treeSubstitution p K 𝒯 η N Q₀ (n + 1) β =
      substituteChart (𝒯.pos β) (η β) (𝒯.exchange β h).inverseExchangeDerivative N
        (treeSubstitution p K 𝒯 η N Q₀ n (𝒯.parent β)) := by
  simp [treeSubstitution, h]

omit [CharP K p] in
theorem exists_linearMap_treeSubstitution (n : ℕ) (β : B) :
    ∃ L : WittChartPoly R s m →ₗ[R] WittChartPoly R s m, ∀ Q₀,
      treeSubstitution p K 𝒯 η N Q₀ n β = L Q₀ := by
  induction n generalizing β with
  | zero => exact ⟨LinearMap.id, fun _ => rfl⟩
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · exact ⟨LinearMap.id, fun Q₀ => by rw [h, treeSubstitution_root]; rfl⟩
    obtain ⟨L, hL⟩ := ih (𝒯.parent β)
    refine ⟨LinearMap.mulLeft R (C ((𝒯.exchange β h).inverseExchangeDerivative ^ N)) ∘ₗ
      (aeval fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v).toLinearMap ∘ₗ L,
      fun Q₀ => ?_⟩
    rw [treeSubstitution_succ 𝒯 η N Q₀ n h, hL]
    rfl

omit [CharP K p] in
private theorem iterate_chart_substitution_stable (Q₀ : WittChartPoly R s m) {n n' : ℕ} {β : B}
    (hn : 𝒯.depth β ≤ n) (hn' : 𝒯.depth β ≤ n') :
    treeSubstitution p K 𝒯 η N Q₀ n β = treeSubstitution p K 𝒯 η N Q₀ n' β := by
  induction n generalizing n' β with
  | zero =>
    rw [eq_root_of_depth_eq_zero 𝒯 (Nat.le_zero.1 hn)]
    cases n' <;> simp [treeSubstitution]
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · subst h
      cases n' <;> simp [treeSubstitution]
    have hlt := (𝒯.step β h).1
    obtain ⟨k, rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by omega⟩
    rw [treeSubstitution_succ 𝒯 η N Q₀ n h, treeSubstitution_succ 𝒯 η N Q₀ k h,
      ih (n' := k) (β := 𝒯.parent β) (by omega) (by omega)]

omit [CharP K p] in
theorem treeSubstitution_depth (Q₀ : WittChartPoly R s m) {β : B} (h : β ≠ 𝒯.root) :
    treeSubstitution p K 𝒯 η N Q₀ (𝒯.depth β) β =
      substituteChart (𝒯.pos β) (η β) (𝒯.exchange β h).inverseExchangeDerivative N
      (treeSubstitution p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)) := by
  have hlt := (𝒯.step β h).1
  obtain ⟨r, hr⟩ : ∃ r, 𝒯.depth β = r + 1 := ⟨𝒯.depth β - 1, by omega⟩
  rw [hr, treeSubstitution_succ 𝒯 η N Q₀ r h,
    iterate_chart_substitution_stable 𝒯 η N Q₀ (n := r) (n' := 𝒯.depth (𝒯.parent β)) (by omega) le_rfl]

theorem eval_iterate_chart_substitution
    (hη : ∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
      (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f (𝒯.ξ (𝒯.parent β) (𝒯.pos β)) →
      (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (evalWittLift p K
          (fun o : Option (Fin s) => o.elim Y x) (𝒯.exchange β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) =
        eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j))
    (Q₀ : WittChartPoly R s m) (A : Type) [CommRing A] [Algebra K A]
    (z : 𝒯.isWittFrameRealization p K m A) (β : B) :
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N * eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
        (treeSubstitution p K 𝒯 η N Q₀ (𝒯.depth β) β) := by
  induction hn : 𝒯.depth β using Nat.strong_induction_on generalizing β with
  | _ n ih =>
  subst hn
  by_cases hr : β = 𝒯.root
  · subst hr
    simp [treeSubstitution_root, 𝒯.jacRoot]
  have hEvalFun : (fun v : Fin s × Fin m => eval₂ z.f.toRingHom
      (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
      (if v.1 = 𝒯.pos β then η β v.2 else X v)) =
      fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1) := by
    funext v
    split_ifs with hWitness
    · rw [hWitness]
      exact (hη β hr A z.f _ _ (z.coeff_zero _ _) (z.coeff_zero β) (z.edgeCondition β hr)
          v.2).symm
    · rw [eval₂_X]
      exact (z.coeff_eq β hr v.1 hWitness _ v.2.isLt).symm
  have hExchangePowProd : z.f (𝒯.exchange β hr).exchangeDerivative ^ N * z.f (𝒯.exchange β hr).inverseExchangeDerivative ^ N
      = 1 := by
    rw [← mul_pow, ← map_mul, mul_inverse_eq_one, map_one, one_pow]
  have hEvalBind := eval₂Hom_bind₁ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1))
    (fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v)
    (treeSubstitution p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β))
  simp only [coe_eval₂Hom] at hEvalBind
  rw [treeSubstitution_depth 𝒯 η N Q₀ hr, substituteChart, eval₂_mul, eval₂_C, aeval_eq_bind₁, hEvalBind, hEvalFun,
    𝒯.jacParent β hr, map_mul, mul_pow,
    ih _ (𝒯.step β hr).1 (𝒯.parent β) rfl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
  linear_combination (-(z.f (𝒯.jac (𝒯.parent β)) ^ N * eval₂ (z.f : R →+* A)
    (fun v => (z.x (𝒯.parent β) v.1).coeff ((v.2 : ℕ) + 1))
    (treeSubstitution p K 𝒯 η N Q₀ (𝒯.depth (𝒯.parent β)) (𝒯.parent β)))) * hExchangePowProd

end ArithBounds.WeightedMonomials
