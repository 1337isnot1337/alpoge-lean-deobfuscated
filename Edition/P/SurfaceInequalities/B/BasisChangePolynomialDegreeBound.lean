/- Reading edition
Relates linear-form polynomials under change of basis, shows substitution preserves
nonvanishing and bounds valuations of products, then proves an effective degree bound for
polynomials vanishing in generated lattices.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace effective_degree_bound

variable {K W σ κ : Type} [Field K] [AddCommGroup W] [Module K W]

theorem aeval_toMvPolynomial2 (e : Basis σ K W) (l : W →ₗ[K] K) (w : W) :
    aeval (fun i => l (e i)) (toMvPolynomial3 e w) = l w := by
  have h :
      (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap ∘ₗ toMvPolynomial3 e = l :=
    e.ext fun i => by simp [toMvPolynomial3]
  exact LinearMap.congr_fun h w

theorem bind_coord_change (e : Basis σ K W) (f : Basis κ K W) (w : W) :
    bind₁ (fun k => toMvPolynomial3 e (f k)) (toMvPolynomial3 f w) = toMvPolynomial3 e w := by
  have h : (bind₁ (fun k => toMvPolynomial3 e (f k)) :
      MvPolynomial κ K →ₐ[K] MvPolynomial σ K).toLinearMap ∘ₗ toMvPolynomial3 f = toMvPolynomial3 e :=
    f.ext fun k => by simp [toMvPolynomial3]
  exact LinearMap.congr_fun h w

theorem bind_ne_zero_of_ne_zero (e : Basis σ K W) (f : Basis κ K W) {φ : MvPolynomial σ K} (h : φ ≠ 0) :
    bind₁ (fun i => toMvPolynomial3 f (e i)) φ ≠ 0 := by
  intro h0
  apply h
  have h1 := congrArg (bind₁ (fun k => toMvPolynomial3 e (f k))) h0
  rw [bind₁_bind₁, map_zero] at h1
  simp only [bind_coord_change] at h1
  simpa [toMvPolynomial3, bind₁_X_left] using h1

theorem valuation_eval_pow_le {A : Type} [CommRing A] [Algebra K A] (V : ValuationSubring K) (ev : A →ₐ[K] K)
    (T : Set A) (γ : V.ValueGroup) (hT : ∀ a ∈ T, V.valuation (ev a) ≤ γ) :
    ∀ m : ℕ, ∀ a ∈ T ^ m, V.valuation (ev a) ≤ γ ^ m
  | 0, a, ha => by
    rw [pow_zero, Set.mem_one] at ha
    simp [ha]
  | m + 1, a, ha => by
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Set.mem_mul.mp ha
    rw [map_mul, map_mul, pow_succ]
    exact mul_le_mul' (valuation_eval_pow_le V ev T γ hT m b hb) (hT c hc)

end effective_degree_bound

theorem effective_degree_bound : EffectiveDegreeStatement := by
  intro L Ω K _ _ _ _ _ t x hL hx W _ _ _ G
  have := hx.closed
  have := hL.baseClosed
  let f := Module.finBasis K W
  let S : Finset K := insert 1 (G.biUnion fun g => Finset.univ.image (f.repr g))
  have hS : HasNonzero2 S := ⟨1, Finset.mem_insert_self _ _, one_ne_zero⟩
  refine ⟨finsetDivisor K S, fun σ _ e m D φ hφ hsym => ?_⟩
  have hinj : Function.Injective (mapConstant Ω : L → K) := fun a b h =>
    (algebraMap L Ω).injective ((algebraMap Ω K).injective h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (finrank K W) → L,
      aeval (fun k => (mapConstant Ω (ℓ k) : K)) (bind₁ (fun i => toMvPolynomial3 f (e i)) φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply effective_degree_bound.bind_ne_zero_of_ne_zero e f hφ
    refine MvPolynomial.funext_set (fun _ => Set.range (mapConstant Ω : L → K))
      (fun _ => Set.infinite_range_of_injective hinj) fun y hy => ?_
    choose ℓ hℓ using fun k => hy k (Set.mem_univ k)
    have hy' : y = fun k => mapConstant Ω (ℓ k) := funext fun k => (hℓ k).symm
    rw [hy', ← coe_aeval_eq_eval, map_zero]
    exact hc ℓ
  let l : W →ₗ[K] K := ∑ k, (mapConstant Ω (ℓ k) : K) • f.coord k
  have hl : ∀ w, l w = ∑ k, (mapConstant Ω (ℓ k) : K) * f.repr w k := fun w => by
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, Basis.coord_apply,
      smul_eq_mul]
  have hFunEq : (fun k => l (f k)) = fun k => (mapConstant Ω (ℓ k) : K) := funext fun k => by
    simp [hl, Finsupp.single_apply]
  have hEvalNe : aeval (fun i => l (e i)) φ ≠ 0 := by
    rw [← hFunEq, aeval_bind₁] at hℓ
    simpa only [effective_degree_bound.aeval_toMvPolynomial2] using hℓ
  refine effective_iff_exists_valuation_le.mpr ⟨_, hEvalNe, fun V hV => ?_⟩
  have hg : ∀ a ∈ toMvPolynomial3 e '' (G : Set W),
      V.valuation (aeval (fun i => l (e i)) a) ≤ divisorValue (finsetDivisor K S) V := by
    rintro _ ⟨g, hg, rfl⟩
    rw [effective_degree_bound.aeval_toMvPolynomial2, hl]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]
    have h1 : V.valuation (mapConstant Ω (ℓ k) : K) ≤ 1 := (V.valuation_le_one_iff _).mpr (hV (ℓ k))
    have h2 : V.valuation (f.repr g k) ≤ divisorValue (finsetDivisor K S) V := by
      have := valuation_le_budget_valClosure (K := K) hS V (s := f.repr g k)
        (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨g, hg, by simp⟩))
      simpa using this
    simpa using mul_le_mul' h1 h2
  have h3 :=
    map_mem_of_mem (aeval (fun i => l (e i)) : MvPolynomial σ K →ₐ[K] K).toLinearMap (hsym V hV)
  have h4 := valuation_le_of_mem_closure (γ' := divisorValue (finsetDivisor K S) V ^ m) (fun s hs => by
    obtain ⟨a, ha, rfl⟩ := hs
    exact effective_degree_bound.valuation_eval_pow_le V _ _ _ hg m a ha) h3
  rw [divisorValue_add, budget_nsmul]
  exact h4

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
