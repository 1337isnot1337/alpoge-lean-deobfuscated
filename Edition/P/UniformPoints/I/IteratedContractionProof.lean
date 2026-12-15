/- Reading edition
Combines the norm descent and specialization inputs to prove the bounded diagonalization
statement.
-/

import P.UniformPoints.G.GaussValuationsAndChartPlaces
import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.UniformPoints.L.LastVariableSpecialization

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.LastVariableSpecialization
open MvPolynomial IntermediateField Set
open Filter hiding map

theorem mul_prod_mem_pow (d0 : UniformPoints2.normCoeffsAndDegree) (uniformCriterion : UniformPoints2.extendedDegreeCalculus) : UniformPoints2.CofiniteScaledPrimitiveBound := by
  intro k K _ _ _ _ fg ι _ _ ac ne τ y tb R hR
  have s : ∀ c : K, scalar_substitution c R = ev (RingHom.id K) c R := fun c => aeval_option_elim_eq_ev c R
  obtain ⟨g, B, E, nz⟩ := exists_factor_with_nonvanishing_ev ((s _).symm.trans_ne (hR 0))
  obtain ⟨δ, hDeltaSpec⟩ := (d0 k K fg ι ac ne (Option τ) y tb B).2.1 fun z => nz K (RingHom.id K) 0 (by rw [z, map_zero])
  have hEvalNonzero : ∀ c, g.eval (algebraMap k K c) ≠ 0 := fun c z => hR c (by rw [s, E, z, map_zero, zero_mul])
  refine ⟨δ, B, hDeltaSpec, fun c => ⟨_, inv_ne_zero (hEvalNonzero c), fun O o => ?_⟩, ?_⟩
  · have b : ∀ β, O.valuation (B.coeff β) ≤ hNormSmul O B := fun β => by
      by_cases u : β ∈ B.support
      · exact Finset.le_sup (f := fun α => O.valuation (B.coeff α)) u
      · rw [notMem_support_iff.1 u, map_zero]
        exact zero_le
    have : hNormSmul O (scalar_substitution (algebraMap k K c) R) ≤ O.valuation (g.eval (algebraMap k K c)) * hNormSmul O B := Finset.sup_le fun α _ => by
      rw [s, E, coeff_C_mul, map_mul]
      exact mul_le_mul' le_rfl (val _ b (O.valuation_le_one ⟨_, o.1 c⟩) α)
    rw [pow_zero, mul_one, map_inv₀]
    exact (mul_le_mul' le_rfl this).trans_eq (inv_mul_cancel_left₀ ((map_ne_zero _).2 (hEvalNonzero c)) _)
  obtain ⟨c₀, c0, P, hPSpec, hPBound⟩ := hDeltaSpec
  have := tb.isAlgebraic_field
  have := (fg.top (adjoin k (range y))).fin
  have : Fintype (K →ₐ[adjoin k (range y)] AlgebraicClosure K) := minpoly.AlgHom.fintype _ _ _
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial ι k →ₐ[k] AlgebraicClosure K, φ = aeval (algebraMap K (AlgebraicClosure K) ∘ y) := ⟨_, rfl⟩
  have inj : Function.Injective φ.toRingHom := hφ ▸
    tb.1.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective
  have key : ∀ t, ∏ σ : K →ₐ[adjoin k (range y)] AlgebraicClosure K, ev σ.toRingHom t B = C c₀ * ev φ.toRingHom t P := fun t => by
    have := congrArg (ev (RingHom.id _) t) hPBound
    rw [numeral, finprod_eq_prod_of_fintype, map_prod, map_mul, ev_C3, hScale8, ← hφ] at this
    simpa only [ev_map2, RingHom.id_comp, RingHom.id_apply] using this
  have h2 : ∀ t, ev φ.toRingHom t P ≠ 0 := fun t =>
    right_ne_zero_of_mul ((key t).symm.trans_ne (Finset.prod_ne_zero_iff.2 fun σ _ => nz _ _ _))
  filter_upwards [eventually_primitive_ev (k := k) inj hPSpec.1 h2, eventually_sup_coeff_total_degree_ev_eq (P := P) fun z => h2 0 (by rw [z, map_zero])] with c p1 p2
  have hGoodPoint : ScaledPrimitiveForm k y δ (ev (RingHom.id K) (algebraMap k K c) B) := ⟨c₀, c0, _, ⟨p1, p2.trans hPSpec.2⟩, by
    have q : φ.toRingHom (algebraMap k _ c) = algebraMap k _ c := φ.commutes c
    rw [numeral, finprod_eq_prod_of_fintype, hScale8, ← hφ, map_ev, RingHom.comp_id, q, ← key]
    refine Finset.prod_congr rfl fun σ _ => ?_
    have q' : σ.toRingHom (algebraMap k K c) = algebraMap k _ c := (σ.restrictScalars k).commutes c
    rw [map_ev, RingHom.comp_id, q']⟩
  have a := uniformCriterion k K fg ι ac ne τ y tb
  have := (a.2 _ 0 δ (a.1 _ (hEvalNonzero c))).1 _ hGoodPoint
  rwa [zero_add, ← E, ← s] at this

end UniformPoints2.LastVariableSpecialization
