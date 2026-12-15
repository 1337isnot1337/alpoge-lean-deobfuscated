/- Reading edition
Proves the uniform degree bound for theta relations at level M with 4 ∣ M and shows the
relation counting bound is a computable function.
-/

import P.Periods.T.ThetaLevelExtensionDegree
import P.Periods.U.UniformThetaBoundsAndPointSeparation

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 Module MvPolynomial IntermediateField

open private exists_algHom_to_field_ker_eq from P.Periods.U.UniformThetaFieldDegreeBound

variable {g M : ℕ}

theorem uniform_degree_bound_theta_relation (hM : 0 < M) (h₄ : 4 ∣ M) : uniformDegreeBound g M hM (thetaRelationCountingBound g M) := by
  intro Ω hOmega L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a top free
  obtain ⟨t, ht⟩ : ∃ t, t = ((g + 1) * M ^ 2) ^ g := ⟨_, rfl⟩
  have hk : (g + 1) * t ≠ 0 := by rw [ht]; positivity
  obtain ⟨L', _, _, _, z, rfl, rfl, d⟩ := exists_theta_level_extension hM.ne' h₄ hk Ω hOmega L i y hy
  have := theta_ideal_is_prime (M := M) z.i hOmega
  obtain ⟨K', _, _, π, ker⟩ := exists_algHom_to_field_ker_eq (L := L') (thetaRelationIdeal L' z.i z.Ω M)
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := .of_algebraMap_eq' rfl
  let o : ThetaCharacteristic g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨φ, hφ⟩ := exists_ratio_map_of_ker_eq ρ ((π.restrictScalars L).comp (mapAlgHom (Algebra.ofId L L')))
    (hρ.trans (Ideal.ext fun G => by
      rw [RingHom.mem_ker (f := AlgHom.comp _ _), AlgHom.comp_apply, AlgHom.restrictScalars_apply, ker,
        thetaRelationIdeal, thetaRelationIdeal, RingHom.mem_ker, RingHom.mem_ker, coe_eval₂Hom, coe_eval₂Hom,
        mapAlgHom_apply, eval₂_map]
      rfl)) o
  have ρ₀ : ρ (X o) ≠ 0 := fun e => variable_not_mem_theta_ideal _ hOmega o (hρ.le e)
  have π₀ : π (X o) ≠ 0 := mt (ker _).1 (variable_not_mem_theta_ideal _ hOmega o)
  let _ : Algebra (thetaFunctionField hM ρ) K' := φ.toAlgebra
  have : IsScalarTower L (thetaFunctionField hM ρ) K' := .of_algebraMap_eq fun c => (φ.commutes c).symm
  refine (finrank_adjoin_ratios_le2 (L := L) (L' := L') (K' := K') (t := t) (o := o)
    (x := fun c => (⟨_, subset_adjoin _ _ ⟨c, rfl⟩⟩ : thetaFunctionField hM ρ)) ?_ (Subtype.ext (div_self ρ₀)) ?_
    L'' K'' (u := fun j => linearThetaCombination hM ρ (a j)) (fun _ => rfl) top free).imp_right fun h => h.trans ?_
  · refine lift_injective _ ?_
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  · obtain ⟨κ, s, hs, span, ind⟩ := exists_linearIndependent' L' fun f : Fin ((g + 1) * t) → ThetaCharacteristic g M =>
      ∏ j, algebraMap (thetaFunctionField hM ρ) K' ⟨_, subset_adjoin _ _ ⟨f j, rfl⟩⟩
    let _ := Fintype.ofInjective s hs
    rw [← span, finrank_span_eq_card ind]
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) (Nat.pow_lt_pow_left t.lt_succ_self g.succ_ne_zero)
    obtain ⟨c, c₀, hc⟩ := linear_dependence_mod_theta_ideal z hM.ne' (even_iff_two_dvd.2 (.trans (by decide) h₄)) hk
      (G := fun b => ∏ j, X (s b j)) (fun b => by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X L' (s b j))
      (h.trans_eq' (by rw [mul_right_comm, mul_pow, ← ht, pow_succ']))
    refine c₀ (funext (Fintype.linearIndependent_iff.1 ind c ?_))
    have e := congrArg (· / π (X o) ^ ((g + 1) * t)) ((ker _).2 hc)
    simp only [map_sum, map_smul, map_prod, zero_div, Finset.sum_div, smul_div_assoc] at e
    refine .trans (Finset.sum_congr rfl fun b _ => congrArg _ ?_) e
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ => (hφ _).trans (by simp)
  · rw [thetaRelationCountingBound, ← ht, show Fintype.card (ThetaCharacteristic g M) = M ^ (2 * g) by simp [two_mul, pow_add]]
    exact Nat.mul_le_mul_right _ d

theorem computable_theta_relation_count : Computable₂ thetaRelationCountingBound := by
  have level : Computable fun x : ℕ × ℕ => thetaLevelCountingBound x.1 x.2 := by
    unfold thetaLevelCountingBound
    fun_prop
  have base : Computable fun x : ℕ × ℕ => ((x.1 + 1) * x.2 ^ 2) ^ x.1 := by fun_prop
  have card : Computable fun x : ℕ × ℕ => x.2 ^ (2 * x.1) := by fun_prop
  have index := Computable.fst.pair (Computable2.tailComplementSum.mul Computable.snd (Computable2.tailComplementSum.mul (Computable2.tailComplementSum.computable_succ Computable.fst) base))
  have power := Computable2.tailComplementSum.pow base card
  have product := Computable2.tailComplementSum.mul (Computable2.tailComplementSum.comp level index) power
  exact product

end PeriodLatticeRealization
