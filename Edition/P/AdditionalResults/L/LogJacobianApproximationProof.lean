/- Reading edition
Proves by contradiction that every nontrivial valuation admits a triangular perturbation
of the transcendence basis whose logarithmic Jacobian controls the given element's
valuation.
-/

import P.AdditionalResults.P.ProjectiveDynamicsUniformityReduction
import P.AdditionalResults.V.ValuationReductionAlongFieldTowers
set_option autoImplicit false

namespace DerivationHeights.LogJacobianApprox
open Polynomial IntermediateField BoundContext
noncomputable section

theorem logJacobian_approx_holds : ExistsAlgebraicApproximation := fun k L _ _ _ _ _ n D y c g A l s coeffEstimates reg O o hUniformizerLt => by_contra fun badLocus => by
  have top : ∀ a, a ∈ algClosureStage k y (n + 1) := fun a => by
    rw [mem_algClosureStage_iff, show y '' {i | i.1 < n + 1} = Set.range y by ext; simp [Fin.is_le]]
    exact c.tb.isAlgebraic_field.isAlgebraic a
  have pa : ∀ z : Fin (n + 1) → L, prob z (n + 1) = ∏ i, z i := fun z => by simp [prob, Fin.is_le]
  have hNonzeroOfMem : ∀ (i : Fin (n + 1)) (z : L), y i - z ∈ algClosureStage k y i → z ≠ 0 := fun i z a b => transcendental_over_prefix_closure c.tb.1 i
    (isAlgebraic_algebraMap (⟨_, by simpa [b] using a⟩ : algClosureStage k y i))
  replace badLocus : ∀ z : Fin (n + 1) → L, (∀ i : Fin (n + 1), y i - z i ∈ algClosureStage k y i) → ∀ i, O.valuation (s i) ≤ O.valuation (g * ∏ j, z j) ^ A :=
    fun z b i => (Finset.le_sup (f := fun i => O.valuation (s i)) (Finset.mem_univ i)).trans
      (not_lt.1 fun e => badLocus ⟨z, fun j => ⟨hNonzeroOfMem j _ (b j), mem_algClosureStage_iff.1 (b j)⟩, e⟩)
  choose H hH using fun i => IsAlgClosed.exists_pow_nat_eq (s i) coeffEstimates
  have hMulDivCancel : ∀ i, g * (H i / g) = H i := fun i => (eq_or_ne g 0).elim (fun z => by
    have : s i = 0 := by simpa [z, coeffEstimates.ne'] using badLocus y (by simp) i
    rw [z, zero_mul, (pow_eq_zero_iff coeffEstimates.ne').1 ((hH i).trans this)]) (mul_div_cancel₀ _)
  obtain ⟨W, z, a, i₀, o', -, b, hWitness, equalityExponent, e⟩ := expTower c.tb.1 (n + 1) le_rfl O o
    (by_contra fun u => hUniformizerLt (eq_top_iff.2 fun a _ => by_contra fun m => u ⟨a, top a, m⟩)) l (fun i => H i / g) (fun _ => top _) fun z b i => by
      have := badLocus z b i
      rw [← hH, map_pow, pow_le_pow_iff_left₀ zero_le' zero_le' coeffEstimates.ne', map_mul] at this
      rw [pa, map_div₀]
      exact div_le_of_le_mul₀ zero_le' zero_le' (this.trans_eq (mul_comm _ _))
  have hDivNe : ∀ i, z i / a i ≠ 0 := fun i => div_ne_zero (hNonzeroOfMem i _ (b i).1) (b i).2.2
  obtain ⟨ε, e1, e2, hEpsSpec⟩ : ∃ ε : Fin (n + 1) → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i, i ≠ i₀ → ε i = 1) ∧
      W.valuation ((z i₀ / a i₀) ^ ε i₀) < 1 := by
    rcases not_and_or.1 hWitness with u | u <;> replace u := (div_lt_one₀ (zero_le'.trans_lt (not_le.1 u))).2 (not_le.1 u)
    · exact ⟨Function.update 1 i₀ (-1), fun i => by by_cases r : i = i₀ <;> simp [r], fun i r => by simp [r], by
        rwa [Function.update_self, zpow_neg_one, inv_div, map_div₀]⟩
    · exact ⟨1, fun _ => .inl rfl, fun _ _ => rfl, by rwa [Pi.one_apply, zpow_one, map_div₀]⟩
  have kill : ∀ (i : Fin (n + 1)), ∀ x ∈ algClosureStage k y i, D i x = 0 := fun i x m => (Submodule.mem_bot _).1 (derivation_mem_supported (D i) _ ⊤
    (fun _ _ => mem_top) ⊥ (Set.forall_mem_image.2 fun j r => (Submodule.mem_bot _).2 ((c.dual i j).trans (if_neg (Fin.ne_of_gt r))))
      mem_top (mem_algClosureStage_iff.1 m))
  have mm : ∀ i j : Fin (n + 1), i < j → z i / a i ∈ algClosureStage k y j := fun i j r => div_mem (mem_prefix_closure_of_sub_mem r (b i).1) (prefix_closure_mono r.le (b i).2.1)
  obtain ⟨π, p0, p1⟩ : ∃ π : Equiv.Perm (Fin (n + 1)), π 0 = i₀ ∧ ∀ i : Fin n, π i.succ = i₀.succAbove i.rev :=
    ⟨((finSuccEquiv n).trans Fin.revPerm.optionCongr).trans (finSuccEquiv' i₀).symm, by simp, by simp⟩
  have equalityExponent := fun i : Fin n => equalityExponent _ (i₀.succAbove i.rev).2 (i₀.succAbove_ne _)
  have jac : W.valuation (logJacobianDet2 D fun i => (z (π i) / a (π i)) ^ ε (π i)) * W.valuation (∏ i, z i) = 1 := by
    obtain ⟨M, hM⟩ : ∃ M : Matrix _ _ L, M = .of fun r i => D r ((z i / a i) ^ ε i) / (z i / a i) ^ ε i := ⟨_, rfl⟩
    have t : M.BlockTriangular id := fun r i u => by rw [hM, Matrix.of_apply, kill r _ (zpow_mem (mm i r u) _), zero_div]
    have u : ∀ i, W.valuation (M i i * z i) = 1 := fun i => by
      have d := kill i _ (b i).1
      rw [map_sub, c.dual, if_pos rfl, sub_eq_zero] at d
      have := hNonzeroOfMem i _ (b i).1
      have := (b i).2.2
      have := zpow_ne_zero (ε i) (hDivNe i)
      have : M i i * z i = ε i := by
        rw [hM, Matrix.of_apply, Derivation.leibniz_zpow, Derivation.leibniz_div_const _ _ _ (kill i _ (b i).2.1), ← d,
          zpow_sub_one₀ (hDivNe i), smul_eq_mul, smul_eq_mul, zsmul_eq_mul]
        generalize (z i / a i) ^ ε i = w at *
        field_simp
      rcases e1 i with u | u <;> simp [this, u, -map_mul]
    rw [show (logJacobianDet2 D fun i => (z (π i) / a (π i)) ^ ε (π i)) = (M.submatrix id π).det from hM ▸ rfl, Matrix.det_permute',
      Matrix.det_of_upperTriangular t, map_mul, mul_assoc, ← map_mul W.valuation (∏ i, M i i), ← Finset.prod_mul_distrib, map_prod,
      Finset.prod_eq_one fun i _ => u i]
    rcases Int.units_eq_one_or π.sign with u | u <;> simp [u]
  have hEpsSuccAbove : ∀ i, ε (i₀.succAbove i) = 1 := fun i => e2 _ (i₀.succAbove_ne i)
  refine (reg W (fun i => (z (π i) / a (π i)) ^ ε (π i)) ⟨o', zpow_ne_zero _ (hDivNe _), by simpa only [p0] using hEpsSpec, fun P r => ?_⟩).not_ge ?_
  · simp only [p1, hEpsSuccAbove, zpow_one]
    refine le_antisymm ?_ (linear_independent_of_cover o' _ (fun i => algClosureStage k y (i₀.succAbove i.rev)) (fun i => ⟨equalityExponent i, fun j u =>
      mm _ _ (Fin.succAbove_lt_succAbove_iff.2 (Fin.rev_lt_rev.2 u))⟩) P r)
    exact ((Over.exists_prime_of_valuation2 o' fun i => (W.valuation_le_one_iff _).1 (equalityExponent i).1).choose_spec.2 P).1
  refine (mul_le_mul_right (Finset.sup_le fun i _ => ?_ : maxValuation2 W s ≤ (W.valuation (∏ i, z i) * W.valuation g) ^ A) _).trans_eq
    (by rw [← mul_pow, ← mul_assoc, jac, one_mul])
  rw [← hH, ← hMulDivCancel, map_pow, map_mul, mul_comm, ← pa]
  exact pow_le_pow_left' (mul_le_mul_left (e i) _) _

end
end DerivationHeights.LogJacobianApprox
