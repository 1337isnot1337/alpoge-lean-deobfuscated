/- Reading edition
Bounds tensor heights by sums of factor heights, identifies heights under number field
embeddings, and controls iterated logarithmic heights using canonical height.
-/

import P.AdditionalResults.P.PreperiodicOrbitsAndUltraproducts
import P.AdditionalResults.U.UltrapowerEvaluationAndOrbitTransfer
import P.AdditionalResults.F.FinitePlaceHeightsAndOrbitZeros
set_option autoImplicit false

namespace IntegralBasis.IntegralChangeOfBasis
open DerivationHeights.IntegralChangeOfBasis MvPolynomial Filter BoundContext ArithmeticBackground
variable {ι K : Type} [Fintype ι] [Field K] [NumberField K]
theorem affineHeight_outer_mul_le {ι' : Type} [Fintype ι'] (x : ι → Qbar) (y : ι' → Qbar) : algebraicTupleLogHeight (fun p : ι × ι' => x p.1 * y p.2) ≤ algebraicTupleLogHeight x + algebraicTupleLogHeight y := by
  by_cases h : x = 0 ∨ y = 0
  · rw [show (fun p : ι × ι' => x p.1 * y p.2) = fun _ => 0 from funext fun p => by rcases h with rfl | rfl <;> simp, affineHeight_const]
    exact add_nonneg (normalized_log_height_nonneg3 _) (normalized_log_height_nonneg3 _)
  · exact (affineHeight_mul_outer (not_or.1 h).1 (not_or.1 h).2).le
theorem affine_height_tensor_le_sum (d : ℕ) (v : Fin d → ι → Qbar) : algebraicTupleLogHeight (toTensor2 v) ≤ ∑ s, algebraicTupleLogHeight (v s) := by
  induction d with
  | zero => exact ((congrArg algebraicTupleLogHeight (funext fun J => Fin.prod_univ_zero _)).trans (affineHeight_const 1)).trans_le (Fin.sum_univ_zero _).ge
  | succ d ih =>
    rw [show toTensor2 v = (fun p : ι × (Fin d → ι) => v 0 p.1 * toTensor2 (fun s => v s.succ) p.2) ∘ fun J => (J 0, fun s => J s.succ) from
      funext fun J => Fin.prod_univ_succ _, Fin.sum_univ_succ]
    exact (DerivationHeights.ProjPolynomial.affine_height_comp_le _ _).trans ((affineHeight_outer_mul_le _ _).trans (add_le_add le_rfl (ih _)))
theorem affine_height_embedding_eq_normalized (e : K →ₐ[ℚ] Qbar) (x : ι → K) : algebraicTupleLogHeight (fun j => e (x j)) = Height.logHeight x / Module.finrank ℚ K := by
  obtain ⟨K', ε, h⟩ : ∃ (K' : HeightElimination) (ε : K ≃ₐ[ℚ] K'.F), ∀ a, e a = ε a := ⟨⟨e.fieldRange,
    (AlgEquiv.ofInjectiveField e).toLinearEquiv.finiteDimensional⟩, AlgEquiv.ofInjectiveField e, fun _ => rfl⟩
  letI := ε.toRingEquiv.toRingHom.toAlgebra
  have q : Height.logHeight (fun j => ε (x j)) = _ := logHeight_algebraMap_eq_mul (L := K'.F) x
  have : 0 < Module.finrank K K'.F := Nat.pos_of_ne_zero fun z => (Module.finrank_pos (R := ℚ) (M := K'.F)).ne' (by
    rw [← Module.finrank_mul_finrank ℚ K K'.F, z, mul_zero])
  rw [funext fun j => h (x j), affineHeight_comp_embedding K' fun j => ε (x j), q, ← Module.finrank_mul_finrank ℚ K K'.F, Nat.cast_mul, mul_comm,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.2 this.ne')]
theorem logHeight_iterate_le2 {N e : ℕ} (e2 : 2 ≤ e) (f : SupportingContext.ProjectiveEndomorphism K N e) (x : Fin (N + 1) → K) :
    ∃ C, ∀ n, Height.logHeight (f.act2^[n] x) ≤ f.canonicalHeight8 x * e ^ n + C := by
  obtain ⟨C, h⟩ := ArithmeticBackground.homogeneous_map_height_estimate f.F e f.hom f.hTrivialZero
  have C0 := (abs_nonneg _).trans (h 0)
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have p : ∀ n, (0 : ℝ) < e ^ n := fun n => by positivity
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun n => Height.logHeight (f.act2^[n] x) := ⟨_, rfl⟩
  replace h : ∀ n, -C ≤ H (n + 1) - e * H n ∧ H (n + 1) - e * H n ≤ C := fun n => by
    simp only [hH, Function.iterate_succ_apply']; exact abs_le.1 (h _)
  have m : Monotone fun n => (H n - C) / e ^ n := monotone_nat_of_le_succ fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by linarith)).2
      (by linarith [(h n).1, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have a : Antitone fun n => (H n + C) / e ^ n := antitone_nat_of_succ_le fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).2
      (by linarith [(h n).2, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have b : BddAbove (Set.range fun n => (H n - C) / e ^ n) := ⟨_, Set.forall_mem_range.2 fun n =>
    (div_le_div_of_nonneg_right (by linarith) (p n).le).trans (a n.zero_le)⟩
  have t := (tendsto_atTop_ciSup m b).add ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le e1)).const_div_atTop C)
  simp only [← add_div, sub_add_cancel, add_zero] at t
  have := fun n => (div_le_iff₀ (p n)).1 ((le_ciSup b n).trans_eq t.limUnder_eq.symm)
  subst hH
  exact ⟨C, fun n => sub_le_iff_le_add.1 (this n)⟩
end IntegralBasis.IntegralChangeOfBasis
