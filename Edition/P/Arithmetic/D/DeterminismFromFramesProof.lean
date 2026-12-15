/- Reading edition
Derives the determinism statement from frame data by combining norm mean degree axioms
with assumed inputs, extracting a unit witness and inclusion data for the chosen frame.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

theorem determinism_from_frames_holds : WronskianImplication := by
  intro hA hK hC hP hAux L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs b q e c hq he
  obtain ⟨hu, ⟨w, hw, hwu⟩, hint⟩ := (hA.mean L Ω t hb).exists_local_uniformizer_pow_factorization C.N b
  obtain ⟨d0, hd0, -⟩ := hC L Ω t hb C.N b d₀ hs.scaledDerivation.1 hs.scaledDerivation.2 w hw hwu
  obtain ⟨-, hBound, -, -, hjSurj⟩ := hAux L Ω F t hb hg C r d₀ d a₀ a hs
  have keep := (hK L Ω t hb C.N).2
  have n0 := (keep d₀ (.inr hs.scaledDerivation.1) fun c => ⟨0, by rw [hs.scaledDerivation.2, map_zero]⟩).1 w hw
  have n1 := fun i => (keep (d i) (.inl (hs.derivSpec i).1) (hs.derivSpec i).2).1 w hw
  have bne : ∀ {x : Ω}, x ≠ 0 → b.1 x ≠ 0 := fun h => (Valuation.ne_zero_iff _).2 h
  have hc0 : ∀ j, c j ≠ 0 := fun j h => hq.on.linear_independent2.ne_zero j (by rw [h, zero_smul])
  have hqMem : ∀ j, q j ∈ C.X.R 2 0 := fun j => hq.span ▸ Submodule.subset_span ⟨j, rfl⟩
  have hν : ∀ j, C.ν 2 b (q j) = (b.1 (c j))⁻¹ := fun j => by
    have := hq.on.smul (c j)⁻¹ (Submodule.subset_span ⟨j, rfl⟩)
    rwa [hq.on.apply, mul_one, inv_smul_smul₀ (hc0 j), map_inv₀] at this
  have hIntegral : ∀ j, ∀ y ∈ C.N.1, b.1 y ≤ C.ν 2 b (q j) → y ∈ b.1.integer := fun j y hy h => by
    rcases eq_or_ne y 0 with rfl | h0
    · exact zero_mem _
    obtain ⟨n, hn⟩ := hint y hy
    have h1 := neg_log_le_of_le (pos_iff_ne_zero.2 (bne h0)) h
    rw [hν, neg_log_inv, hn] at h1
    have h2 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (by linarith [(hq.size j).2]) hu.le
    have h3 : (0 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast h2 : (-1 : ℤ) < n)
    exact (negLog_le_iff one_ne_zero (bne h0)).1 (by rw [neg_log_one, hn]; positivity)
  obtain ⟨x, x0, hxMem, xl, hx⟩ : ∃ x, x ≠ 0 ∧ x ∈ C.N.1 ∧ size2 (b.1 x) = (if C.Good b then 0 else b.positiveOrderInf C.N) ∧
      (if C.Good b then 1 else w) = x := by
    split_ifs
    · exact ⟨1, one_ne_zero, one_mem _, by rw [map_one, neg_log_one], rfl⟩
    · refine ⟨w, ?_, hw, hwu, rfl⟩
      rintro rfl
      rw [map_zero, neg_log_zero] at hwu
      exact hu.ne hwu
  have hPApplied := fun j => hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu _ (hqMem j)
  have rat := fun j => hBound _ (hqMem j) fun γ => hq.inv γ j
  rw [hx] at hPApplied
  have key : x / d₀ w * wronskianDet C.X a₀ a q ∈ b.1.integer := by
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω := Matrix.of fun i j => derivationResidueSum C.X (Matrix.vecCons a₀ a i) (q j)
    let k : Fin (r + 1) → Ω := Matrix.vecCons 0 fun i => -(d i w / d₀ w)
    have h1 := Matrix.det_eq_of_forall_row_eq_smul_add_const (A := Matrix.of fun i j => B i j + k i * B 0 j) (B := B)
      k 0 rfl fun _ _ => rfl
    have h2 := Matrix.det_mul_column (Matrix.vecCons (x / d₀ w) 1) (Matrix.of fun i j => B i j + k i * B 0 j)
    rw [h1, Fin.prod_univ_succ] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.one_apply, prod_const_one, mul_one] at h2
    rw [wronskianDet, ← h2, Matrix.det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => ?_)
    refine Fin.cases ?_ (fun i => ?_) (σ j)
    · simpa [B, k] using hIntegral j _ (mul_mem (div_mem hxMem n0) (rat j).1) (hPApplied j).1
    · simpa [B, k, sub_eq_add_neg] using
        hIntegral j _ (sub_mem ((rat j).2 i) (mul_mem (div_mem (n1 i) n0) (rat j).1)) ((hPApplied j).2 i)
  obtain ⟨-, q0, hqProp⟩ := hjSurj q hq.span
  choose g hg' using fun i => IsOrthonormal2.mem_span_of (e i) (hq.span ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩ :
    e i ∈ Submodule.span Ω (Set.range q))
  have e1 : wronskianDet C.X a₀ a e = (Matrix.of g).det * wronskianDet C.X a₀ a q := by
    rw [← hqProp]
    exact congrArg _ (funext hg')
  have hDetNe : (Matrix.of g).det ≠ 0 := left_ne_zero_of_mul (e1 ▸ (hjSurj e he).2.1)
  have e2 : determinantNorm Ω (C.ν 2 b) e = (∏ j, b.1 (c j))⁻¹ * b.1 (Matrix.of g).det := by
    rw [← map_prod, ← map_inv₀, ← map_mul, ← prod_inv_distrib, ← Matrix.det_mul_row,
      ← (hA.norm Ω F F b.1).change2 _ _ _ _ hq.on]
    refine congrArg _ (funext fun i => (hg' i).trans (sum_congr rfl fun j _ => ?_))
    rw [smul_smul, Matrix.of_apply, Matrix.of_apply, mul_comm, mul_inv_cancel_left₀ (hc0 j)]
  have h5 := (negLog_le_iff one_ne_zero (bne (mul_ne_zero (div_ne_zero x0 d0) q0))).2 key
  rw [neg_log_one, map_mul, neg_log_mul (bne (div_ne_zero x0 d0)) (bne q0), div_eq_mul_inv, map_mul,
    neg_log_mul (bne x0) (bne (inv_ne_zero d0)), map_inv₀, neg_log_inv, hd0, xl] at h5
  rw [wronskianDefect, e1, e2, map_mul, neg_log_mul (bne hDetNe) (bne q0),
    neg_log_mul (inv_ne_zero (prod_ne_zero_iff.2 fun j _ => bne (hc0 j))) (bne hDetNe), neg_log_inv,
    dim_prod2 _ _ fun j _ => bne (hc0 j)]
  linarith

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
