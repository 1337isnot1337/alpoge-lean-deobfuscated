/- Reading edition
Shows that volume transforms by the valuation of the determinant under matrix change of
basis and is monotone in the norm. Volume is at most one when all vectors have norm at
most one.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

namespace VolumeBounds

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem volume_matrix_smul (hN : LocalNormProperties Ω V V b) (μ : V → ℝ≥0) {m : ℕ} (φ y : Fin m → V) (hφ : IsOrthonormal2 b μ φ)
    (hy : ∀ i, y i ∈ Submodule.span Ω (Set.range φ)) (M : Matrix (Fin m) (Fin m) Ω) :
    determinantNorm Ω μ (fun i => ∑ j, M i j • y j) = b M.det * determinantNorm Ω μ y := by
  choose Y hY using fun i => IsOrthonormal2.mem_span_of (e := φ) (y i) (hy i)
  have h1 : y = fun i => ∑ k, Matrix.of Y i k • φ k := funext fun i => by rw [hY i]; rfl
  have h2 : (fun i => ∑ j, M i j • y j) = fun i => ∑ k, (M * Matrix.of Y) i k • φ k := by
    funext i
    rw [h1]
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [h2, hN.change2 μ m φ (M * Matrix.of Y) hφ, h1, hN.change2 μ m φ (Matrix.of Y) hφ, Matrix.det_mul, map_mul]

theorem volume_mono (μ μ' : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (W : Submodule Ω V) (hy : ∀ i, y i ∈ W)
    (h : ∀ v ∈ W, μ v ≤ μ' v) : determinantNorm Ω μ y ≤ determinantNorm Ω μ' y := by
  unfold determinantNorm
  refine ciInf_mono (OrderBot.bddBelow _) fun g => Finset.prod_le_prod' fun i _ => ?_
  exact h _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy j))

theorem volume_le_one_of_norm_le_one (μ : V → ℝ≥0) {m : ℕ} (y : Fin m → V) (h : ∀ i, μ (y i) ≤ 1) : determinantNorm Ω μ y ≤ 1 := by
  unfold determinantNorm
  refine (ciInf_le (OrderBot.bddBelow _) 1).trans ?_
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.prod_le_one' fun i _ => h i

end VolumeBounds

theorem volume_bound_statement : DropBoundImplication := by
  intro hA hB L Ω F _ _ _ _ _ _ t hb hg C b r q c hqBasis
  obtain ⟨-, hBChain, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨hu, ⟨w, hwMemN, hwSpec⟩, -⟩ := (hA.mean L Ω t hb).exists_local_uniformizer_pow_factorization C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, neg_log_zero] at hwSpec; linarith
  have hN := hA.norm Ω F F b.1
  have hon : IsOrthonormal2 b.1 (C.ν 2 b) fun i => c i • q i := hqBasis.on
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 : C.ν 2 b (c i • q i) = 1 := hon.apply i
    rw [h, zero_smul, hon.apply_zero2] at h1
    exact zero_ne_one h1
  have hqMem : ∀ i, q i ∈ C.X.R 2 0 := fun i => hqBasis.span ▸ Submodule.subset_span ⟨i, rfl⟩
  have hSpanEq : Submodule.span Ω (Set.range fun i => c i • q i) = C.X.R 2 0 := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (hqMem i)
    · rw [← hqBasis.span, Submodule.span_le]; rintro _ ⟨i, rfl⟩
      have h1 : q i = (c i)⁻¹ • (c i • q i) := by rw [smul_smul, inv_mul_cancel₀ (hc0 i), one_smul]
      rw [SetLike.mem_coe, h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hr : finrank Ω (C.X.R 2 0) = r := by
    rw [← hSpanEq, finrank_span_eq_card hon.linear_independent2, Fintype.card_fin]
  subst hr
  obtain ⟨r'', f, hfProp, hSpanEq18⟩ := hBChain.1 b
  have hrEqFinrank : r'' = finrank Ω (C.X.R 2 0) := by
    rw [← hfProp, finrank_span_eq_card hSpanEq18.linear_independent2, Fintype.card_fin]
  subst hrEqFinrank
  set e := fun i => c i • q i with he
  set k := fun i => if size2 (b.1 (c i)) = 0 then (1 : Ω) else w with hk
  have hkNeZero : ∀ i, k i ≠ 0 := fun i => by
    simp only [hk]; split_ifs; exacts [one_ne_zero, hw0]
  have hkMem : ∀ i, k i ∈ C.N.1 := fun i => by
    simp only [hk]; split_ifs; exacts [C.N.1.one_mem, hwMemN]
  set d := fun i => k i * (c i)⁻¹ with hd
  have hdNeZero : ∀ i, d i ≠ 0 := fun i => mul_ne_zero (hkNeZero i) (inv_ne_zero (hc0 i))
  set q' := fun i => d i • e i with hq'
  have hqEq : ∀ i, q' i = k i • q i := fun i => by
    show (k i * (c i)⁻¹) • (c i • q i) = k i • q i
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one]
  have heMemSpan : ∀ i, e i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hqMemSpanE : ∀ i, q' i ∈ Submodule.span Ω (Set.range e) := fun i => Submodule.smul_mem _ _ (heMemSpan i)
  have hqPrimeMem : ∀ i, q' i ∈ C.X.R 2 0 := fun i => hSpanEq ▸ hqMemSpanE i
  have hqMemSpanF : ∀ i, q' i ∈ Submodule.span Ω (Set.range f) := fun i => by rw [hfProp]; exact hqPrimeMem i
  have hbc : ∀ i, b.1 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hc0 i)
  have hbdNeZero : ∀ i, b.1 (d i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hdNeZero i)
  have hDimD : ∀ i, size2 (b.1 (d i)) = (if size2 (b.1 (c i)) = 0 then 0 else b.positiveOrderInf C.N) - size2 (b.1 (c i)) := by
    intro i
    have hbkNeZero : b.1 (k i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hkNeZero i)
    show size2 (b.1 (k i * (c i)⁻¹)) = _
    rw [map_mul, map_inv₀, neg_log_mul hbkNeZero (inv_ne_zero (hbc i)), neg_log_inv]
    simp only [hk]
    split_ifs
    · rw [map_one, neg_log_one]; ring
    · rw [hwSpec]; ring
  have hDimNonneg2 : ∀ i, 0 ≤ size2 (b.1 (d i)) := fun i => by
    rw [hDimD]; have h1 := hqBasis.size i
    split_ifs with h
    · rw [h]; simp
    · linarith [h1.2]
  have hbdLeOne : ∀ i, b.1 (d i) ≤ 1 := fun i => by
    have h := hDimNonneg2 i
    simp only [size2, neg_nonneg] at h
    exact_mod_cast (Real.log_nonpos_iff (by positivity)).1 h
  have hHatLeOne : ∀ i, C.hat 2 b (q' i) ≤ 1 := by
    intro i
    have hA' : q' i ∈ {q | q ∈ C.X.R 2 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν 2 b q ≤ 1} := by
      refine ⟨hqPrimeMem i, fun γ => ?_, ?_⟩
      · have hfix : γ (k i) = k i := γ.commutes ⟨k i, hkMem i⟩
        rw [hqEq, Algebra.smul_def, map_mul, C.hFixed66, hfix, hqBasis.inv γ i]
      · rw [show q' i = d i • e i from rfl, hon.smul (d i) (heMemSpan i), hon.apply i, mul_one]
        exact hbdLeOne i
    unfold WeightedCopyFamily.hat spanGauge
    exact csInf_le (OrderBot.bddBelow _) ⟨1, fun _ => 1, fun _ => q' i, fun _ => hA', fun _ => by simp,
      by simp⟩
  choose A hA2 using fun i =>
    IsOrthonormal2.mem_span_of (e := e) (base_proof (C.X.R 2 0) i) (by rw [hSpanEq]; exact basis_vector_mem _ i)
  set M : Matrix (Fin (finrank Ω (C.X.R 2 0))) (Fin (finrank Ω (C.X.R 2 0))) Ω :=
    fun i j => A i j * (d j)⁻¹ with hMDef
  have hbase : base_proof (C.X.R 2 0) = fun i => ∑ j, M i j • q' j := by
    funext i
    rw [hA2 i]
    refine Finset.sum_congr rfl fun j _ => ?_
    show A i j • e j = (A i j * (d j)⁻¹) • (d j • e j)
    rw [smul_smul (A i j * (d j)⁻¹), mul_assoc, inv_mul_cancel₀ (hdNeZero j), mul_one]
  have hVolEq : determinantNorm Ω (C.ν 2 b) q' = ∏ i, b.1 (d i) := by
    have h1 : q' = fun i => ∑ j, Matrix.diagonal d i j • e j := by
      funext i
      show d i • e i = _
      simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [h1, hN.change2 _ _ e _ hon, Matrix.det_diagonal, map_prod]
  have hpos : 0 < determinantNorm Ω (C.ν 2 b) q' := by
    rw [hVolEq]; exact Finset.prod_pos fun i _ => pos_iff_ne_zero.2 (hbdNeZero i)
  have hmono := VolumeBounds.volume_mono (C.ν 2 b) (C.hat 2 b) q' (C.X.R 2 0) hqPrimeMem fun v hvMem => (hle b v hvMem).1
  have hVolPos : 0 < determinantNorm Ω (C.hat 2 b) q' := lt_of_lt_of_le hpos hmono
  have hVolLeOne : determinantNorm Ω (C.hat 2 b) q' ≤ 1 := VolumeBounds.volume_le_one_of_norm_le_one _ q' hHatLeOne
  have hcard : (0 : ℝ) ≤ ((univ.filter fun j => size2 (b.1 (c j)) ≠ 0).card : ℝ) * b.positiveOrderInf C.N :=
    mul_nonneg (Nat.cast_nonneg _) hu.le
  unfold drop
  rw [hbase, VolumeBounds.volume_matrix_smul hN (C.ν 2 b) e q' hon hqMemSpanE M, VolumeBounds.volume_matrix_smul hN (C.hat 2 b) f q' hSpanEq18 hqMemSpanF M]
  by_cases hM : b.1 M.det = 0
  · rw [hM, zero_mul, zero_mul, sub_self]; exact hcard
  rw [neg_log_mul hM hpos.ne', neg_log_mul hM hVolPos.ne']
  have h1 : 0 ≤ size2 (determinantNorm Ω (C.hat 2 b) q') := by
    have := neg_log_le_of_le hVolPos hVolLeOne; rwa [neg_log_one] at this
  have h2 : size2 (determinantNorm Ω (C.ν 2 b) q') ≤ ((univ.filter fun j => size2 (b.1 (c j)) ≠ 0).card : ℝ) * b.positiveOrderInf C.N := by
    rw [hVolEq, dim_prod2 _ _ fun i _ => hbdNeZero i]
    calc ∑ i, size2 (b.1 (d i)) ≤ ∑ i, (if size2 (b.1 (c i)) = 0 then 0 else b.positiveOrderInf C.N) :=
          Finset.sum_le_sum fun i _ => by rw [hDimD]; linarith [(hqBasis.size i).1]
      _ = ∑ i ∈ univ.filter fun j => size2 (b.1 (c j)) ≠ 0, b.positiveOrderInf C.N := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : size2 (b.1 (c i)) = 0 <;> simp [h]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  linarith

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
