/- Reading edition
Studies twisted adelic norms and successive minima, showing monotonicity of minima and,
from an integral covering radius, producing a reduced basis whose coordinates are bounded
by minima up to an explicit constant.
-/

import P.ExplicitBounds.I.IntegralSpansAndLocalElimination
import P.ExplicitBounds.E.ExplicitSubspaceConstants
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open _root_.NumberField Matrix ReducedBasis

namespace ReducedBasis

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem scaled_coord_le_twistedNorm (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K)
    (w : InfinitePlace K) (i : Fin n) :
    Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) ≤ weightedInfiniteNorm A b z :=
  le_ciSup_of_le (Finite.bddAbove_range _) w
    (le_ciSup (f := fun i => Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)) (Finite.bddAbove_range _) i)

theorem twistedNorm_nonneg (A : LocalFormMatrices K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) :
    0 ≤ weightedInfiniteNorm A b z :=
  Real.iSup_nonneg fun w => Real.iSup_nonneg fun i =>
    mul_nonneg (Real.exp_pos _).le (by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)

theorem successive_minima_monotone {A : LocalFormMatrices K n} {a : FinitePlace K → Fin n → ℕ}
    {b : InfinitePlace K → Fin n → ℝ} {x : Fin n → Fin n → K} {lam : Fin n → ℝ}
    (hx : IsSuccessiveMinimaFamily A a b x lam) {l l' : Fin n} (h : l ≤ l') : lam l ≤ lam l' := by
  rcases h.lt_or_eq with h | rfl
  · have hnot : x l' ∉ spanFirstVectors x l.val :=
      hx.1.notMem_span_image (s := {i | i.val < l.val}) fun (h' : l'.val < l.val) => by
        have : l.val < l'.val := h
        omega
    rw [(hx.2 l').2.1]
    exact (hx.2 l).2.2 (x l') (hx.2 l').1 hnot
  · exact le_rfl

theorem exists_reduced_basis_near_minima (A : LocalFormMatrices K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ)
    (hx : IsSuccessiveMinimaFamily A a b x lam) (π : InfinitePlace K → Equiv.Perm (Fin n))
    (hπ : ∀ w, PermutedCoordinateBound (weightedEmbeddingMatrix A b w) (fun l => embedVector2 w (x l)) (π w))
    (hA : ∀ w, IsUnit (A.inf w)) (E : ℝ) (hE : 0 ≤ E)
    (hcov : ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ c : K, IsIntegral ℤ c ∧ ∀ w, ‖ξ w - w.embedding c‖ ≤ E) :
    ∃ g : Fin n → Fin n → K, ∀ l, g l ∈ locallyAdmissibleVectors A a ∧ g l - x l ∈ integralPrefixSpan x l.val ∧
      ∀ w i, ‖(weightedEmbeddingMatrix A b w *ᵥ embedVector2 w (g l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ n * min (lam i) (lam l) := by
  classical
  have hLamNonneg : ∀ l, 0 ≤ lam l := fun l => by rw [(hx.2 l).2.1]; exact twistedNorm_nonneg A b _
  have hMulVecNormLeLam : ∀ w r l, ‖(weightedEmbeddingMatrix A b w *ᵥ embedVector2 w (x l)) r‖ ≤ lam l := fun w r l => by
    rw [norm_weighted_mul_vec_apply, (hx.2 l).2.1]; exact scaled_coord_le_twistedNorm A b _ w r
  have hc0 : (0 : ℝ) ≤ 1 + 2 ^ n * n := by positivity
  have hOneLeNMulEAddOne : (1 : ℝ) ≤ n * E + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hE
    linarith
  have main : ∀ j, j ≤ n → ∃ G : Fin n → Fin n → K, ∀ l : Fin n, l.val < j →
      G l ∈ locallyAdmissibleVectors A a ∧ G l - x l ∈ integralPrefixSpan x l.val ∧
      ∀ w i, ‖(weightedEmbeddingMatrix A b w *ᵥ embedVector2 w (G l)) (π w i)‖ ≤
        (1 + 2 ^ n * n) * (n * E + 1) ^ j * min (lam i) (lam l) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨x, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj1
      obtain ⟨G, hG⟩ := ih (by omega)
      set J : Fin n := ⟨j, by omega⟩
      have hExistsTau : ∀ w, ∃ τ : Fin n → ℂ, (∀ l : Fin n, j ≤ l.val → τ l = 0) ∧
          (∀ i : Fin n, i.val < j → (weightedEmbeddingMatrix A b w *ᵥ
            (embedVector2 w (x J) + ∑ l, τ l • embedVector2 w (G l))) (π w i) = 0) ∧
          ∀ i, ‖(weightedEmbeddingMatrix A b w *ᵥ (embedVector2 w (x J) + ∑ l, τ l • embedVector2 w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * lam J := by
        intro w
        obtain ⟨u, hu, huJacobian, huBound⟩ := exists_bounded_triangular_correction (scaled_matrix_isUnit A b w (hA w))
          (linearIndependent_embedVector hx.1 w) (hπ w) J (hLamNonneg J) (fun r => hMulVecNormLeLam w r J)
        obtain ⟨Y, hY⟩ : ∃ Y : Fin n → Fin n → ℂ, ∀ l,
            Y l = if l.val < j then embedVector2 w (G l) else embedVector2 w (x l) := ⟨_, fun _ => rfl⟩
        have hDiffMemSpan : ∀ l : Fin n,
            Y l - embedVector2 w (x l) ∈ complexPrefixSpan (fun l => embedVector2 w (x l)) l.val := by
          intro l
          by_cases hl : l.val < j
          · rw [hY l, if_pos hl]
            obtain ⟨t, -, htZeroOn, ht⟩ := (hG l hl).2.1
            rw [← embedVector_sub, ht, embedVector_sum_smul]
            exact sum_smul_mem_complexPrefixSpan _ _ fun i hi => by rw [htZeroOn i hi, map_zero]
          · rw [hY l, if_neg hl, sub_self]; exact Submodule.zero_mem _
        obtain ⟨τ, hTauSupport, hτ⟩ :=
          exists_coeffs_of_mem_complexPrefixSpan (prefixSpan_le_of_triangular_change _ Y hDiffMemSpan j hu)
        have hTauSumEq : ∑ l, τ l • Y l = ∑ l, τ l • embedVector2 w (G l) :=
          Finset.sum_congr rfl fun l _ => by
            by_cases hl : l.val < j
            · rw [hY l, if_pos hl]
            · rw [hTauSupport l (not_lt.mp hl), zero_smul, zero_smul]
        refine ⟨τ, hTauSupport, ?_, ?_⟩
        · rw [← hTauSumEq, ← hτ]; exact huJacobian
        · rw [← hTauSumEq, ← hτ]; exact huBound
      choose τ hTauSupport hCoordZero hCoordBound using hExistsTau
      obtain ⟨ξ, hξ⟩ : ∃ ξ : Fin n → InfinitePlace K → ℂ, ∀ l w,
          ξ l w = if w.IsReal then ((τ w l).re : ℂ) else τ w l := ⟨_, fun _ _ => rfl⟩
      have hXiImZero : ∀ l w, w.IsReal → (ξ l w).im = 0 := fun l w hw => by
        rw [hξ, if_pos hw, Complex.ofReal_im]
      choose s hsint hApproxBound using fun l => hcov (ξ l) (hXiImZero l)
      obtain ⟨s', hs'⟩ : ∃ s' : Fin n → K, ∀ l, s' l = if l.val < j then s l else 0 :=
        ⟨_, fun _ => rfl⟩
      have hSPrimeIntegral : ∀ l, IsIntegral ℤ (s' l) := fun l => by
        rw [hs' l]; split_ifs
        · exact hsint l
        · exact isIntegral_zero
      have hSPrimeZero : ∀ l : Fin n, j ≤ l.val → s' l = 0 := fun l hl => by
        rw [hs' l, if_neg (not_lt.mpr hl)]
      have hEmbeddingErrorLe : ∀ l w, ‖w.embedding (s' l) - ξ l w‖ ≤ E := fun l w => by
        by_cases hl : l.val < j
        · rw [hs' l, if_pos hl, norm_sub_rev]; exact hApproxBound l w
        · have hXiZero : ξ l w = 0 := by
            rw [hξ, hTauSupport w l (not_lt.mp hl)]; simp
          rw [hSPrimeZero l (not_lt.mp hl), hXiZero, map_zero, sub_zero, norm_zero]; exact hE
      have hGMemSpan : ∀ l : Fin n, l.val < j → G l ∈ integralPrefixSpan x j := fun l hl => by
        have h1 := integralPrefixSpan_mono (show l.val + 1 ≤ j by omega) (self_mem_integralPrefixSpan_succ x l)
        have h2 := integralPrefixSpan_mono (show l.val ≤ j by omega) (hG l hl).2.1
        simpa using add_mem_integralPrefixSpan h1 h2
      set g := x J + ∑ l, s' l • G l with hg
      have hgMem : g ∈ locallyAdmissibleVectors A a := by
        refine add_mem_localShiftPoint (hx.2 J).1 (sum_mem_localShiftPoint _ _ fun l _ => ?_)
        by_cases hl : l.val < j
        · exact smul_mem_localShiftPoint (hSPrimeIntegral l) (hG l hl).1
        · rw [hSPrimeZero l (not_lt.mp hl), zero_smul]; exact zero_mem_localShiftPoint A a
      have hgSubMemSpan : g - x J ∈ integralPrefixSpan x j := by
        rw [hg, add_sub_cancel_left]
        refine sum_mem_integralPrefixSpan _ _ fun l _ => ?_
        by_cases hl : l.val < j
        · exact smul_mem_integralPrefixSpan (hSPrimeIntegral l) (hGMemSpan l hl)
        · rw [hSPrimeZero l (not_lt.mp hl), zero_smul]; exact zero_mem_integralPrefixSpan x j
      have hgMulVecNormLe : ∀ w i, ‖(weightedEmbeddingMatrix A b w *ᵥ embedVector2 w g) (π w i)‖ ≤
          (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * min (lam i) (lam J) := by
        intro w i
        set M := weightedEmbeddingMatrix A b w
        set m := min (lam i) (lam J)
        have hm0 : 0 ≤ m := le_min (hLamNonneg i) (hLamNonneg J)
        obtain ⟨B, hBEq⟩ : ∃ B : ℝ, B = (1 + 2 ^ n * n) * (n * E + 1) ^ j := ⟨_, rfl⟩
        have hB0 : 0 ≤ B := by rw [hBEq]; positivity
        have hy : ‖(M *ᵥ (embedVector2 w (x J) + ∑ l, ξ l w • embedVector2 w (G l))) (π w i)‖ ≤
            (1 + 2 ^ n * n) * m := by
          have hle : ‖(M *ᵥ (embedVector2 w (x J) + ∑ l, ξ l w • embedVector2 w (G l))) (π w i)‖ ≤
              ‖(M *ᵥ (embedVector2 w (x J) + ∑ l, τ w l • embedVector2 w (G l))) (π w i)‖ := by
            by_cases hw : w.IsReal
            · simp only [hξ, if_pos hw]
              have hMulVecEstimate := mulVec_sum_real_parts (M := M) (Y := embedVector2 w (x J))
                (V := fun l => embedVector2 w (G l)) (τ w) (scaled_matrix_im_zero_of_isReal A b hw)
                (fun k => embedding_im_zero_of_isReal hw _) (fun l k => embedding_im_zero_of_isReal hw _) (π w i)
              beta_reduce at hMulVecEstimate
              rw [hMulVecEstimate, Complex.norm_real, Real.norm_eq_abs]
              exact Complex.abs_re_le_norm _
            · simp only [hξ, if_neg hw, le_refl]
          refine hle.trans ?_
          by_cases hi : i.val < j
          · rw [hCoordZero w i hi, norm_zero]; exact mul_nonneg hc0 hm0
          · have hJi : lam J ≤ lam i :=
              successive_minima_monotone hx (Fin.le_def.mpr (not_lt.mp hi : j ≤ i.val))
            rw [show m = lam J from min_eq_right hJi]
            exact hCoordBound w i
        have hsplit : embedVector2 w g = (embedVector2 w (x J) + ∑ l, ξ l w • embedVector2 w (G l)) +
            ∑ l, (w.embedding (s' l) - ξ l w) • embedVector2 w (G l) := by
          rw [hg, embedVector_add, embedVector_sum_smul]
          simp only [sub_smul, Finset.sum_sub_distrib]
          abel
        have hErrorTermNormLe : ∀ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ embedVector2 w (G l)) (π w i)‖ ≤
            E * (B * m) := by
          intro l
          rw [norm_mul]
          by_cases hl : l.val < j
          · refine mul_le_mul (hEmbeddingErrorLe l w) ((hG l hl).2.2 w i |>.trans ?_) (norm_nonneg _) hE
            rw [← hBEq]
            exact mul_le_mul_of_nonneg_left (min_le_min_left _
              (successive_minima_monotone hx (Fin.le_def.mpr (le_of_lt hl : l.val ≤ j)))) hB0
          · rw [hSPrimeZero l (not_lt.mp hl), map_zero, zero_sub, hξ, hTauSupport w l (not_lt.mp hl)]
            simp only [Complex.zero_re, Complex.ofReal_zero, ite_self, neg_zero, norm_zero,
              zero_mul]
            exact mul_nonneg hE (mul_nonneg hB0 hm0)
        rw [hsplit, mulVec_add, Pi.add_apply, mulVec_sum, Finset.sum_apply]
        simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        calc _ ≤ ‖(M *ᵥ (embedVector2 w (x J) + ∑ l, ξ l w • embedVector2 w (G l))) (π w i)‖ +
              ∑ l, ‖(w.embedding (s' l) - ξ l w) * (M *ᵥ embedVector2 w (G l)) (π w i)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          _ ≤ (1 + 2 ^ n * n) * m + ∑ _l : Fin n, E * (B * m) :=
            add_le_add hy (Finset.sum_le_sum fun l _ => hErrorTermNormLe l)
          _ = (1 + 2 ^ n * n) * m + n * E * (B * m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ B * m + n * E * (B * m) := by
            have : (1 + 2 ^ n * n) * m ≤ B * m := mul_le_mul_of_nonneg_right
              (by rw [hBEq]; exact le_mul_of_one_le_right hc0 (one_le_pow₀ hOneLeNMulEAddOne)) hm0
            linarith
          _ = (1 + 2 ^ n * n) * (n * E + 1) ^ (j + 1) * m := by rw [hBEq, pow_succ]; ring
      refine ⟨Function.update G J g, fun l hl => ?_⟩
      by_cases hlEq : l = J
      · subst hlEq
        rw [Function.update_self]
        exact ⟨hgMem, hgSubMemSpan, hgMulVecNormLe⟩
      · have hl' : l.val < j := by
          have : l.val ≠ j := fun h => hlEq (Fin.ext h)
          omega
        rw [Function.update_of_ne hlEq]
        refine ⟨(hG l hl').1, (hG l hl').2.1, fun w i => ((hG l hl').2.2 w i).trans ?_⟩
        refine mul_le_mul_of_nonneg_right ?_ (le_min (hLamNonneg i) (hLamNonneg l))
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeNMulEAddOne (Nat.le_succ j)) hc0
  obtain ⟨G, hG⟩ := main n le_rfl
  exact ⟨G, fun l => hG l l.isLt⟩

end ReducedBasis

namespace ReducedBasis

theorem one_le_abs_discr (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := Int.one_le_abs (NumberField.discr_ne_zero K)
  exact_mod_cast h

theorem covering_constant_le_exp (C : ℕ → ℕ) (n R d : ℕ) (K : Type) [Field K] [NumberField K]
    (h₁ : ℝ) (hh₁ : 0 ≤ h₁) :
    (1 + 2 ^ n * n : ℝ) * (n * Real.exp (C d * (1 + Real.log |(discr K : ℝ)|)) + 1) ^ n ≤
      Real.exp (reducedBasisConstant C n R d * heightDiscriminantBound K h₁) := by
  have hD : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (one_le_abs_discr K)
  have hs1 : 1 ≤ heightDiscriminantBound K h₁ := by unfold heightDiscriminantBound; linarith
  have hLogDiscrBound : 1 + Real.log |(discr K : ℝ)| ≤ heightDiscriminantBound K h₁ := by unfold heightDiscriminantBound; linarith
  obtain ⟨D, hDEq⟩ : ∃ D, D = Real.log |(discr K : ℝ)| := ⟨_, rfl⟩
  rw [← hDEq] at hD hLogDiscrBound ⊢
  obtain ⟨E, hEEq⟩ : ∃ E, E = Real.exp (C d * (1 + D)) := ⟨_, rfl⟩
  rw [← hEEq]
  have hOneLeE : 1 ≤ E := by rw [hEEq]; exact Real.one_le_exp (by positivity)
  have h1 : (1 + 2 ^ n * n : ℝ) ≤ Real.exp (2 ^ n * n) := by
    have := Real.add_one_le_exp ((2 : ℝ) ^ n * n); linarith
  have h2 : (n * E + 1 : ℝ) ≤ Real.exp (n + C d * (1 + D)) := by
    rw [Real.exp_add, ← hEEq]
    have hn : (n : ℝ) + 1 ≤ Real.exp n := Real.add_one_le_exp _
    calc (n * E + 1 : ℝ) ≤ (n + 1) * E := by nlinarith
      _ ≤ Real.exp n * E := mul_le_mul_of_nonneg_right hn (by linarith)
  have h3 : (n * E + 1 : ℝ) ^ n ≤ Real.exp (n * (n + C d * (1 + D))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h2 n
  calc _ ≤ Real.exp (2 ^ n * n) * Real.exp (n * (n + C d * (1 + D))) :=
        mul_le_mul h1 h3 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (2 ^ n * n + n * (n + C d * (1 + D))) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp only [reducedBasisConstant]
      push_cast
      have a1 : ((2 : ℝ) ^ n * n + n ^ 2) ≤ (2 ^ n * n + n ^ 2) * heightDiscriminantBound K h₁ :=
        le_mul_of_one_le_right (by positivity) hs1
      have a2 : (n * C d : ℝ) * (1 + D) ≤ (n * C d) * heightDiscriminantBound K h₁ :=
        mul_le_mul_of_nonneg_left hLogDiscrBound (by positivity)
      nlinarith [a1, a2]

end ReducedBasis

theorem reduced_basis_bound_of_covering {C : ℕ → ℕ} (hP : ExistsPermDominatingCoords) (hC :
    IntegerApproxAtInfinitePlaces C) :
    AlmostOrthogonalBasisExists (reducedBasisConstant C) := by
  intro n R d K _ _ hd L h₁ _ hh₁ T hTSpec hTAux hF a b x lam hx
  have hA : ∀ w, IsUnit ((LocalFormMatrices.ofLinearForms L T hTSpec hTAux).inf w) := fun w =>
    Matrix.linearIndependent_rows_iff_isUnit.mp (hF.1 w)
  choose π hπ using fun w =>
    hP n (weightedEmbeddingMatrix (LocalFormMatrices.ofLinearForms L T hTSpec hTAux) b w) (fun l => embedVector2 w (x l))
  obtain ⟨g, hg⟩ := exists_reduced_basis_near_minima (LocalFormMatrices.ofLinearForms L T hTSpec hTAux) a b x lam hx π hπ hA _
    (Real.exp_pos _).le (hC d K hd)
  refine ⟨g, π, fun j => (hg j).1, fun j => ?_, fun w i j => ?_⟩
  · obtain ⟨t, ht, htZeroOn, htEq⟩ := (hg j).2.1
    exact ⟨t, ht, fun i hi => htZeroOn i (Fin.le_def.mp hi), by rw [← htEq]; abel⟩
  · rw [← norm_weighted_mul_vec_apply]
    refine ((hg j).2.2 w i).trans (mul_le_mul_of_nonneg_right ?_ (le_min ?_ ?_))
    · exact covering_constant_le_exp C n R d K h₁ hh₁
    · rw [(hx.2 i).2.1]; exact twistedNorm_nonneg _ _ _
    · rw [(hx.2 j).2.1]; exact twistedNorm_nonneg _ _ _

end ArithBounds.SubspaceTheorem2
