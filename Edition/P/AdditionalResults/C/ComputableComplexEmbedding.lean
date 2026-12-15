/- Reading edition
Under computable arithmetic on the algebraic closure of ℚ, constructs a computable
sequence of Gaussian rational approximations converging to some embedding into ℂ, yielding
a computable complex embedding.
-/

import P.AdditionalResults.C.CertifiedRootApproximation

namespace Computable2

open Complex Computable2.tailComplementSum Computable2.ComputableAlg Filter Topology

noncomputable def gaussToComplex2 (t : (ℤ × ℤ) × ℕ) : ℂ := (t.1.1 + t.1.2 * I) / (t.2 + 1)

theorem computable_gaussToComplex : KernelTestBounds gaussToComplex2 := ⟨Prod.fst, Computable.fst, fun a n => by simp [gaussToComplex2]⟩

theorem exists_gauss_near (w : ℂ) (m : ℕ) : ∃ t, ‖gaussToComplex2 t - w‖ ≤ 2 / (m + 1) := by
  refine ⟨((⌊w.re * (m + 1)⌋, ⌊w.im * (m + 1)⌋), m), ?_⟩
  have h0 : (0 : ℝ) < m + 1 := by positivity
  have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast h0.ne'
  have h2 : gaussToComplex2 ((⌊w.re * (m + 1)⌋, ⌊w.im * (m + 1)⌋), m) - w =
      (((⌊w.re * (m + 1)⌋ - w.re * (m + 1) : ℝ) : ℂ) +
        ((⌊w.im * (m + 1)⌋ - w.im * (m + 1) : ℝ) : ℂ) * I) / ((m + 1 : ℝ) : ℂ) := by
    conv_lhs => rw [← re_add_im w]
    simp only [gaussToComplex2, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    push_cast
    field_simp
    ring
  have h3 : ∀ x : ℝ, ‖((⌊x⌋ - x : ℝ) : ℂ)‖ ≤ 1 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  rw [h2, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) h0.le
  rw [norm_mul, norm_I]
  linarith [h3 (w.re * (m + 1)), h3 (w.im * (m + 1))]

variable [Primcodable AlgNumbers]

noncomputable def decodeAlgebraic (j : ℕ) : AlgNumbers := (Encodable.decode j).getD 0

@[fun_prop] theorem computable_decodeAlgebraic {A : Type} [Primcodable A] {j : A → ℕ} (h : Computable j) :
    Computable fun a => decodeAlgebraic (j a) :=
  (Computable.option_getD Computable.decode (Computable.const _)).comp h

def isConjugateApprox (d : ℕ → ℕ) (k : ℕ) (r : List ((ℤ × ℤ) × ℕ)) : Prop :=
  ∀ l ∈ listsOfLength (List.range (d k + 1)) k,
    isRootApprox ((List.range k).map fun j => (l.getD j 0 : AlgNumbers) * decodeAlgebraic j).sum
      (∑ j ∈ Finset.range k, (l.getD j 0 : ℂ) * gaussToComplex2 (r.getD j ((0, 0), 0))) (k + 1)

theorem isConjugateApprox.withTensor [ComputableArith] {d : ℕ → ℕ} (hd : Computable d) :
    REPred fun x : ℕ × List ((ℤ × ℤ) × ℕ) => isConjugateApprox d x.1 x.2 :=
  ComputableAlg.re_pred_forall_mem_list (p := fun y : (ℕ × List ((ℤ × ℤ) × ℕ)) × List ℕ =>
    isRootApprox ((List.range y.1.1).map fun j => (y.2.getD j 0 : AlgNumbers) * decodeAlgebraic j).sum
      (∑ j ∈ Finset.range y.1.1, (y.2.getD j 0 : ℂ) * gaussToComplex2 (y.1.2.getD j ((0, 0), 0))) (y.1.1 + 1))
    (isRootApprox.withTensor (by fun_prop) (KernelTestBounds.sum_range2
      (s := fun y : ((ℕ × List ((ℤ × ℤ) × ℕ)) × List ℕ) × ℕ =>
        (y.1.2.getD y.2 0 : ℂ) * gaussToComplex2 (y.1.1.2.getD y.2 ((0, 0), 0)))
      ((KernelTestBounds.exists_aux_bound_of_ack_estimates (by fun_prop)).mul (computable_gaussToComplex.comp (by fun_prop))) (by fun_prop)) (by fun_prop))
    (by fun_prop)

theorem isConjugateApprox.controlled_approx_of_same_point (d : ℕ → ℕ) (e : AlgNumbers →+* ℂ) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ r, isConjugateApprox d k r ∧ ∀ j < k, ‖gaussToComplex2 (r.getD j ((0, 0), 0)) - e (decodeAlgebraic j)‖ < η := by
  choose a ha using exists_gauss_near
  let r : ℕ → List ((ℤ × ℤ) × ℕ) := fun m => (List.range k).map fun j => a (e (decodeAlgebraic j)) m
  have h1 : ∀ j < k, Tendsto (fun m => gaussToComplex2 ((r m).getD j ((0, 0), 0))) atTop (𝓝 (e (decodeAlgebraic j))) := by
    intro j hj
    have : ∀ m, (r m).getD j ((0, 0), 0) = a (e (decodeAlgebraic j)) m := fun m => by simp [r, hj]
    simp only [this]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ha _ m) ?_
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have h2 : ∀ᶠ m in atTop, isConjugateApprox d k (r m) := by
    refine (eventually_all_finite (List.finite_toSet _)).2 fun l _ => ?_
    refine Tendsto.eventually (p := fun ρ => isRootApprox _ ρ (k + 1)) ?_ (isRootApprox.controlled_approx_of_same_point e _ (k + 1))
    rw [list_sum_range_eq_finset_sum, map_sum]
    refine tendsto_finsetSum _ fun j hj => ?_
    simpa using (h1 j (Finset.mem_range.1 hj)).const_mul (l.getD j 0 : ℂ)
  have h3 : ∀ᶠ m in atTop, ∀ j ∈ Finset.range k,
      ‖gaussToComplex2 ((r m).getD j ((0, 0), 0)) - e (decodeAlgebraic j)‖ < η :=
    (eventually_all_finset _).2 fun j hj =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (h1 j (Finset.mem_range.1 hj))).eventually
        (gt_mem_nhds hη)
  obtain ⟨m, h4, h5⟩ := (h2.and h3).exists
  exact ⟨r m, h4, fun j hj => h5 j (Finset.mem_range.2 hj)⟩

theorem isConjugateApprox.sound {L : ℕ → List (List AlgNumbers)}
    (hL : ∀ k target7, target7 ∈ L k ↔ ∃ g : RingAut AlgNumbers, ((List.range k).map decodeAlgebraic).map g = target7) {k : ℕ}
    {r : List ((ℤ × ℤ) × ℕ)} (h : isConjugateApprox (fun k => (L k).length) k r) :
    ∃ e : AlgNumbers →+* ℂ, ∀ j < k, ‖e (decodeAlgebraic j) - gaussToComplex2 (r.getD j ((0, 0), 0))‖ < 1 / 2 ^ k := by
  obtain ⟨e⟩ := nonempty_complex_embedding3
  obtain ⟨t, ht, h1⟩ := exists_small_of_integer_combos (k := k) (L k) (ε := 1 / 2 ^ k)
    (fun t j => e (t.getD j 0) - gaussToComplex2 (r.getD j ((0, 0), 0))) fun l => by
      obtain ⟨e', hEq⟩ := (h (List.ofFn fun j => (l j : ℕ)) (mem_listsOfLength_iff.2 ⟨by simp, fun a ha => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 ha
        exact List.mem_range.2 (l j).2⟩)).sound
      obtain ⟨σ, hσ⟩ := embeddings_differ_by_aut e e'
      refine ⟨_, (hL k _).2 ⟨σ, rfl⟩, ?_⟩
      rw [list_sum_range_eq_finset_sum, map_sum, ← Finset.sum_sub_distrib, Finset.sum_range] at hEq
      refine lt_of_eq_of_lt (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
        (hEq.trans_eq (by ring))
      simp [hσ, mul_sub]
  obtain ⟨σ, rfl⟩ := (hL k t).1 ht
  refine ⟨e.comp (σ : AlgNumbers →+* AlgNumbers), fun j hj => ?_⟩
  simpa [hj] using h1 ⟨j, hj⟩

local notation "weightedPairListWithIndex" => List ((ℤ × ℤ) × ℕ) × ℕ

set_option maxHeartbeats 1600000 in
theorem exists_computable_cauchy_approx [ComputableArith] : ∃ r : ℕ → List ((ℤ × ℤ) × ℕ), Computable r ∧ ∀ k,
    (∃ e : AlgNumbers →+* ℂ, ∀ j < k + 1,
      ‖e (decodeAlgebraic j) - gaussToComplex2 ((r (k + 1)).getD j ((0, 0), 0))‖ < 1 / 2 ^ (k + 1)) ∧
    ∀ j < k + 1, ‖gaussToComplex2 ((r (k + 2)).getD j ((0, 0), 0)) - gaussToComplex2 ((r (k + 1)).getD j ((0, 0), 0))‖ <
      1 / 2 ^ k := by
  obtain ⟨J, hJComp, hJSpec⟩ := GaloisConjugacy.exists_computable_fixing_conjugates listConjugacy_decidable
  let L : ℕ → List (List AlgNumbers) := fun k => J ([], (List.range k).map decodeAlgebraic)
  have hL : ∀ k target7, target7 ∈ L k ↔ ∃ g : RingAut AlgNumbers, ((List.range k).map decodeAlgebraic).map g = target7 :=
    fun k target7 => by simp only [L, hJSpec]; simp
  have hd : Computable fun k => (L k).length := by simp only [L]; fun_prop
  obtain ⟨P, p1, -, p2⟩ := rePred_exists_monotone_stages (isConjugateApprox.withTensor hd)
  have c1 : REPred fun y : ((ℕ × (weightedPairListWithIndex)) × (weightedPairListWithIndex)) × ℕ =>
      ‖gaussToComplex2 (y.1.2.1.getD y.2 ((0, 0), 0)) - gaussToComplex2 (y.1.1.2.1.getD y.2 ((0, 0), 0))‖ <
        ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1.1‖ :=
    ((computable_gaussToComplex.comp (by fun_prop)).sub2 (computable_gaussToComplex.comp (by fun_prop))).rePred_norm_lt
      ((KernelTestBounds.exists_aux_bound_of_ack_estimates (Computable.const 2)).mul (computable_inv_two_pow (by fun_prop)))
  have c2 : ∀ k : ℕ, ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ k‖ = 1 / 2 ^ k + 1 / 2 ^ k := fun k => by
    rw [← two_mul]; simp
  have hStepPred : ComputablePred fun y : (ℕ × (weightedPairListWithIndex)) × (weightedPairListWithIndex) => P ((y.1.1 + 1, y.2.1), y.2.2) :=
    pred_comp p1 (g := fun y : (ℕ × (weightedPairListWithIndex)) × (weightedPairListWithIndex) => ((y.1.1 + 1, y.2.1), y.2.2)) (by fun_prop)
  have hPrevPred : ComputablePred fun y : (ℕ × (weightedPairListWithIndex)) × (weightedPairListWithIndex) => P ((y.1.1, y.1.2.1), y.1.2.2) :=
    pred_comp p1 (g := fun y : (ℕ × (weightedPairListWithIndex)) × (weightedPairListWithIndex) => ((y.1.1, y.1.2.1), y.1.2.2)) (by fun_prop)
  have hRangeComp : Computable fun y : (ℕ × (weightedPairListWithIndex)) × (weightedPairListWithIndex) => List.range y.1.1 := by fun_prop
  have hAllRE : REPred fun y : (ℕ × (weightedPairListWithIndex)) × (weightedPairListWithIndex) => ∀ j ∈ List.range y.1.1,
      ‖gaussToComplex2 (y.2.1.getD j ((0, 0), 0)) - gaussToComplex2 (y.1.2.1.getD j ((0, 0), 0))‖ <
        ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1‖ := ComputableAlg.re_pred_forall_mem_list c1 hRangeComp
  obtain ⟨F, f1, f2⟩ := rePred_exists_computable_choice (r := fun y : (ℕ × (weightedPairListWithIndex)) × (weightedPairListWithIndex) => P ((y.1.1 + 1, y.2.1), y.2.2) ∧
      (¬ P ((y.1.1, y.1.2.1), y.1.2.2) ∨ ∀ j ∈ List.range y.1.1,
        ‖gaussToComplex2 (y.2.1.getD j ((0, 0), 0)) - gaussToComplex2 (y.1.2.1.getD j ((0, 0), 0))‖ <
          ‖((2 : ℕ) : ℂ) * (2 : ℂ)⁻¹ ^ y.1.1‖))
    (ComputableAlg.rePred_and hStepPred.to_re (ComputableAlg.rePred_or hPrevPred.not.to_re hAllRE)) fun y => by
      by_cases hy : P ((y.1, y.2.1), y.2.2)
      · obtain ⟨e, he⟩ := isConjugateApprox.sound hL ((p2 _).2 ⟨_, hy⟩)
        obtain ⟨r, r1, r2⟩ := isConjugateApprox.controlled_approx_of_same_point (fun k => (L k).length) e (y.1 + 1)
          (η := 1 / 2 ^ y.1) (by positivity)
        obtain ⟨n, hn⟩ := (p2 (y.1 + 1, r)).1 r1
        refine ⟨(r, n), hn, .inr fun j hj => ?_⟩
        have : j < y.1 := List.mem_range.1 hj
        rw [c2]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (e (decodeAlgebraic j)) _).trans_lt
          (add_lt_add (r2 j (by omega)) (he j this))
      · obtain ⟨e⟩ := nonempty_complex_embedding3
        obtain ⟨r, r1, -⟩ := isConjugateApprox.controlled_approx_of_same_point (fun k => (L k).length) e (y.1 + 1) one_pos
        obtain ⟨n, hn⟩ := (p2 (y.1 + 1, r)).1 r1
        exact ⟨(r, n), hn, .inl hy⟩
  obtain ⟨s, hs, s1⟩ : ∃ s : ℕ → weightedPairListWithIndex, Computable s ∧ ∀ n, s (n + 1) = F (n, s n) :=
    ⟨fun z => (List.range z).foldl (fun x n => F (n, x)) ([], 0),
      by fun_prop, fun n => by simp [List.range_succ]⟩
  have s2 : ∀ k, P ((k + 1, (s (k + 1)).1), (s (k + 1)).2) := fun k => by
    rw [s1]; exact (f2 (k, s k)).1
  refine ⟨fun k => (s k).1, by fun_prop, fun k => ⟨isConjugateApprox.sound hL ((p2 _).2 ⟨_, s2 k⟩), fun j hj => ?_⟩⟩
  have := (f2 (k + 1, s (k + 1))).2.resolve_left (not_not.2 (s2 k)) j (List.mem_range.2 hj)
  rw [c2, ← s1] at this
  exact this.trans_eq (by ring)

theorem exists_computable_embedding2 [ComputableArith] : ∃ e : AlgNumbers →+* ℂ, KernelTestBounds e := by
  obtain ⟨r, hr, h⟩ := exists_computable_cauchy_approx
  choose w hw using fun k => (h k).1
  obtain ⟨e, he⟩ := PadicFormulaComputability.exists_ringHom_eventually_eq (hyperfilter ℕ) (fun k z => w k z) (by simp) (by simp) (by simp)
  have h1 : ∀ m j, j < m + 1 → ∀ k, m ≤ k →
      ‖gaussToComplex2 ((r (k + 1)).getD j ((0, 0), 0)) - gaussToComplex2 ((r (m + 1)).getD j ((0, 0), 0))‖ ≤
        2 / 2 ^ m - 2 / 2 ^ k := by
    intro m j hj k hk
    induction hk with
    | refl => simp
    | @step k hk ih =>
      have := (h k).2 j (by have : m ≤ k := hk; omega)
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add this.le ih).trans_eq ?_)
      rw [Nat.succ_eq_add_one]
      ring
  refine ⟨e, fun x => (r (Encodable.encode x.1 + x.2 + 1 + 1)).getD (Encodable.encode x.1) ((0, 0), 0),
    by fun_prop, fun z n => ?_⟩
  obtain ⟨k, hkGood, hkLarge⟩ := ((he z).and (Nat.hyperfilter_le_atTop
    (eventually_ge_atTop (Encodable.encode z + n + 1)))).exists
  have a1 := hw k (Encodable.encode z) (by omega)
  have a2 := h1 (Encodable.encode z + n + 1) (Encodable.encode z) (by omega) k hkLarge
  have a3 : decodeAlgebraic (Encodable.encode z) = z := by simp [decodeAlgebraic]
  rw [a3, hkGood] at a1
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add a1.le a2).trans ?_)
  have hTwoBound : (2 : ℝ) / 2 ^ (Encodable.encode z + n + 1) ≤ 1 / 2 ^ n := by
    rw [pow_succ, mul_comm, ← div_div, div_self two_ne_zero]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hHalfBound : (1 : ℝ) / 2 ^ (k + 1) ≤ 2 / 2 ^ k := by
    have : (1 : ℝ) / 2 ^ (k + 1) = 2 / 2 ^ k / 4 := by ring
    have : (0 : ℝ) < 2 / 2 ^ k := by positivity
    linarith
  linarith

end Computable2
