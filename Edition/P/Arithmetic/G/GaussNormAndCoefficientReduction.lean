/- Reading edition
Establishes the Gauss norm on polynomials as a multiplicative ultrametric function and
develops coefficientwise reduction to the residue field, compatible with sums, products
and determinants.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Norm

variable {Ω : Type} [Field Ω] (b : Valuation Ω ℝ≥0)

private lemma coeff_le_gauss (p : Polynomial Ω) (k : ℕ) : b (p.coeff k) ≤ gaussNorm2 b p := by
  by_cases hk : k ∈ p.support
  · exact Finset.le_sup (f := fun k => b (p.coeff k)) hk
  · rw [notMem_support_iff.mp hk, map_zero]
    exact zero_le

private lemma gauss_le_iff (p : Polynomial Ω) (s : ℝ≥0) : gaussNorm2 b p ≤ s ↔ ∀ k, b (p.coeff k) ≤ s :=
  ⟨fun h k => (coeff_le_gauss b p k).trans h, fun h => Finset.sup_le fun k _ => h k⟩

private lemma exists_coeff_eq_gauss (p : Polynomial Ω) : ∃ k, gaussNorm2 b p = b (p.coeff k) := by
  rcases p.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, ?_⟩
    simp [gaussNorm2, support_eq_empty.mp h]
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ h (fun k => b (p.coeff k))
    exact ⟨k, hk⟩

private lemma gauss_eq_zero_iff (p : Polynomial Ω) : gaussNorm2 b p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext k
    rw [coeff_zero]
    exact b.zero_iff.mp (le_antisymm ((gauss_le_iff b p 0).mp h.le k) (zero_le))
  · rintro rfl
    simp [gaussNorm2]

private lemma gauss_add_le (p q : Polynomial Ω) : gaussNorm2 b (p + q) ≤ max (gaussNorm2 b p) (gaussNorm2 b q) :=
  (gauss_le_iff b _ _).mpr fun k => by
    rw [coeff_add]
    exact (b.map_add _ _).trans (max_le_max (coeff_le_gauss b p k) (coeff_le_gauss b q k))

private lemma gauss_C (c : Ω) : gaussNorm2 b (C c) = b c := by
  by_cases hc : c = 0
  · simp [gaussNorm2, hc]
  · simp [gaussNorm2, support_C hc]

private lemma gauss_X_sub_C (c : Ω) : gaussNorm2 b (X - C c) = max 1 (b c) := by
  have h0 : (X - C c : Polynomial Ω).coeff 0 = -c := by simp
  have h1 : (X - C c : Polynomial Ω).coeff 1 = 1 := by simp
  apply le_antisymm
  · refine (gauss_le_iff b _ _).mpr fun k => ?_
    rcases k with _ | _ | k
    · rw [h0, Valuation.map_neg]
      exact le_max_right _ _
    · rw [h1, map_one]
      exact le_max_left _ _
    · have : (X - C c : Polynomial Ω).coeff (k + 2) = 0 := by simp [coeff_X]
      rw [this, map_zero]
      exact zero_le
  · refine max_le ?_ ?_
    · have h := coeff_le_gauss b (X - C c) 1
      rwa [h1, map_one] at h
    · have h := coeff_le_gauss b (X - C c) 0
      rwa [h0, Valuation.map_neg] at h

private lemma eval_le_gauss (p : Polynomial Ω) (c : Ω) (hc : b c ≤ 1) : b (p.eval c) ≤ gaussNorm2 b p := by
  rw [eval_eq_sum_range]
  refine b.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow]
  calc b (p.coeff k) * b c ^ k ≤ gaussNorm2 b p * 1 :=
        mul_le_mul' (coeff_le_gauss b p k) (pow_le_one₀ (zero_le) hc)
    _ = gaussNorm2 b p := mul_one _

private lemma gauss_mul_le (p q : Polynomial Ω) : gaussNorm2 b (p * q) ≤ gaussNorm2 b p * gaussNorm2 b q :=
  (gauss_le_iff b _ _).mpr fun n => by
    rw [coeff_mul]
    refine b.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_mul' (coeff_le_gauss b p _) (coeff_le_gauss b q _)

private lemma exists_first_max_coeff (p : Polynomial Ω) :
    ∃ i, b (p.coeff i) = gaussNorm2 b p ∧ ∀ k < i, b (p.coeff k) < gaussNorm2 b p := by
  have h : ∃ i, b (p.coeff i) = gaussNorm2 b p := (exists_coeff_eq_gauss b p).imp fun _ h => h.symm
  exact ⟨Nat.find h, Nat.find_spec h,
    fun k hk => lt_of_le_of_ne (coeff_le_gauss b p k) (Nat.find_min h hk)⟩

private lemma gauss_mul (p q : Polynomial Ω) : gaussNorm2 b (p * q) = gaussNorm2 b p * gaussNorm2 b q := by
  refine le_antisymm (gauss_mul_le b p q) ?_
  rcases eq_or_ne p 0 with rfl | hp
  · simp [gaussNorm2]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [gaussNorm2]
  have hp' : 0 < gaussNorm2 b p := pos_iff_ne_zero.mpr fun h => hp ((gauss_eq_zero_iff b p).mp h)
  have hq' : 0 < gaussNorm2 b q := pos_iff_ne_zero.mpr fun h => hq ((gauss_eq_zero_iff b q).mp h)
  obtain ⟨i, hi, hi'⟩ := exists_first_max_coeff b p
  obtain ⟨j, hj, hj'⟩ := exists_first_max_coeff b q
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := by simp
  have hRestLt : b (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i + j)).erase (i, j), p.coeff x.1 * q.coeff x.2) <
      gaussNorm2 b p * gaussNorm2 b q := by
    refine b.map_sum_lt (mul_pos hp' hq').ne' fun x hx => ?_
    obtain ⟨hNeDiag, hx⟩ := Finset.mem_erase.mp hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [map_mul]
    rcases lt_or_ge x.1 i with h | h
    · calc b (p.coeff x.1) * b (q.coeff x.2) ≤ b (p.coeff x.1) * gaussNorm2 b q :=
            mul_le_mul_of_nonneg_left (coeff_le_gauss b q _) zero_le
        _ < gaussNorm2 b p * gaussNorm2 b q := mul_lt_mul_of_pos_right (hi' _ h) hq'
    · have h2 : x.2 < j := by
        rcases h.lt_or_eq with h | h
        · omega
        · exact absurd (Prod.ext h.symm (by simp; omega)) hNeDiag
      calc b (p.coeff x.1) * b (q.coeff x.2) ≤ gaussNorm2 b p * b (q.coeff x.2) :=
            mul_le_mul_of_nonneg_right (coeff_le_gauss b p _) zero_le
        _ < gaussNorm2 b p * gaussNorm2 b q := mul_lt_mul_of_pos_left (hj' _ h2) hp'
  have hsplit := Finset.add_sum_erase (Finset.HasAntidiagonal.antidiagonal (i + j))
    (fun x : ℕ × ℕ => p.coeff x.1 * q.coeff x.2) hmem
  calc gaussNorm2 b p * gaussNorm2 b q = b (p.coeff i * q.coeff j) := by rw [map_mul, hi, hj]
    _ = b ((p * q).coeff (i + j)) := by
        rw [coeff_mul, ← hsplit]
        exact (Valuation.map_add_eq_of_lt_left b (by rwa [map_mul,  hi, hj])).symm
    _ ≤ gaussNorm2 b (p * q) := coeff_le_gauss b _ _

end Norm

section Red

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0)

private lemma const_val_le_one (hWitness : IsResidueSetting L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (hWitness.const l hl).le

private lemma eq_zero_of_const_val_lt_one (hWitness : IsResidueSetting L b) (l : L) (h : b (algebraMap L Ω l) < 1) :
    l = 0 := by
  by_contra hl
  exact h.ne (hWitness.const l hl)

private lemma val_le_one_of_close (hWitness : IsResidueSetting L b) {x : Ω} {l : L}
    (h : b (x - algebraMap L Ω l) < 1) : b x ≤ 1 := by
  have e : x = (x - algebraMap L Ω l) + algebraMap L Ω l := by ring
  rw [e]
  exact (b.map_add _ _).trans (max_le h.le (const_val_le_one b hWitness l))

private lemma close_add2 {x y : Ω} {l m : L} (h : b (x - algebraMap L Ω l) < 1)
    (h' : b (y - algebraMap L Ω m) < 1) : b (x + y - algebraMap L Ω (l + m)) < 1 := by
  have e : x + y - algebraMap L Ω (l + m) = (x - algebraMap L Ω l) + (y - algebraMap L Ω m) := by
    rw [map_add]; ring
  rw [e]
  exact (b.map_add _ _).trans_lt (max_lt h h')

private lemma close_mul (hWitness : IsResidueSetting L b) {x y : Ω} {l m : L}
    (h : b (x - algebraMap L Ω l) < 1) (h' : b (y - algebraMap L Ω m) < 1) :
    b (x * y - algebraMap L Ω (l * m)) < 1 := by
  have e : x * y - algebraMap L Ω (l * m) =
      (x - algebraMap L Ω l) * y + algebraMap L Ω l * (y - algebraMap L Ω m) := by
    rw [map_mul]; ring
  rw [e]
  refine (b.map_add _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_of_le_one_right zero_le (val_le_one_of_close b hWitness h')).trans_lt h
  · exact (mul_le_of_le_one_left zero_le (const_val_le_one b hWitness l)).trans_lt h'

variable (L) in
private def reductionSubring (hWitness : IsResidueSetting L b) : Subring (Polynomial Ω × Polynomial L) where
  carrier := {x | IsCoefficientwiseReduction b x.1 x.2}
  mul_mem' {x y} hx hy k := by
    have hx : IsCoefficientwiseReduction b x.1 x.2 := hx
    have hy : IsCoefficientwiseReduction b y.1 y.2 := hy
    show b ((x.1 * y.1).coeff k - algebraMap L Ω ((x.2 * y.2).coeff k)) < 1
    rw [coeff_mul, coeff_mul, map_sum, ← Finset.sum_sub_distrib]
    exact b.map_sum_lt one_ne_zero fun z _ => close_mul b hWitness (hx z.1) (hy z.2)
  one_mem' k := by
    show b ((1 : Polynomial Ω).coeff k - algebraMap L Ω ((1 : Polynomial L).coeff k)) < 1
    rw [coeff_one, coeff_one]
    split_ifs <;> simp
  add_mem' {x y} hx hy k := by
    have hx : IsCoefficientwiseReduction b x.1 x.2 := hx
    have hy : IsCoefficientwiseReduction b y.1 y.2 := hy
    show b ((x.1 + y.1).coeff k - algebraMap L Ω ((x.2 + y.2).coeff k)) < 1
    rw [coeff_add, coeff_add]
    exact close_add2 b (hx k) (hy k)
  zero_mem' k := by
    show b ((0 : Polynomial Ω).coeff k - algebraMap L Ω ((0 : Polynomial L).coeff k)) < 1
    simp
  neg_mem' {x} hx k := by
    have hx : IsCoefficientwiseReduction b x.1 x.2 := hx
    show b ((-x.1).coeff k - algebraMap L Ω ((-x.2).coeff k)) < 1
    rw [coeff_neg, coeff_neg, map_neg, neg_sub_neg, Valuation.map_sub_swap]
    exact hx k

private lemma exists_reduction (hWitness : IsResidueSetting L b) (p : Polynomial Ω) (hp : gaussNorm2 b p ≤ 1) :
    ∃ p' : Polynomial L, IsCoefficientwiseReduction b p p' := by
  have hc : ∀ k, ∃ l : L, b (p.coeff k - algebraMap L Ω l) < 1 :=
    fun k => hWitness.residue _ ((coeff_le_gauss b p k).trans hp)
  choose f hf using hc
  refine ⟨∑ k ∈ p.support, monomial k (f k), fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hk
  · exact hf k
  · rw [notMem_support_iff.mp hk]
    simp

private lemma reduction_unique2 (hWitness : IsResidueSetting L b) (p : Polynomial Ω) (p' p'' : Polynomial L) (h' : IsCoefficientwiseReduction b p p')
    (h'' : IsCoefficientwiseReduction b p p'') : p' = p'' := by
  ext k
  have hlt : b (algebraMap L Ω (p'.coeff k - p''.coeff k)) < 1 := by
    have e : algebraMap L Ω (p'.coeff k - p''.coeff k) =
        (p.coeff k - algebraMap L Ω (p''.coeff k)) - (p.coeff k - algebraMap L Ω (p'.coeff k)) := by
      rw [map_sub]; ring
    rw [e]
    exact (b.map_sub _ _).trans_lt (max_lt (h'' k) (h' k))
  exact sub_eq_zero.mp (eq_zero_of_const_val_lt_one b hWitness _ hlt)

private lemma reduction_eq_zero_iff (hWitness : IsResidueSetting L b) (p : Polynomial Ω) (p' : Polynomial L) (h : IsCoefficientwiseReduction b p p') :
    gaussNorm2 b p ≤ 1 ∧ (p' = 0 ↔ gaussNorm2 b p < 1) := by
  refine ⟨(gauss_le_iff b p 1).mpr fun k => val_le_one_of_close b hWitness (h k), ?_, ?_⟩
  · rintro rfl
    obtain ⟨k, hk⟩ := exists_coeff_eq_gauss b p
    rw [hk]
    simpa using h k
  · intro hlt
    ext k
    rw [coeff_zero]
    refine eq_zero_of_const_val_lt_one b hWitness _ ?_
    have e : algebraMap L Ω (p'.coeff k) = p.coeff k - (p.coeff k - algebraMap L Ω (p'.coeff k)) := by
      ring
    rw [e]
    exact (b.map_sub _ _).trans_lt (max_lt ((coeff_le_gauss b p k).trans_lt hlt) (h k))

private lemma reduction_map2 (p' : Polynomial L) : IsCoefficientwiseReduction b (p'.map (algebraMap L Ω)) p' :=
  fun k => by simp

private lemma reduction_add2 (hWitness : IsResidueSetting L b) (p q : Polynomial Ω) (p' q' : Polynomial L) (hp : IsCoefficientwiseReduction b p p')
    (hq : IsCoefficientwiseReduction b q q') : IsCoefficientwiseReduction b (p + q) (p' + q') :=
  (reductionSubring L b hWitness).add_mem (x := (p, p')) (y := (q, q')) hp hq

private lemma reduction_mul3 (hWitness : IsResidueSetting L b) (p q : Polynomial Ω) (p' q' : Polynomial L) (hp : IsCoefficientwiseReduction b p p')
    (hq : IsCoefficientwiseReduction b q q') : IsCoefficientwiseReduction b (p * q) (p' * q') :=
  (reductionSubring L b hWitness).mul_mem (x := (p, p')) (y := (q, q')) hp hq

private lemma reduction_det (hWitness : IsResidueSetting L b) (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω))
    (m' : Matrix (Fin d) (Fin d) (Polynomial L)) (h : ∀ i j, IsCoefficientwiseReduction b (m i j) (m' i j)) :
    IsCoefficientwiseReduction b m.det m'.det := by
  let S := reductionSubring L b hWitness
  let M : Matrix (Fin d) (Fin d) S := fun i j => ⟨(m i j, m' i j), h i j⟩
  have h1 : ((RingHom.fst _ _).comp S.subtype).mapMatrix M = m := by
    ext i j
    rfl
  have h2 : ((RingHom.snd _ _).comp S.subtype).mapMatrix M = m' := by
    ext i j
    rfl
  have e1 := RingHom.map_det ((RingHom.fst _ _).comp S.subtype) M
  have e2 := RingHom.map_det ((RingHom.snd _ _).comp S.subtype) M
  rw [h1] at e1
  rw [h2] at e2
  rw [← e1, ← e2]
  exact M.det.2

private lemma exists_val_between (hWitness : IsResidueSetting L b) (c c' : Ω) (h : b c < b c') :
    ∃ e, b c < b e ∧ b e < b c' := by
  have hc' : c' ≠ 0 := fun h0 => by simp [h0] at h
  have hbPos : 0 < b c' := pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hc')
  rcases eq_or_ne c 0 with rfl | hc
  · obtain ⟨s, hs0, hs1⟩ := hWitness.small
    refine ⟨c' * s, ?_, ?_⟩
    · rw [map_zero, map_mul]
      exact mul_pos hbPos (pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hs0))
    · rw [map_mul]
      exact mul_lt_of_lt_one_right hbPos hs1
  · have := hWitness.closed
    obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (c * c') (n := 2) (by norm_num)
    have hb : b e ^ 2 = b c * b c' := by rw [← map_pow, he, map_mul]
    have hcp : 0 < b c := pos_iff_ne_zero.mpr (b.ne_zero_iff.mpr hc)
    refine ⟨e, ?_, ?_⟩
    · have hsq : b c ^ 2 < b e ^ 2 := by
        rw [hb, sq]
        exact mul_lt_mul_of_pos_left h hcp
      exact lt_of_pow_lt_pow_left₀ 2 (zero_le) hsq
    · have hsq : b e ^ 2 < b c' ^ 2 := by
        rw [hb, sq]
        exact mul_lt_mul_of_pos_right h hbPos
      exact lt_of_pow_lt_pow_left₀ 2 (zero_le) hsq

private lemma exists_small_nonzero (hWitness : IsResidueSetting L b) (s : ℝ≥0) (hs : 0 < s) : ∃ c, c ≠ 0 ∧ b c < s := by
  obtain ⟨t, htMem, htLtOne⟩ := hWitness.small
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs htLtOne
  exact ⟨t ^ n, pow_ne_zero _ htMem, by rwa [map_pow]⟩

end Red

theorem gauss_norm_step_holds : GaussNormStep := by
  unfold GaussNormStep GaussNormProperties2
  intro L Ω _ _ _ b hWitness
  exact
    { coeff := coeff_le_gauss b
      exists_gauss_norm_eq_weighted_coeff := exists_coeff_eq_gauss b
      zero := gauss_eq_zero_iff b
      add := gauss_add_le b
      mul := gauss_mul b
      const := gauss_C b
      lin := gauss_X_sub_C b
      eval := eval_le_gauss b
      red := exists_reduction b hWitness
      uniq := reduction_unique2 b hWitness
      size := reduction_eq_zero_iff b hWitness
      lift := reduction_map2 b
      mulLe := reduction_add2 b hWitness
      addLe := reduction_mul3 b hWitness
      matrixLift2 := reduction_det b hWitness
      between := exists_val_between b hWitness
      exists_small2 := exists_small_nonzero b hWitness }

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
