/- Reading edition
Recovers real part and squared imaginary part of a complex point from distances to 0 and
1, builds the irreducible quadratic (X−a)²+c, and bounds its coefficient heights.
-/

module
public import P.Consequences.R.RationalDistanceHeightReductions

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open Polynomial ArithmeticCore.V.Vojta

private theorem mul_pow_le_pow {K c m n : ℕ} (hK : 2 ≤ K) (hmn : m ≤ n) (hc : c ≤ 2 ^ (n - m)) :
    c * K ^ m ≤ K ^ n := by
  rw [← Nat.sub_add_cancel hmn, pow_add]
  exact Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hK _))

private theorem bounded_zero_pow {K : ℕ} (hK : 1 ≤ K) (e : ℕ) : RatHeightBound (K ^ e) 0 :=
  ⟨by simp, by simpa using Nat.one_le_pow e K hK⟩

private theorem bounded_abs {g : ℕ} {q : ℚ} (h : RatHeightBound g q) : RatHeightBound g |q| := by
  rcases abs_choice q with hq | hq <;> rw [hq]
  exacts [h, h.neg2]

private theorem bounded_finset_sum2 {ι : Type*} {K a : ℕ} (hK : 2 ≤ K) (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, RatHeightBound (K ^ a) (f i)) :
    RatHeightBound (K ^ ((a + 1) * s.card)) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [RatHeightBound]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).mono ?_
    calc 2 * K ^ a * K ^ ((a + 1) * s.card) ≤ K * K ^ a * K ^ ((a + 1) * s.card) := by gcongr
      _ = K ^ ((a + 1) * (s.card + 1)) := by ring

private theorem bounded_coeff_mul {K a b n e : ℕ} (hK : 2 ≤ K) {p q : ℚ[X]}
    (hp : ∀ k, RatHeightBound (K ^ a) (p.coeff k)) (hq : ∀ k, RatHeightBound (K ^ b) (q.coeff k))
    (hn : p.natDegree + q.natDegree ≤ n) (he : (a + b + 1) * (n + 1) ≤ e) (k : ℕ) :
    RatHeightBound (K ^ e) ((p * q).coeff k) := by
  by_cases hk : k ≤ n
  · rw [coeff_mul]
    have hs := bounded_finset_sum2 (a := a + b) hK (Finset.HasAntidiagonal.antidiagonal k)
      (f := fun x => p.coeff x.1 * q.coeff x.2)
      fun x _ => by simpa [pow_add] using (hp x.1).mul (hq x.2)
    rw [Finset.Nat.card_antidiagonal] at hs
    exact hs.mono (Nat.pow_le_pow_right (by omega)
      ((Nat.mul_le_mul_left _ (by omega)).trans he))
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))]
    exact bounded_zero_pow (by omega) e

private def realPartAndImSq (q₀ q₁ : ℚ) : ℚ × ℚ :=
  ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2, q₀ ^ 2 - ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) ^ 2)

private theorem real_part_im_sq_eq {u : ℂ} {q₀ q₁ : ℚ} (h₀ : ‖u‖ = q₀) (h₁ : ‖u - 1‖ = q₁) :
    ((realPartAndImSq q₀ q₁).1 : ℝ) = u.re ∧ ((realPartAndImSq q₀ q₁).2 : ℝ) = u.im ^ 2 := by
  have e₀ := Complex.sq_norm u
  have e₁ := Complex.sq_norm (u - 1)
  rw [h₀, Complex.normSq_apply] at e₀
  rw [h₁, Complex.normSq_apply] at e₁
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at e₁
  have hTailBound : ((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 = u.re := by linear_combination (e₀ - e₁) / 2
  simp only [realPartAndImSq]
  push_cast
  exact ⟨hTailBound, by linear_combination e₀ - (((q₀ : ℝ) ^ 2 - (q₁ : ℝ) ^ 2 + 1) / 2 + u.re) * hTailBound⟩

private theorem bounded_real_part_im_sq {K : ℕ} (hK : 2 ≤ K) {q₀ q₁ : ℚ} (h₀ : RatHeightBound K q₀)
    (h₁ : RatHeightBound K q₁) :
    RatHeightBound (K ^ 8) (realPartAndImSq q₀ q₁).1 ∧ RatHeightBound (K ^ 19) (realPartAndImSq q₀ q₁).2 := by
  have two : RatHeightBound 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  have one : RatHeightBound 1 (1 : ℚ) := ⟨by norm_num, by norm_num⟩
  have ha : RatHeightBound (K ^ 8) ((q₀ ^ 2 - q₁ ^ 2 + 1) / 2) :=
    ((((h₀.pow 2).sub2 (h₁.pow 2)).add one).div3 two).mono <| by
      calc 2 * (2 * K ^ 2 * K ^ 2) * 1 * 2 = 8 * K ^ 4 := by ring
        _ ≤ K ^ 8 := mul_pow_le_pow hK (by norm_num) (by norm_num)
  refine ⟨ha, ((h₀.pow 2).sub2 (ha.pow 2)).mono ?_⟩
  calc 2 * K ^ 2 * (K ^ 8) ^ 2 = 2 * K ^ 18 := by ring
    _ ≤ K ^ 19 := mul_pow_le_pow hK (by norm_num) (by     norm_num)

private noncomputable def conjugatePairPoly (p : ℚ × ℚ) : ℚ[X] := (X - C p.1) ^ 2 + C p.2

private theorem conjugate_pair_poly_monic (p : ℚ × ℚ) : (conjugatePairPoly p).Monic := by
  unfold conjugatePairPoly
  monicity!

private theorem conjugate_pair_poly_degree (p : ℚ × ℚ) : (conjugatePairPoly p).natDegree = 2 := by
  unfold conjugatePairPoly
  compute_degree!

private theorem conjugate_pair_poly_irreducible {p : ℚ × ℚ} (hp : 0 < p.2) :
    Irreducible (conjugatePairPoly p) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [conjugate_pair_poly_degree]) ?_
  intro x hx
  have : (x - p.1) ^ 2 + p.2 = 0 := by simpa [conjugatePairPoly] using hx
  nlinarith [sq_nonneg (x - p.1)]

private theorem conjugate_pair_poly_injective : Function.Injective conjugatePairPoly := by
  intro p q h
  have hp := congrArg (eval p.1) h
  have hq := congrArg (eval q.1) h
  simp only [conjugatePairPoly, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hp hq
  have h₁ : (p.1 - q.1) ^ 2 = 0 := by linear_combination (hq - hp) / 2
  exact Prod.ext (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₁))
    (by linear_combination hp + h₁)

private theorem bounded_conjugate_pair_coeff {K : ℕ} (hK : 2 ≤ K) {p : ℚ × ℚ}
    (ha : RatHeightBound (K ^ 8) p.1) (hc : RatHeightBound (K ^ 19) p.2) (k : ℕ) :
    RatHeightBound (K ^ 36) ((conjugatePairPoly p).coeff k) := by
  obtain ⟨d, hd⟩ : ∃ d, d = p.1 ^ 2 + p.2 := ⟨_, rfl⟩
  have h : conjugatePairPoly p = X ^ 2 + C (-(2 * p.1)) * X + C d := by
    simp only [conjugatePairPoly, hd, map_add, map_neg, map_mul, map_pow, map_ofNat]
    ring
  have h1 : 1 ≤ K ^ 36 := Nat.one_le_pow _ _ (by omega)
  have two : RatHeightBound 2 (2 : ℚ) := ⟨by norm_num, by norm_num⟩
  rcases k with _ | _ | _ | k <;> simp only [h, coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    <;> norm_num
  · rw [hd]
    refine ((ha.pow 2).add hc).mono ?_
    calc 2 * (K ^ 8) ^ 2 * K ^ 19 = 2 * K ^ 35 := by ring
      _ ≤ K ^ 36 := mul_pow_le_pow hK (by norm_num) (by      norm_num)
  · exact (two.mul ha).neg2.mono (mul_pow_le_pow hK (by norm_num) (by norm_num))
  · exact ⟨by simpa using h1, by simpa using h1⟩
  · exact bounded_zero_pow (by omega) 36

private theorem mem_pair_of_re_im_sq {z z₀ : ℂ} (hTailBound : z.re = z₀.re)
    (hMapAux4 : z.im ^ 2 = z₀.im ^ 2) : z ∈ ({z₀, (starRingEnd ℂ) z₀} : Finset ℂ) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hMapAux4 with h | h
  · exact Finset.mem_insert.2 (Or.inl (Complex.ext hTailBound h))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Complex.ext (by simpa using hTailBound)
      (by simpa using h)))

theorem constructible_minpoly_bound : RealPointBoundReduction := by
  classical
  intro G G' hL root_bound g S hS h0 h1 w hw hwAux4 z hzLeS hzIm
  have hK : 2 ≤ G^[2] g := le_trans (by norm_num) (hL.1.thousand_le_iterate g)
  have key : ∀ j, ∃ p : ℚ × ℚ, (RatHeightBound (G^[2] g ^ 8) p.1 ∧ RatHeightBound (G^[2] g ^ 19) p.2) ∧
      (p.1 : ℝ) = (w j).re ∧ (p.2 : ℝ) = (w j).im ^ 2 := by
    intro j
    obtain ⟨q₀, hb₀, hq₀⟩ := ((hwAux4 j).2.2.1).mono (hL.1.le_growth_iterate 2 g)
    obtain ⟨q₁, hb₁, hq₁⟩ := ((hwAux4 j).2.2.2).mono (hL.1.le_growth_iterate 2 g)
    rw [Complex.dist_eq, sub_zero] at hq₀
    rw [Complex.dist_eq] at hq₁
    exact ⟨realPartAndImSq q₀ q₁, bounded_real_part_im_sq hK hb₀ hb₁, real_part_im_sq_eq hq₀ hq₁⟩
  choose P hPb hProdWeight2 hEval21 using key
  have hFiberSum : ∀ p ∈ Finset.univ.image P, (Finset.univ.filter (P · = p)).card ≤ 2 := by
    intro p hp
    obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.1 hp
    refine (Finset.card_le_card_of_injOn w (t := {w j₀, (starRingEnd ℂ) (w j₀)}) ?_
      hw.injOn).trans Finset.card_le_two
    intro j hj
    have hj' : P j = P j₀ := (Finset.mem_filter.1 hj).2
    exact mem_pair_of_re_im_sq (by rw [← hProdWeight2, ← hProdWeight2, hj'])
      (by rw [← hEval21, ← hEval21, hj'])
  have h3 : 3 ≤ (Finset.univ.image P).card := by
    have := Finset.card_le_mul_card_image Finset.univ 2 hFiberSum
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨V, hSubset20, hVBound8⟩ := Finset.exists_subset_card_eq h3
  have hProdNe : ∀ p ∈ V, ∃ j, P j = p := fun p hp ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (hSubset20 hp)
    exact ⟨j, hj⟩
  have hirr : ∀ p ∈ V, Irreducible (conjugatePairPoly p) := by
    intro p hp
    obtain ⟨j, rfl⟩ := hProdNe p hp
    refine conjugate_pair_poly_irreducible ?_
    have : (0 : ℝ) < ((P j).2 : ℝ) := by
      rw [hEval21]
      exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (hwAux4 j).2.1).symm
    exact_mod_cast this
  have hcoeff : ∀ p ∈ V, ∀ k, RatHeightBound (G^[2] g ^ 36) ((conjugatePairPoly p).coeff k) := by
    intro p hp
    obtain ⟨j, rfl⟩ := hProdNe p hp
    exact bounded_conjugate_pair_coeff hK (hPb j).1 (hPb j).2
  set f := ∏ p ∈ V, conjugatePairPoly p with hf
  have hsep : f.Separable := by
    refine separable_prod' (fun p hp q _ hNonzero ↦ ?_) fun p hp ↦ (hirr p hp).separable
    refine (hirr p hp).coprime_iff_not_dvd.2 fun hd ↦ hNonzero (conjugate_pair_poly_injective ?_)
    refine (eq_of_monic_of_dvd_of_natDegree_le (conjugate_pair_poly_monic p)
      (conjugate_pair_poly_monic q) hd ?_).symm
    rw [conjugate_pair_poly_degree, conjugate_pair_poly_degree]
  have hdeg : f.natDegree = 6 := by
    rw [hf, natDegree_prod_of_monic _ _ fun p _ ↦ conjugate_pair_poly_monic p]
    simp [conjugate_pair_poly_degree, hVBound8]
  have hCoeffSmall : ∀ k, RatHeightBound (G^[2] g ^ 2814) (f.coeff k) := by
    obtain ⟨p₁, p₂, p₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.1 hVBound8
    have hmem : p₁ ∈ ({p₁, p₂, p₃} : Finset _) ∧ p₂ ∈ ({p₁, p₂, p₃} : Finset _) ∧
        p₃ ∈ ({p₁, p₂, p₃} : Finset _) := by simp
    rw [hf, Finset.prod_insert (by simp [h₁₂, h₁₃]), Finset.prod_insert (by simp [h₂₃]),
      Finset.prod_singleton]
    refine bounded_coeff_mul (n := 6) hK (hcoeff _ hmem.1)
      (bounded_coeff_mul (n := 4) (e := 365) hK (hcoeff _ hmem.2.1) (hcoeff _ hmem.2.2)
        (by simp [conjugate_pair_poly_degree]) (by norm_num)) ?_ (by norm_num)
    rw [conjugate_pair_poly_degree]
    have := natDegree_mul_le (p := conjugatePairPoly p₂) (q := conjugatePairPoly p₃)
    rw [conjugate_pair_poly_degree, conjugate_pair_poly_degree] at this
    omega
  obtain ⟨q₀, hq₀⟩ := hS z hzLeS 0 h0
  obtain ⟨q₁, hq₁⟩ := hS z hzLeS 1 h1
  rw [sub_zero] at hq₀
  set x := (realPartAndImSq q₀ q₁).1
  have hxre : (x : ℝ) = z.re := (real_part_im_sq_eq hq₀ hq₁).1
  have hsq : IsSquare (f.eval x) := by
    rw [hf, eval_prod]
    refine Finset.prod_induction _ IsSquare (fun _ _ ↦ IsSquare.mul) IsSquare.one fun p hp ↦ ?_
    obtain ⟨j, rfl⟩ := hProdNe p hp
    obtain ⟨t, ht⟩ := hS z hzLeS (w j) (hwAux4 j).1
    refine ⟨t, ?_⟩
    have e := Complex.sq_norm (z - w j)
    rw [ht, Complex.normSq_apply] at e
    simp only [Complex.sub_re, Complex.sub_im, hzIm] at e
    apply Rat.cast_injective (α := ℝ)
    simp only [conjugatePairPoly, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    push_cast
    rw [hxre, hProdWeight2, hEval21]
    linear_combination -e
  obtain ⟨y, hy⟩ := hsq
  have hxb := root_bound _ f hsep hdeg hCoeffSmall x y (by rw [hy, sq])
  have hz : z = ((x : ℝ) : ℂ) := Complex.ext (by simp [hxre]) (by simp [hzIm])
  have hComp2 : G (G^[2] g ^ 2814) ≤ G^[5] g :=
    hL.1.growth_le_step (hL.1.twice_pow_le (hL.1.iterate_growth_le_tower (by norm_num) le_rfl)
      (le_trans (by norm_num) (hL.1.billion_le_growth_iterate_three g)))
  have hGrowthBound : 2 * G (G^[2] g ^ 2814) * 1 ≤ G^[6] g := by
    rw [mul_one]
    exact hL.1.val_prod_le_add (hL.1.up (le_trans (by norm_num) (hL.1.thousand_le_iterate g)) (by norm_num)) hComp2
  refine ⟨⟨|x|, (bounded_abs hxb).mono (hL.le hComp2 (by norm_num)), ?_⟩,
    ⟨|x - 1|, (bounded_abs (hxb.sub2 (⟨by norm_num, by norm_num⟩ : RatHeightBound 1 1))).mono
      (hL.le hGrowthBound (by norm_num)), ?_⟩⟩
  · rw [hz, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rfl
  · rw [hz, Complex.dist_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    push_cast
    rfl

end ArithmeticResults.HomogeneousMap
