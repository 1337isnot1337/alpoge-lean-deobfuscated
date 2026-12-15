/- Reading edition
Combines fibre counts for polynomial roots modulo primes with bounds on large prime
factors of polynomial values and a reciprocal square sum estimate.
-/

module
public import P.Consequences.E.EffectivePolynomialSieveStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset Real

private lemma card_box_filter_le_sum_fibres {n : ℕ} (a b : Fin (n + 1) → ℤ)
    (Q : ℤ → (Fin n → ℤ) → Prop) [∀ t y, Decidable (Q t y)] :
    #{x ∈ Icc a b | Q (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | Q t y} := by
  classical
  calc #{x ∈ Icc a b | Q (x 0) (Fin.tail x)}
      = ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #{x ∈ {x ∈ Icc a b | Q (x 0) (Fin.tail x)} | Fin.tail x = y} := by
        apply card_eq_sum_card_fiberwise
        intro x hx
        simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hx
        simp only [coe_Icc, Set.mem_Icc]
        exact ⟨fun i => hx.1.1 i.succ, fun i => hx.1.2 i.succ⟩
    _ ≤ _ := by
        refine sum_le_sum fun y _ => card_le_card_of_injOn (fun x => x 0) ?_ ?_
        · intro x hx
          simp only [coe_filter, mem_filter, mem_Icc, Set.mem_ofPred_eq] at hx ⊢
          obtain ⟨⟨⟨h1, h2⟩, hQ⟩, rfl⟩ := hx
          exact ⟨⟨h1 0, h2 0⟩, hQ⟩
        · intro x hx x' hx' h
          simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hx hx'
          funext i
          cases i using Fin.cases with
          | zero => exact h
          | succ i => exact congrFun (hx.2.trans hx'.2.symm) i

private lemma real_card_box_eq_head_mul_tail {n : ℕ} (a b : Fin (n + 1) → ℤ) :
    (#(Icc a b) : ℝ) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  rw [Pi.card_Icc, Pi.card_Icc, Fin.prod_univ_succ]
  push_cast
  rfl

private lemma card_residue_interval_le {p : ℕ} (hp : 0 < p) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀)
    (r : ZMod p) :
    (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤
      ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have key : #{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} ≤
      #(Icc (0 : ℤ) ((b₀ - a₀) / p)) := by
    apply card_le_card_of_injOn (fun t => (t - a₀) / p)
    · intro t ht
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨Int.ediv_nonneg (by omega) hp'.le, Int.ediv_le_ediv hp' (by omega)⟩
    · intro t ht t' ht' h
      simp only [coe_filter, Set.mem_ofPred_eq] at ht ht'
      have hm : (t - a₀) % p = (t' - a₀) % p :=
        Int.ModEq.sub_right a₀ ((ZMod.intCast_eq_intCast_iff _ _ _).1 (ht.2.trans ht'.2.symm))
      have e1 := Int.mul_ediv_add_emod (t - a₀) p
      have e2 := Int.mul_ediv_add_emod (t' - a₀) p
      simp only at h
      rw [h, hm] at e1
      linarith
  have hq : 0 ≤ (b₀ - a₀) / p := Int.ediv_nonneg (by omega) hp'.le
  have hmul : (b₀ - a₀) / p * p ≤ b₀ - a₀ := Int.ediv_mul_le _ hp'.ne'
  rw [Int.card_Icc, sub_zero] at key
  have hRatioLe5 : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℤ) ≤
      (b₀ - a₀) / p + 1 := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ (b₀ - a₀) / p + 1 by omega)]
    exact_mod_cast key
  have hKey7 : (#{t ∈ Icc a₀ b₀ | ((t : ℤ) : ZMod p) = r} : ℝ) ≤
      (((b₀ - a₀) / p : ℤ) : ℝ) + 1 := by
    exact_mod_cast hRatioLe5
  have hmul' : (((b₀ - a₀) / p : ℤ) : ℝ) * p ≤ ((b₀ - a₀ : ℤ) : ℝ) := by
    exact_mod_cast hmul
  have hpAux3 : (0 : ℝ) < p := by exact_mod_cast hp
  have : (((b₀ - a₀) / p : ℤ) : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p := by
    rw [le_div_iff₀ hpAux3]; exact hmul'
  linarith

private lemma card_prime_dvd_eval_le {p : ℕ} (hp : p.Prime) {g : ℤ[X]}
    (hg : g.map (Int.castRingHom (ZMod p)) ≠ 0) {a₀ b₀ : ℤ} (hab : a₀ ≤ b₀) :
    (#{t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t} : ℝ) ≤
      g.natDegree * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by
  classical
  have := Fact.mk hp
  set s := {t ∈ Icc a₀ b₀ | (p : ℤ) ∣ g.eval t}
  set f : ℤ → ZMod p := fun t => (t : ZMod p)
  have hroots : s.image f ⊆ (g.map (Int.castRingHom (ZMod p))).roots.toFinset := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hr
    rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
    simp only [f, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mem_filter.1 ht).2
  have himage : (#(s.image f) : ℝ) ≤ g.natDegree := by
    have h1 := card_le_card hroots
    have h2 := Multiset.toFinset_card_le (g.map (Int.castRingHom (ZMod p))).roots
    have h3 := card_roots' (g.map (Int.castRingHom (ZMod p)))
    have h4 := natDegree_map_le (f := Int.castRingHom (ZMod p)) (p := g)
    exact_mod_cast h1.trans (h2.trans (h3.trans h4))
  have hFiberSum : ∀ r ∈ s.image f,
      (#{t ∈ s | f t = r} : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    intro r _
    refine le_trans ?_ (card_residue_interval_le hp.pos hab r)
    exact_mod_cast card_le_card fun t ht => by
      simp only [s, f, mem_filter] at ht ⊢
      exact ⟨ht.1.1, ht.2⟩
  have hB : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) / p + 1 := by
    have : (0 : ℝ) ≤ ((b₀ - a₀ : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (0 : ℤ) ≤ b₀ - a₀)
    positivity
  calc (#s : ℝ) = ∑ r ∈ s.image f, (#{t ∈ s | f t = r} : ℝ) := by
        exact_mod_cast card_eq_sum_card_image f s
    _ ≤ ∑ r ∈ s.image f, (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := sum_le_sum hFiberSum
    _ = #(s.image f) * (((b₀ - a₀ : ℤ) : ℝ) / p + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right himage hB

private lemma map_ne_zero_of_not_dvd_coeff {p : ℕ} {g : ℤ[X]} {j : ℕ} (hj : ¬ (p : ℤ) ∣ g.coeff j) :
    g.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply hj
  have := congrArg (fun q => q.coeff j) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this

private lemma abs_eval_le_sum_abs_coeff_mul_pow4 {n : ℕ} (R : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ}
    (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤
      (∑ m ∈ R.support, |(R.coeff m : ℝ)|) * X ^ R.totalDegree := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ (∑ i, m i) := prod_pow_eq_pow_sum _ _ _
    _ ≤ X ^ R.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma pow_card_large_prime_factors_le {N : ℤ} (hN : N ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    T ^ #(N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)) ≤ |(N : ℝ)| := by
  set S := N.natAbs.primeFactors.filter fun p : ℕ => T < (p : ℝ)
  calc T ^ #S = ∏ _p ∈ S, T := (prod_const _).symm
    _ ≤ ∏ p ∈ S, (p : ℝ) :=
        prod_le_prod₀ (fun _ _ => hT) fun p hp => (mem_filter.1 hp).2.le
    _ = ((∏ p ∈ S, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (N.natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hN)
          ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd _))
    _ = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

private lemma card_large_prime_factors_le {N : ℤ} (hN : N ≠ 0) {X η M : ℝ} {D : ℕ}
    (hη : 0 < η) (hX : 1 ≤ X) (hM : M < X) (hNX : |(N : ℝ)| ≤ M * X ^ D) :
    #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤
      ⌈(D + 1 : ℝ) / η⌉₊ := by
  classical
  by_contra hk
  push Not at hk
  have h1 := pow_card_large_prime_factors_le hN (T := X ^ η) (by positivity)
  have h2 : X ^ ((D + 1 : ℕ) : ℝ) ≤
      (X ^ η) ^ #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) := by
    rw [← Real.rpow_natCast (X ^ η), ← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hX
    have := Nat.lt_of_ceil_lt hk
    rw [div_lt_iff₀ hη] at this
    push_cast
    linarith
  have h3 : M * X ^ D < X ^ ((D + 1 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_succ]
    have : 0 < X ^ D := by positivity
    nlinarith
  linarith

private lemma card_support_le_of_total_degree_le6 {n E : ℕ} (R : MvPolynomial (Fin n) ℤ) (hR : R.totalDegree ≤ E) :
    #R.support ≤ (E + 1) ^ n := by
  calc #R.support ≤ #(Fintype.piFinset fun _ : Fin n => range (E + 1)) := by
        refine card_le_card_of_injOn (fun m => ⇑m) (fun m hm => ?_)
          (fun m _ m' _ h => DFunLike.coe_injective h)
        simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
        intro i
        exact Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf i (Finset.mem_coe.1 hm)).trans
          ((MvPolynomial.degreeOf_le_totalDegree R i).trans hR))
    _ = (E + 1) ^ n := by simp

private lemma abs_eval_le_of_degree_height_bound {n E HasTranslationFactorizations : ℕ} {R : MvPolynomial (Fin n) ℤ}
    (hR : DegreeHeightBound E HasTranslationFactorizations R) (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |((MvPolynomial.eval y R : ℤ) : ℝ)| ≤ ((E : ℝ) + 1) ^ n * HasTranslationFactorizations * X ^ E := by
  refine (abs_eval_le_sum_abs_coeff_mul_pow4 R y hX hy).trans ?_
  have hsum : ∑ m ∈ R.support, |(R.coeff m : ℝ)| ≤ ((E : ℝ) + 1) ^ n * HasTranslationFactorizations := by
    calc ∑ m ∈ R.support, |(R.coeff m : ℝ)| ≤ ∑ _m ∈ R.support, (HasTranslationFactorizations : ℝ) :=
          sum_le_sum fun m _ => by exact_mod_cast hR.2 m
      _ = #R.support * (HasTranslationFactorizations : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((E : ℝ) + 1) ^ n * HasTranslationFactorizations := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast card_support_le_of_total_degree_le6 R hR.1
  have hPowBound8 : X ^ R.totalDegree ≤ X ^ E := pow_le_pow_right₀ hX hR.1
  exact mul_le_mul hsum hPowBound8 (by positivity) (by positivity)

private lemma sum_inv_sq_Ioo_le {z : ℕ} (hz : 1 ≤ z) (N : ℕ) :
    ∑ i ∈ Ioo z N, ((i : ℝ) ^ 2)⁻¹ ≤ 1 / z := by
  have hLt : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have key : ∀ k : ℕ, ∑ i ∈ range k, (((z + 1 + i : ℕ) : ℝ) ^ 2)⁻¹ ≤
      1 / z - 1 / ((z : ℝ) + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have hu : (0 : ℝ) < z + k := by linarith
      have hu1 : (0 : ℝ) < z + (k + 1) := by linarith
      have hStep17 : (((z : ℝ) + 1 + k) ^ 2)⁻¹ ≤ 1 / ((z : ℝ) + k) - 1 / ((z : ℝ) + (k + 1)) := by
        rw [div_sub_div _ _ hu.ne' hu1.ne', inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (mul_pos hu hu1)]
        nlinarith
      push_cast at ih ⊢
      linarith
  have hsub : Ioo z N ⊆ (range N).image fun i => z + 1 + i := by
    intro i hi
    rw [mem_Ioo] at hi
    rw [mem_image]
    exact ⟨i - (z + 1), mem_range.2 (by omega), by omega⟩
  calc ∑ i ∈ Ioo z N, ((i : ℝ) ^ 2)⁻¹
      ≤ ∑ i ∈ (range N).image (fun i => z + 1 + i), ((i : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ i ∈ range N, (((z + 1 + i : ℕ) : ℝ) ^ 2)⁻¹ :=
        sum_image fun x _ y _ h => by simpa using h
    _ ≤ 1 / z - 1 / ((z : ℝ) + N) := key N
    _ ≤ 1 / z := by
        have : (0 : ℝ) ≤ 1 / ((z : ℝ) + N) := by positivity
        linarith

theorem large_prime_bound_of_fibre_estimate : FiberSieveFromZeroCounts := by
  classical
  intro hDataZ n R G E HasTranslationFactorizations e hR hsize hG a z hz X hX lo hi hB
  obtain ⟨η, hEtaDef⟩ : ∃ η : ℝ, 1 / ((a : ℝ) + 1) = η := ⟨_, rfl⟩
  rw [hEtaDef] at hB
  have hη : 0 < η := by rw [← hEtaDef]; positivity
  obtain ⟨hZPow, hZPos⟩ := hDataZ n R E hR hsize.1
  obtain ⟨zc, hZcEq⟩ : ∃ zc : ℝ, (zeroCountConstant n E : ℝ) = zc := ⟨_, rfl⟩
  simp only [hZcEq] at hZPow hZPos
  have hInput5 : 0 ≤ zc := hZcEq ▸ Nat.cast_nonneg _
  obtain ⟨K, hKDef⟩ : ∃ K : ℕ, (a + 1) * (E + 1) = K := ⟨_, rfl⟩
  have hconst : (fiberSieveConstant n E HasTranslationFactorizations e a : ℝ) =
      HasTranslationFactorizations + 2 * e * zc + zc + 2 * e * ((K : ℝ) + 1) := by
    rw [← hZcEq, ← hKDef]; simp only [fiberSieveConstant]; push_cast; ring
  have hZero : (0 : ℝ) < z := by exact_mod_cast hz
  have hPhiAux2 : (z : ℝ) ^ (a + 1) + ((E : ℝ) + 1) ^ n * HasTranslationFactorizations * 2 ^ E + 1 ≤ X := by
    have h := hX
    simp only [fiberSieveThreshold] at h
    push_cast at h
    exact h
  have hPowBound8 : (0 : ℝ) ≤ (z : ℝ) ^ (a + 1) := by positivity
  have hOneLePow12 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ (by norm_num)
  have hNonneg24 : (0 : ℝ) ≤ ((E : ℝ) + 1) ^ n * HasTranslationFactorizations := by positivity
  have hMulEq5 : ((E : ℝ) + 1) ^ n * HasTranslationFactorizations < X := by nlinarith
  have hX1 : 1 ≤ X := by nlinarith
  have hzSpec4 : (z : ℝ) ≤ X ^ η := by
    have h1 : (z : ℝ) ^ (a + 1) ≤ X := by nlinarith
    calc (z : ℝ) = ((z : ℝ) ^ (a + 1)) ^ η := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hZero.le, ← hEtaDef]
          push_cast
          rw [mul_one_div_cancel (by positivity), Real.rpow_one]
      _ ≤ X ^ η := Real.rpow_le_rpow hPowBound8 h1 hη.le
  have hL : 0 < X ^ η := hZero.trans_le hzSpec4
  by_cases hHEval2 : z < HasTranslationFactorizations
  · have hEstimate11 : (1 : ℝ) ≤ HasTranslationFactorizations / z := by
      rw [one_le_div hZero]; exact_mod_cast hHEval2.le
    have hHC : (HasTranslationFactorizations : ℝ) ≤ fiberSieveConstant n E HasTranslationFactorizations e a := by
      rw [hconst]
      have h1 : (0 : ℝ) ≤ 2 * e * zc := by positivity
      have h2 : (0 : ℝ) ≤ 2 * e * ((K : ℝ) + 1) := by positivity
      linarith
    refine le_trans (Nat.cast_le.2 (card_filter_le _ _)) ?_
    calc (#(Icc lo hi) : ℝ) ≤ HasTranslationFactorizations / z * #(Icc lo hi) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) hEstimate11
      _ ≤ fiberSieveConstant n E HasTranslationFactorizations e a / z * #(Icc lo hi) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hHC hZero.le) (Nat.cast_nonneg _)
  have hzBound4 : HasTranslationFactorizations ≤ z := not_lt.1 hHEval2
  obtain ⟨m₁, hm₁⟩ : ∃ m, R.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hR (MvPolynomial.ext _ _ fun m => by simpa using h m)
  have hRltP : ∀ p : ℕ, z < p → R.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro p hFAux6 hTermNonneg8
    have hc : (p : ℤ) ∣ R.coeff m₁ := by
      have := congrArg (fun q => q.coeff m₁) hTermNonneg8
      simp only [MvPolynomial.coeff_map, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (this.trans (by simp))
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hm₁) (Int.ofNat_dvd_left.1 hc)
    have h2 : ((R.coeff m₁).natAbs : ℤ) ≤ HasTranslationFactorizations := by
      rw [Int.natCast_natAbs]; exact hsize.2 m₁
    have h3 : (R.coeff m₁).natAbs ≤ HasTranslationFactorizations := by exact_mod_cast h2
    omega
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → ℤ) → ℤ[X],
      ∀ y, g y = (MvPolynomial.finSuccEquiv ℤ n G).map (MvPolynomial.eval y) :=
    ⟨_, fun _ => rfl⟩
  have hd : ∀ y, (g y).natDegree ≤ e := fun y => by
    rw [hg]
    exact natDegree_map_le.trans ((MvPolynomial.natDegree_finSuccEquiv G).le.trans
      ((MvPolynomial.degreeOf_le_totalDegree G 0).trans hG))
  have hK : ∀ N : ℤ, N ≠ 0 → |(N : ℝ)| ≤ ((E : ℝ) + 1) ^ n * HasTranslationFactorizations * X ^ E →
      #(N.natAbs.primeFactors.filter fun p : ℕ => X ^ η < (p : ℝ)) ≤ K := by
    intro N hN hNX
    have h := card_large_prime_factors_le hN hη hX1 hMulEq5 hNX
    have e1 : ((E : ℝ) + 1) / η = (K : ℝ) := by
      rw [← hEtaDef, div_div_eq_mul_div, div_one, ← hKDef]; push_cast; ring
    rwa [e1, Nat.ceil_natCast] at h
  have hValid2 : ∀ i, X ^ η ≤ ((hi i - lo i : ℤ) : ℝ) := fun i => (hB i).2.2
  have hab : lo 0 ≤ hi 0 := by
    have h0 : (0 : ℝ) < ((hi 0 - lo 0 : ℤ) : ℝ) := hL.trans_le (hValid2 0)
    have : (0 : ℤ) < hi 0 - lo 0 := by exact_mod_cast h0
    omega
  obtain ⟨L, hLDef⟩ : ∃ L : ℝ, ((hi 0 - lo 0 : ℤ) : ℝ) = L := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, (#(Icc (lo 0) (hi 0)) : ℝ) = h := ⟨_, rfl⟩
  have hLSuccEq : L + 1 = h := by
    have e : ((#(Icc (lo 0) (hi 0)) : ℕ) : ℤ) = hi 0 + 1 - lo 0 := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have e' : (#(Icc (lo 0) (hi 0)) : ℝ) = ((hi 0 + 1 - lo 0 : ℤ) : ℝ) := by exact_mod_cast e
    rw [← hh, e', ← hLDef]; push_cast; ring
  have hLeftAux : X ^ η ≤ L := hLDef ▸ hValid2 0
  have hLBound : 0 ≤ L := hL.le.trans hLeftAux
  have hhNonneg2 : 0 ≤ h := by rw [← hh]; exact Nat.cast_nonneg _
  obtain ⟨B', hB'⟩ : ∃ s, Icc (Fin.tail lo) (Fin.tail hi) = s := ⟨_, rfl⟩
  have hBPrimeNonneg : (0 : ℝ) ≤ #B' := Nat.cast_nonneg _
  have hProduct3 : (#(Icc lo hi) : ℝ) = h * #B' := by rw [real_card_box_eq_head_mul_tail, hh, hB']
  have hFiberSum : ∀ (Q : ℤ → (Fin n → ℤ) → Prop) (f : (Fin n → ℤ) → ℝ),
      (∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | Q t y} : ℝ) ≤ f y) →
        (#{x ∈ Icc lo hi | Q (x 0) (Fin.tail x)} : ℝ) ≤ ∑ y ∈ B', f y := by
    intro Q f hf
    have h1 := card_box_filter_le_sum_fibres lo hi Q
    rw [hB'] at h1
    calc (#{x ∈ Icc lo hi | Q (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | Q t y} : ℝ) := by exact_mod_cast h1
      _ ≤ _ := sum_le_sum hf
  obtain ⟨QL, hQEq⟩ : ∃ QL : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, QL p t y ↔
      (g y).map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (p : ℤ) ∣ (g y).eval t :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have hSAux : ∀ p y, p.Prime →
      (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ) ≤ e * (L / p + 1) := by
    intro p y hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hB0 : 0 ≤ L / p + 1 := by have := div_nonneg hLBound hp0.le; linarith
    by_cases hgm : (g y).map (Int.castRingHom (ZMod p)) ≠ 0
    · calc (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ)
          ≤ #{t ∈ Icc (lo 0) (hi 0) | (p : ℤ) ∣ (g y).eval t} := by
            exact_mod_cast card_le_card fun t ht => by
              simp only [mem_filter] at ht ⊢
              exact ⟨ht.1, ((hQEq _ _ _).1 ht.2).2⟩
        _ ≤ (g y).natDegree * (((hi 0 - lo 0 : ℤ) : ℝ) / p + 1) := card_prime_dvd_eval_le hp hgm hab
        _ ≤ e * (L / p + 1) := by
            rw [hLDef]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd y) hB0
    · rw [filter_false_of_mem fun t _ ht => hgm ((hQEq _ _ _).1 ht).1]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
  obtain ⟨P, hP⟩ :
      ∃ P : Finset ℕ, ∀ p, p ∈ P ↔ p.Prime ∧ z < p ∧ p ≤ ⌊X ^ η⌋₊ :=
    ⟨(Ioc z ⌊X ^ η⌋₊).filter Nat.Prime, fun p => by
      simp only [mem_filter, mem_Ioc]; tauto⟩
  obtain ⟨HasScaledHomogeneousExpansion, hPy⟩ : ∃ HasScaledHomogeneousExpansion : (Fin n → ℤ) → Finset ℕ, ∀ y,
      HasScaledHomogeneousExpansion y = (MvPolynomial.eval y R).natAbs.primeFactors.filter fun p : ℕ =>
        X ^ η < (p : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨IsAdmissible10, hQLeAux⟩ :
      ∃ IsAdmissible10 : (Fin n → ℤ) → Prop, ∀ y, IsAdmissible10 y ↔ MvPolynomial.eval y R = 0 :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨segmentOutputBounded, hQProp⟩ : ∃ segmentOutputBounded : ℕ → ℤ → (Fin n → ℤ) → Prop, ∀ p t y, segmentOutputBounded p t y ↔
      (p : ℤ) ∣ MvPolynomial.eval y R ∧ QL p t y := ⟨_, fun _ _ _ => Iff.rfl⟩
  obtain ⟨ThetaAlgebraicity, hQRelation⟩ : ∃ ThetaAlgebraicity : ℤ → (Fin n → ℤ) → Prop, ∀ t y, ThetaAlgebraicity t y ↔
      MvPolynomial.eval y R ≠ 0 ∧ ∃ p ∈ HasScaledHomogeneousExpansion y, QL p t y := ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨specialize2, hImage⟩ :
      ∃ specialize2 : ℤ → (Fin n → ℤ) → Prop, ∀ t y, specialize2 t y ↔ ∃ p ∈ P, segmentOutputBounded p t y :=
    ⟨_, fun _ _ => Iff.rfl⟩
  refine le_trans (Nat.cast_le.2 (card_le_card (t := {x ∈ Icc lo hi | IsAdmissible10 (Fin.tail x)} ∪
    {x ∈ Icc lo hi | specialize2 (x 0) (Fin.tail x)} ∪ {x ∈ Icc lo hi | ThetaAlgebraicity (x 0) (Fin.tail x)}) ?_)) ?_
  · intro x hx
    simp only [mem_filter, mem_union] at hx ⊢
    obtain ⟨hxB, p, hp, hFAux6, hpAux3, ⟨j, hj⟩, hProj5⟩ := hx
    have hG' : MvPolynomial.eval x G = (g (Fin.tail x)).eval (x 0) := by
      rw [hg, ← MvPolynomial.eval_eq_eval_mv_eval', Fin.cons_self_tail]
    have hgm : (g (Fin.tail x)).map (Int.castRingHom (ZMod p)) ≠ 0 :=
      map_ne_zero_of_not_dvd_coeff (j := j) (by rw [hg, coeff_map]; exact hj)
    rw [hG'] at hProj5
    have hProjMem5 := (hQEq p (x 0) (Fin.tail x)).2 ⟨hgm, hProj5⟩
    by_cases hRBound : MvPolynomial.eval (Fin.tail x) R = 0
    · exact Or.inl (Or.inl ⟨hxB, (hQLeAux _).2 hRBound⟩)
    by_cases hNotDvd : p ≤ ⌊X ^ η⌋₊
    · exact Or.inl (Or.inr ⟨hxB, (hImage _ _).2 ⟨p, (hP p).2 ⟨hp, hFAux6, hNotDvd⟩,
        (hQProp _ _ _).2 ⟨hpAux3, hProjMem5⟩⟩⟩)
    · refine Or.inr ⟨hxB, (hQRelation _ _).2 ⟨hRBound, p, ?_, hProjMem5⟩⟩
      rw [hPy, mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, Int.ofNat_dvd_left.1 hpAux3, Int.natAbs_ne_zero.2 hRBound⟩,
        (Nat.floor_lt hL.le).1 (not_le.1 hNotDvd)⟩
  have hA : (#{x ∈ Icc lo hi | IsAdmissible10 (Fin.tail x)} : ℝ) ≤ zc * #B' / X ^ η * h := by
    have h2 : ∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | IsAdmissible10 y} : ℝ) ≤ if IsAdmissible10 y then h else 0 := by
      intro y _
      split_ifs with hy
      · rw [filter_true_of_mem fun _ _ => hy, hh]
      · rw [filter_false_of_mem fun _ _ => hy]; simp
    have h3 : (#{y ∈ B' | IsAdmissible10 y} : ℝ) ≤ zc * #B' / X ^ η := by
      have h4 := hZPos (Fin.tail lo) (Fin.tail hi) (X ^ η) hL fun i => hValid2 i.succ
      rw [hB'] at h4
      rw [filter_congr fun y _ => hQLeAux y]
      exact h4
    calc (#{x ∈ Icc lo hi | IsAdmissible10 (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if IsAdmissible10 y then h else 0 := hFiberSum (fun _ y => IsAdmissible10 y) _ h2
      _ = #{y ∈ B' | IsAdmissible10 y} * h := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ zc * #B' / X ^ η * h := mul_le_mul_of_nonneg_right h3 hhNonneg2
  have hSp : ∀ p ∈ P, (#{x ∈ Icc lo hi | segmentOutputBounded p (x 0) (Fin.tail x)} : ℝ) ≤
      2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := by
    intro p hpP
    obtain ⟨hp, hFAux6, hNotDvd⟩ := (hP p).1 hpP
    have hpX : (p : ℝ) ≤ X ^ η := (Nat.le_floor_iff hL.le).1 hNotDvd
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hCount : (#{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤ zc * #B' / p := by
      have h4 := hZPow p (Fin.tail lo) (Fin.tail hi) hp (hRltP p hFAux6)
        fun i => hpX.trans (hValid2 i.succ)
      rw [hB'] at h4
      exact h4
    have hy : ∀ y ∈ B', (#{t ∈ Icc (lo 0) (hi 0) | segmentOutputBounded p t y} : ℝ) ≤
        if (p : ℤ) ∣ MvPolynomial.eval y R then e * (L / p + 1) else 0 := by
      intro y _
      split_ifs with hpy
      · refine le_trans ?_ (hSAux p y hp)
        exact_mod_cast card_le_card fun t ht => by
          simp only [mem_filter] at ht ⊢
          exact ⟨ht.1, ((hQProp _ _ _).1 ht.2).2⟩
      · rw [filter_false_of_mem fun t _ ht => hpy ((hQProp _ _ _).1 ht).1]; simp
    have hLp : L / p + 1 ≤ 2 * h / p := by
      have h1 : 1 ≤ L / p := (one_le_div hp0).2 (hpX.trans hLeftAux)
      have h2 : L / p ≤ h / p := div_le_div_of_nonneg_right (by linarith) hp0.le
      have h3 : 2 * h / p = h / p + h / p := by ring
      linarith
    calc (#{x ∈ Icc lo hi | segmentOutputBounded p (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ y ∈ B', if (p : ℤ) ∣ MvPolynomial.eval y R then e * (L / p + 1) else 0 :=
          hFiberSum (segmentOutputBounded p) _ hy
      _ = #{y ∈ B' | (p : ℤ) ∣ MvPolynomial.eval y R} * (e * (L / p + 1)) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ zc * #B' / p * (e * (2 * h / p)) := by
          refine mul_le_mul hCount (mul_le_mul_of_nonneg_left hLp (Nat.cast_nonneg _)) ?_ ?_
          · have := div_nonneg hLBound hp0.le
            exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
          · exact div_nonneg (mul_nonneg hInput5 hBPrimeNonneg) hp0.le
      _ = 2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := by
          rw [hProduct3]; field_simp
  have hM : (#{x ∈ Icc lo hi | specialize2 (x 0) (Fin.tail x)} : ℝ) ≤
      2 * e * zc / z * #(Icc lo hi) := by
    have hsub : {x ∈ Icc lo hi | specialize2 (x 0) (Fin.tail x)} ⊆
        P.biUnion fun p => {x ∈ Icc lo hi | segmentOutputBounded p (x 0) (Fin.tail x)} := by
      intro x hx
      simp only [mem_filter, mem_biUnion] at hx ⊢
      obtain ⟨p, hpP, hpx⟩ := (hImage _ _).1 hx.2
      exact ⟨p, hpP, hx.1, hpx⟩
    have hinv : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 1 / z := by
      calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹
          ≤ ∑ i ∈ Ioo z (⌊X ^ η⌋₊ + 1), ((i : ℝ) ^ 2)⁻¹ := by
            refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
            obtain ⟨_, h1, h2⟩ := (hP p).1 hp
            exact mem_Ioo.2 ⟨h1, by omega⟩
        _ ≤ 1 / z := sum_inv_sq_Ioo_le hz _
    have hB0 : 0 ≤ 2 * e * zc * #(Icc lo hi) :=
      mul_nonneg (mul_nonneg (by positivity) hInput5) (Nat.cast_nonneg _)
    calc (#{x ∈ Icc lo hi | specialize2 (x 0) (Fin.tail x)} : ℝ)
        ≤ ∑ p ∈ P, (#{x ∈ Icc lo hi | segmentOutputBounded p (x 0) (Fin.tail x)} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ P, 2 * e * zc * #(Icc lo hi) * ((p : ℝ) ^ 2)⁻¹ := sum_le_sum hSp
      _ = 2 * e * zc * #(Icc lo hi) * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ 2 * e * zc * #(Icc lo hi) * (1 / z) := mul_le_mul_of_nonneg_left hinv hB0
      _ = 2 * e * zc / z * #(Icc lo hi) := by ring
  have hGrowth3 : (#{x ∈ Icc lo hi | ThetaAlgebraicity (x 0) (Fin.tail x)} : ℝ) ≤
      ∑ y ∈ B', (K : ℝ) * (e * (2 * h / X ^ η)) := by
    have hnn : (0 : ℝ) ≤ e * (2 * h / X ^ η) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) hL.le)
    refine hFiberSum ThetaAlgebraicity _ fun y hy => ?_
    by_cases hRBound : MvPolynomial.eval y R = 0
    · rw [filter_false_of_mem fun t _ ht => ((hQRelation _ _).1 ht).1 hRBound]
      simp only [card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hnn
    have hKey3 : ∀ i, |(y i : ℝ)| ≤ X := by
      intro i
      rw [← hB', mem_Icc] at hy
      have h1 : ((lo i.succ : ℤ) : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h2 : (y i : ℝ) ≤ hi i.succ := by exact_mod_cast hy.2 i
      have h3 := (hB i.succ).1
      have h4 := (hB i.succ).2.1
      rw [abs_le]
      constructor <;> linarith
    have hcard : #(HasScaledHomogeneousExpansion y) ≤ K := by
      rw [hPy]; exact hK _ hRBound (abs_eval_le_of_degree_height_bound hsize y hX1 hKey3)
    have hsub : {t ∈ Icc (lo 0) (hi 0) | ThetaAlgebraicity t y} ⊆
        (HasScaledHomogeneousExpansion y).biUnion fun p => {t ∈ Icc (lo 0) (hi 0) | QL p t y} := by
      intro t ht
      simp only [mem_filter, mem_biUnion] at ht ⊢
      obtain ⟨_, p, hp, hq⟩ := (hQRelation _ _).1 ht.2
      exact ⟨p, hp, ht.1, hq⟩
    calc (#{t ∈ Icc (lo 0) (hi 0) | ThetaAlgebraicity t y} : ℝ)
        ≤ ∑ p ∈ HasScaledHomogeneousExpansion y, (#{t ∈ Icc (lo 0) (hi 0) | QL p t y} : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ p ∈ HasScaledHomogeneousExpansion y, (e : ℝ) * (2 * h / X ^ η) := by
          refine sum_le_sum fun p hp => ?_
          rw [hPy, mem_filter] at hp
          refine (hSAux p y (Nat.prime_of_mem_primeFactors hp.1)).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have h1 : L / p ≤ L / X ^ η := div_le_div_of_nonneg_left hLBound hL hp.2.le
          have h2 : L / X ^ η ≤ h / X ^ η := div_le_div_of_nonneg_right (by linarith) hL.le
          have h3 : 1 ≤ h / X ^ η := (one_le_div hL).2 (by linarith)
          have h4 : 2 * h / X ^ η = h / X ^ η + h / X ^ η := by ring
          linarith
      _ = #(HasScaledHomogeneousExpansion y) * (e * (2 * h / X ^ η)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ K * (e * (2 * h / X ^ η)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnn
  calc (#({x ∈ Icc lo hi | IsAdmissible10 (Fin.tail x)} ∪ {x ∈ Icc lo hi | specialize2 (x 0) (Fin.tail x)} ∪
        {x ∈ Icc lo hi | ThetaAlgebraicity (x 0) (Fin.tail x)}) : ℝ)
      ≤ #{x ∈ Icc lo hi | IsAdmissible10 (Fin.tail x)} + #{x ∈ Icc lo hi | specialize2 (x 0) (Fin.tail x)} +
          #{x ∈ Icc lo hi | ThetaAlgebraicity (x 0) (Fin.tail x)} := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ zc * #B' / X ^ η * h + 2 * e * zc / z * #(Icc lo hi) +
          ∑ y ∈ B', (K : ℝ) * (e * (2 * h / X ^ η)) := add_le_add (add_le_add hA hM) hGrowth3
    _ ≤ fiberSieveConstant n E HasTranslationFactorizations e a / z * #(Icc lo hi) := by
        rw [sum_const, nsmul_eq_mul, hProduct3, hconst]
        have hnum : 0 ≤ zc + 2 * K * e := add_nonneg hInput5 (by positivity)
        have key : (zc + 2 * K * e) / X ^ η ≤ (zc + 2 * K * e) / z :=
          div_le_div_of_nonneg_left hnum hZero hzSpec4
        have e1 : zc * #B' / X ^ η * h + #B' * (K * (e * (2 * h / X ^ η))) =
            (zc + 2 * K * e) / X ^ η * (h * #B') := by ring
        have hProdBound : (zc + 2 * K * e) / X ^ η * (h * #B') ≤
            (zc + 2 * K * e) / z * (h * #B') :=
          mul_le_mul_of_nonneg_right key (mul_nonneg hhNonneg2 hBPrimeNonneg)
        have e2 : (HasTranslationFactorizations + 2 * e * zc + zc + 2 * e * ((K : ℝ) + 1)) / z * (h * #B') =
            (zc + 2 * K * e) / z * (h * #B') + 2 * e * zc / z * (h * #B') +
              (HasTranslationFactorizations + 2 * e) / z * (h * #B') := by ring
        have hRest : 0 ≤ (HasTranslationFactorizations + 2 * e) / z * (h * #B') :=
          mul_nonneg (div_nonneg (by positivity) hZero.le) (mul_nonneg hhNonneg2 hBPrimeNonneg)
        linarith

end ArithmeticResults.PolynomialSieveBounds
