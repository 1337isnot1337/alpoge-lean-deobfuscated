/- Reading edition
Works in a quadratic field containing √−1, embedding rational pairs as u+jv with norm
u²+v², bounding the discriminant by 4, and deriving bounds via linear exceptional
polynomials.
-/

module

public import P.Consequences.C.ConjugateProductsAndFourPointDistances
public import P.Consequences.G.GaussianQuadraticFieldConstruction
public import P.Consequences.F.FieldDiscriminantFromGeneratorHouse
public import P.Consequences.N.NumberFieldHeightAutomorphismInvariance
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField Module StatementData ArithmeticCore.V.Vojta

private theorem exceptional_mono {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R}
    (h : Exceptional2 e t) (he : e ≤ e') : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

private theorem gaussian_embedding_injective {F : Type} [Field F] [CharZero F] {j : F} (hj : j ^ 2 = -1) :
    Function.Injective fun P : ℚ × ℚ => (P.1 : F) + j * P.2 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only at h
  have hBounded3 : b = d := by
    by_contra hNonzero
    have hsub : ((b - d : ℚ) : F) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hNonzero
    have hjBound3 : j = ((c - a) / (b - d) : ℚ) := by
      push_cast at hsub ⊢
      field_simp
      linear_combination h
    rw [hjBound3] at hj
    have hq : ((c - a) / (b - d)) ^ 2 = (-1 : ℚ) := by exact_mod_cast hj
    nlinarith [sq_nonneg ((c - a) / (b - d))]
  subst hBounded3
  simp only [add_left_inj, Rat.cast_inj] at h
  rw [h]

private theorem mul_conj_gaussian_eq_norm {F : Type} [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) {j : F}
    (hj : j ^ 2 = -1) (hτ : τ j = -j) (u v : ℚ) :
    ((u : F) + j * v) * τ ((u : F) + j * v) = ((u ^ 2 + v ^ 2 : ℚ) : F) := by
  rw [map_add, map_mul, map_ratCast, map_ratCast, hτ]
  push_cast
  linear_combination (-(v : F) ^ 2) * hj

private theorem disc_abs_le_four_of_sqrt_neg_one {F : Type} [Field F] [NumberField F] (hd : finrank ℚ F = 2)
    {j : F} (hj : j ^ 2 = -1) : (discr F).natAbs ≤ 4 := by
  have hint : IsIntegral ℤ j := ⟨Polynomial.X ^ 2 + Polynomial.C 1,
    Polynomial.monic_X_pow_add_C _ two_ne_zero, by simp [hj]⟩
  have hbot : IntermediateField.adjoin ℚ ({j} : Set F) ≠ ⊥ := by
    rw [Ne, IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]
    rintro ⟨q, hq⟩
    have h : ((q ^ 2 : ℚ) : F) = ((-1 : ℚ) : F) := by push_cast; rw [← hj, ← hq]; rfl
    have := Rat.cast_injective h
    nlinarith [sq_nonneg q]
  have htop : IntermediateField.adjoin ℚ ({j} : Set F) = ⊤ := by
    refine IntermediateField.eq_of_le_of_finrank_le le_top ?_
    rw [IntermediateField.finrank_top', hd]
    have h1 : finrank ℚ (IntermediateField.adjoin ℚ ({j} : Set F)) ≠ 1 :=
      fun h => hbot (IntermediateField.finrank_eq_one_iff.1 h)
    have h0 : 0 < finrank ℚ (IntermediateField.adjoin ℚ ({j} : Set F)) := finrank_pos
    omega
  have hnorm (ψ : F →+* ℂ) : ‖ψ j‖ ≤ 1 := by
    have h2 : ‖ψ j‖ ^ 2 = 1 := by rw [← norm_pow, ← map_pow, hj, map_neg, map_one, norm_neg,
      norm_one]
    nlinarith [norm_nonneg (ψ j)]
  have hdisc := log_discr_le_of_generator_house F j 1 le_rfl hint htop hnorm
  have hpos : (0 : ℝ) < |(discr F : ℝ)| := by exact_mod_cast abs_pos.2 (discr_ne_zero F)
  rw [hd, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) * Real.log (2 * 1) = Real.log 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num] at hdisc
  have := (Real.log_le_log_iff hpos (by norm_num)).1 hdisc
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  exact_mod_cast this

private theorem ht_nat_cast_le5 {F : Type} [Field F] [NumberField F] (n : ℕ) : ht (n : F) ≤ n := by
  have h := ArithmeticResults.ht_intCast2 (F := F) n
  push_cast at h
  rw [h]
  have hm : (1 : ℝ) ≤ max |(n : ℝ)| 1 := le_max_right _ _
  have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < max |(n : ℝ)| 1)
  have hn : max |(n : ℝ)| 1 ≤ n + 1 := max_le (by rw [abs_of_nonneg (Nat.cast_nonneg n)]; linarith)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  linarith

private theorem neg_le_of_bounded {g : ℕ} {q : ℚ} (hq : RatHeightBound g q) : -(g : ℚ) ≤ q := by
  have hnum : (-(g : ℤ)) ≤ q.num := by
    have := hq.1
    omega
  have hden : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hmul : q * q.den = q.num := Rat.mul_den_eq_num q
  have hNumAux : -(g : ℚ) ≤ q.num := by exact_mod_cast hnum
  by_contra h
  have h' := not_le.mp h
  have hg : (0 : ℚ) ≤ g := Nat.cast_nonneg g
  nlinarith

private theorem exceptional_linear_point {R : ℕ} {q : ℚ} (hq : RatHeightBound R q) (y : ℚ) :
    Exceptional2 (2 * R) ![q, y] := by
  classical
  set H : MvPolynomial (Fin 2) ℤ :=
    MvPolynomial.monomial (Finsupp.single 0 1) (q.den : ℤ) - MvPolynomial.monomial 0 q.num with hH
  have hNonzero : Finsupp.single (0 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have hc1 : H.coeff (Finsupp.single 0 1) = q.den := by
    simp only [hH, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, hNonzero.symm, ↓reduceIte,
      sub_zero]
  have hc0 : H.coeff 0 = -q.num := by
    simp only [hH, MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, hNonzero, ↓reduceIte,
      zero_sub]
  have hden : 1 ≤ R := q.den_pos.trans_le hq.2
  refine ⟨H, fun h => ?_, ⟨?_, ?_⟩, ?_⟩
  · have h0 : (q.den : ℤ) = 0 := by rw [← hc1, h]; simp
    exact q.den_ne_zero (by exact_mod_cast h0)
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp; omega)
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  · have hsupp : H.support ⊆ {Finsupp.single 0 1, 0} := by
      refine (MvPolynomial.support_sub _ _ _).trans (Finset.union_subset ?_ ?_)
      · exact (MvPolynomial.support_monomial_subset).trans (by simp)
      · exact (MvPolynomial.support_monomial_subset).trans (by simp)
    calc ∑ a ∈ H.support, (H.coeff a).natAbs
        ≤ ∑ a ∈ ({Finsupp.single 0 1, 0} : Finset (Fin 2 →₀ ℕ)), (H.coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ = q.den + q.num.natAbs := by rw [Finset.sum_pair hNonzero, hc1, hc0]; simp
      _ ≤ 2 * R := by have := hq.1; have := hq.2; omega
      _ ≤ 2 ^ (2 * R) := (Nat.lt_two_pow_self).le
  · simp [hH, MvPolynomial.aeval_monomial]

theorem gaussian_rational_points_bound : RationalFourPointReduction := by
  intro G G' hL hR hFP hCE g P hP hPb x y hdist
  have hG := hL.1
  obtain ⟨F, _, _, hd, τ, j, hj, hτ⟩ := ArithmeticResults.AuxiliaryLemmas.exists_gaussian_quadratic_field
  set c : ℕ := g + 1 with hc
  set g1 : ℕ := 3 * g + 4 with hg1
  have hGrowthLe7 : g1 ≤ G^[2] g := by
    have h := hG.val_prod_le_add (i := 1) (hG.add_two_le_growth g) (hG.add_two_le_growth g)
    exact le_trans (by nlinarith) h
  have hb : G g1 ≤ G^[3] g := hG.growth_le_step hGrowthLe7
  have hAddTwoLe : g1 + 2 ≤ G g1 := hG.add_two_le_growth g1
  have hScaledRankLe : ht j = 0 := by
    have h := ArithmeticResults.ht_pow j 4
    rw [show j ^ 4 = 1 by rw [show j ^ 4 = (j ^ 2) ^ 2 by ring, hj]; norm_num,
      ArithmeticResults.ht_one] at h
    push_cast at h
    linarith
  have hHtLe5 (q : ℚ) (hq : RatHeightBound g q) : ht (q : F) ≤ g := (hR F q g).1 hq
  set p : Fin 4 → F := fun i => ((P i).1 : F) + (c : F) + j * (P i).2 with hp
  have hpq (i : Fin 4) : p i = (((P i).1 + c : ℚ) : F) + j * (((P i).2 : ℚ) : F) := by
    simp only [hp]; push_cast; ring
  have hpos (i : Fin 4) : (P i).1 + c ≠ 0 := by
    have := neg_le_of_bounded (hPb i).1
    rw [hc]; push_cast
    intro h; linarith
  have hinj : Function.Injective p := by
    intro i k hik
    rw [hpq, hpq] at hik
    have := gaussian_embedding_injective hj (a₁ := ((P i).1 + c, (P i).2)) (a₂ := ((P k).1 + c, (P k).2)) hik
    simp only [Prod.mk.injEq, add_left_inj] at this
    exact hP (Prod.ext this.1 this.2)
  have hNonzero (i : Fin 4) : p i ≠ 0 := by
    intro h0
    have h : (((P i).1 + c : ℚ) : F) + j * (((P i).2 : ℚ) : F) =
        ((0 : ℚ) : F) + j * ((0 : ℚ) : F) := by
      rw [← hpq, h0]; simp
    have := gaussian_embedding_injective hj (a₁ := ((P i).1 + c, (P i).2)) (a₂ := (0, 0)) h
    exact hpos i (Prod.mk.injEq _ _ _ _ ▸ this).1
  have hlog := Real.log_two_lt_d9
  have hcHAux : ht (c : F) ≤ g + 1 := by
    exact (ht_nat_cast_le5 c).trans_eq (by rw [hc]; push_cast; ring)
  have hph (i : Fin 4) : ht (p i) ≤ g1 := by
    have h1 := ArithmeticResults.ht_add_le ((P i).1 : F) (c : F)
    have h2 := ArithmeticResults.ht_mul_le j (((P i).2 : ℚ) : F)
    have h3 := ArithmeticResults.ht_add_le (((P i).1 : F) + (c : F)) (j * (((P i).2 : ℚ) : F))
    have ha := hHtLe5 _ (hPb i).1
    have hb' := hHtLe5 _ (hPb i).2
    rw [hg1]; push_cast
    simp only [hp]
    linarith
  have hF : NumberFieldBound g1 F := ⟨by omega, (disc_abs_le_four_of_sqrt_neg_one hd hj).trans (by omega)⟩
  set z : F := (x : F) + (c : F) + j * y with hz
  have hImTauSub : τ z = (x : F) + (c : F) - j * y := by
    rw [hz, map_add, map_add, map_mul, map_ratCast, map_natCast, map_ratCast, hτ]; ring
  have hsq (i : Fin 4) : ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2 := by
    obtain ⟨t, ht⟩ := hdist i
    refine ⟨t, ?_⟩
    have hsub : z - p i = ((x - (P i).1 : ℚ) : F) + j * ((y - (P i).2 : ℚ) : F) := by
      simp only [hz, hp]; push_cast; ring
    rw [hsub, mul_conj_gaussian_eq_norm τ hj hτ, ht]
    push_cast; ring
  rcases hFP g1 F τ p hF hinj hNonzero hph z hsq with hex | hEvalZero5
  ·
    rw [hImTauSub] at hex
    have h := hCE (G g1) c F τ j hd hj hτ (by omega) x y hex
    exact exceptional_mono h (hL.le (hG.growth_le_step hb) (by norm_num))
  ·
    set b : ℕ := G g1 with hbDef
    have hxz : (x : F) = (z + τ z) / 2 - c := by rw [hImTauSub, hz]; field_simp; ring
    have h2 : ht (2 : F) ≤ Real.log 2 := by
      have := ArithmeticResults.ht_add_le (1 : F) 1
      rw [one_add_one_eq_two, ArithmeticResults.ht_one] at this; linarith
    have hxh : ht (x : F) ≤ ((3 * b : ℕ) : ℝ) := by
      have h1 := ArithmeticResults.ht_sub_le ((z + τ z) / 2) (c : F)
      have h3 := ArithmeticResults.ht_div_le (z + τ z) 2
      have h4 := ArithmeticResults.ht_add_le z (τ z)
      rw [height_automorphism_invariant F τ] at h4
      have hgb : (g : ℝ) + 4 ≤ b := by exact_mod_cast (by omega : g + 4 ≤ b)
      rw [hxz]; push_cast
      linarith
    have hxR := (hR F x (3 * b)).2 hxh
    refine exceptional_mono (exceptional_linear_point hxR y) (hL.le (i := 6) ?_ (by norm_num))
    have h3 : 3 ≤ G^[3] g := hG.up ((by norm_num : 3 ≤ 1000).trans (hG.thousand_le_iterate g)) (by norm_num)
    have hEstimate5 : 3 * b ≤ G^[4] g := hG.val_prod_le_add h3 hb
    have hR' : 3 ^ (3 * b) ≤ G^[5] g := hG.twice_pow_le (hG.up h3 (by norm_num)) hEstimate5
    exact hG.val_prod_le_add (hG.up ((by norm_num : 2 ≤ 1000).trans (hG.thousand_le_iterate g)) (by norm_num)) hR'

end ArithmeticResults.HomogeneousMap
