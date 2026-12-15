/- Reading edition
Transfers a gap estimate through g ∘ p = p′G when g ∘ p divides a power of G, controlling
truncated counts and the additive error explicitly.
-/

module
public import P.Consequences.R.RationalPolynomialRootHeightBound
public import P.Consequences.I.IntegralPolynomialHeightArithmetic
public import P.Consequences.F.FinitePlaceSupportsAndRootHeights
public import P.Consequences.I.IntegerSupportLogBoundProof

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def gapTransferErrorBound (e H : ℕ) : ℕ :=
  e * rationalHeightErrorBound e (e * H) + e * rationalHeightErrorBound e H +
    (e + 1) * H * ((e + 1) * H + 1) ^ e + 1

theorem gap_transfer_error_bound_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    gapTransferErrorBound e H ≤ gapTransferErrorBound e' H' := by
  unfold gapTransferErrorBound
  gcongr
  all_goals first
    | exact rational_height_error_bound_mono he (Nat.mul_le_mul he hH)
    | exact rational_height_error_bound_mono he hH
    | omega

theorem primrec_gap_transfer_error_bound : Primrec₂ gapTransferErrorBound := by
  have hPowPrimrec : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun q : ℕ × ℕ => q.1 := Primrec.fst
  have hR' : Primrec fun q : ℕ × ℕ => rationalHeightErrorBound q.1 (q.1 * q.2) :=
    primrec_rational_height_error_bound.comp hE (Primrec.nat_mul.comp hE Primrec.snd)
  have hR : Primrec fun q : ℕ × ℕ => rationalHeightErrorBound q.1 q.2 :=
    primrec_rational_height_error_bound.comp hE Primrec.snd
  have hA : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp hE (Primrec.const 1)) Primrec.snd
  have hM : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 * ((q.1 + 1) * q.2 + 1) ^ q.1 :=
    Primrec.nat_mul.comp hA (hPowPrimrec.comp (Primrec.nat_add.comp hA (Primrec.const 1)) hE)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hE hR') (Primrec.nat_mul.comp hE hR)) hM) (Primrec.const 1)

private lemma ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma trunc_count_nonneg {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ truncCount2 f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma trunc_count_comp_le_of_power {p g G Q : ℚ[X]} {N n : ℕ} (hn : n ≠ 0)
    (hQ : G ^ N = g.comp p * Q)
    (hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1)
    (hValuation18 : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1)
    {F : Type} [Field F] [NumberField F] (x : F) (hG : aeval x G ≠ 0) :
    truncCount2 g (aeval x p) ≤ truncCount2 G x + log n := by
  have hQf : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1}.Finite :=
    ((finite_valuation_gt_one x).union (finite_valuation_lt_one hG)).subset fun _ hWitness => hWitness
  have key := log_norm_sum_le_of_cover
    (P := fun v => 1 < v.valuation F (aeval x p) ∨ v.valuation F (aeval (aeval x p) g) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1)
    (R := fun v => (n : 𝓞 F) ∈ v.asIdeal) hQf (finite_primes_containing_nat hn) (by
      intro v hWitness
      refine (em ((n : 𝓞 F) ∈ v.asIdeal)).elim Or.inr fun hR => Or.inl ?_
      refine (em (1 < v.valuation F x)).elim Or.inl fun hx => Or.inr ?_
      have hx' : v.valuation F x ≤ 1 := not_lt.mp hx
      rcases hWitness with hWitness | hWitness
      · exact absurd (hnp F x v hR hx') (not_le.mpr hWitness)
      · have h1 : v.valuation F (aeval x (G ^ N)) < 1 := by
          rw [hQ, map_mul, aeval_comp, map_mul]
          exact mul_lt_one_of_lt_of_le hWitness (hValuation18 F x v hR hx')
        rw [map_pow, map_pow] at h1
        by_contra h
        exact absurd h1 (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp h) N)))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hc := integer_support_log_bound F n hn
  unfold truncCount2
  refine (div_le_div_of_nonneg_right key hd).trans ?_
  rw [add_div]
  linarith

private lemma exists_bounded_int_polynomial {P : ℚ[X]} {e H : ℕ} (h : IntegralPolynomialSize P e H) :
    ∃ P' : ℤ[X], P'.map (Int.castRingHom ℚ) = P ∧ ∀ i, |P'.coeff i| ≤ (H : ℤ) := by
  obtain ⟨P', hP'⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨P', hP', fun i => ?_⟩
  obtain ⟨z, hZSpec, hz⟩ := h.2 i
  have h1 := congrArg (fun Q => Q.coeff i) hP'
  simp only [coeff_map, eq_intCast] at h1
  rwa [show P'.coeff i = z by exact_mod_cast h1.trans hz.symm]

private lemma valuation_aeval_int_poly_le_one {F : Type} [Field F] [NumberField F] (P : ℤ[X]) {x : F}
    (v : HeightOneSpectrum (𝓞 F)) (hx : v.valuation F x ≤ 1) :
    v.valuation F (aeval x (P.map (Int.castRingHom ℚ))) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, coeff_map]
  refine mul_le_one' ?_ (pow_le_one' hx i)
  have h : algebraMap ℚ F (Int.castRingHom ℚ (P.coeff i)) = algebraMap (𝓞 F) F (P.coeff i : 𝓞 F) := by
    simp
  rw [h]
  exact v.valuation_le_one _

private lemma exists_bounded_quotient_denominator {P G : ℚ[X]} {e M e' H' N : ℕ} (hP0 : P ≠ 0) (hP : IntegralPolynomialSize P e M)
    (hG : IntegralPolynomialSize G e' H') (hPG : P ∣ G ^ N) :
    ∃ (n : ℕ) (Q : ℚ[X]), 0 < n ∧ n ≤ M ∧ G ^ N = P * Q ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
        (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1 := by
  obtain ⟨f, hf, hfM⟩ := exists_bounded_int_polynomial hP
  obtain ⟨g, hg, -⟩ := exists_bounded_int_polynomial (hG.pow N)
  have hFNeZero : f ≠ 0 := by rintro rfl; exact hP0 (by rw [← hf, Polynomial.map_zero])
  have hContentCast : ((f.content.natAbs : ℕ) : ℤ) = f.content :=
    Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have hnPos16 : 0 < f.content.natAbs := Int.natAbs_pos.2 (mt content_eq_zero_iff.1 hFNeZero)
  have hPFactor : P = C ((f.content.natAbs : ℕ) : ℚ) * f.primPart.map (Int.castRingHom ℚ) := by
    rw [← hf]
    conv_lhs => rw [eq_C_content_mul_primPart f]
    rw [Polynomial.map_mul, map_C, ← hContentCast]
    simp
  have hdvd : f.primPart.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
    rw [hg]
    exact (Dvd.intro_left _ hPFactor.symm).trans hPG
  obtain ⟨Q₁, hQ₁⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ f.isPrimitive_primPart).2 hdvd
  refine ⟨f.content.natAbs, C ((f.content.natAbs : ℚ)⁻¹) * Q₁.map (Int.castRingHom ℚ), hnPos16, ?_, ?_, ?_⟩
  · have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hFNeZero
    have h1 : f.content.natAbs ∣ f.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hlc) h1
    have h3 : (f.leadingCoeff.natAbs : ℤ) ≤ M := by
      rw [Int.natCast_natAbs]
      exact hfM f.natDegree
    omega
  · have hc : C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (by exact_mod_cast hnPos16.ne'), C_1]
    rw [← hg, hQ₁, Polynomial.map_mul, hPFactor]
    calc _ = C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) *
          (f.primPart.map (Int.castRingHom ℚ) * Q₁.map (Int.castRingHom ℚ)) := by rw [hc, one_mul]
      _ = _ := by ring
  · intro F _ _ x v hn hx
    rw [map_mul, aeval_C, map_mul]
    refine mul_le_one' (le_of_eq ?_) (valuation_aeval_int_poly_le_one Q₁ v hx)
    have h1 : v.valuation F (algebraMap (𝓞 F) F (f.content.natAbs : 𝓞 F)) = 1 :=
      v.valuation_eq_one_iff_notMem.2 hn
    simp only [map_natCast] at h1
    simp only [map_inv₀, map_natCast, h1, inv_one]

theorem gap_principle_of_composition {p g G : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree)
    (hComp42 : g.comp p = derivative p * G) (hGNeZero14 : G ≠ 0) (hN : ∃ N : ℕ, g.comp p ∣ G ^ N) (hp : IntegralPolynomialSize p e H)
    (hg : IntegralPolynomialSize g e H) (hGSize4 : IntegralPolynomialSize G e H) {ε slack12 : ℝ} (hε0 : 0 < ε) (hSlackNonneg3 : 0 ≤ slack12)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : -log 2 ≤ B)
    (hGap12 : PolynomialHeightBound2 F g (ε / p.natDegree) (B + slack12)) : PolynomialHeightBound2 F G ε (B + (slack12 + gapTransferErrorBound e H)) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp1
  have hp' : derivative p ≠ 0 := fun h => by have := derivative_eq_zero.mp h; omega
  have hOneLeH : 1 ≤ H := by
    obtain ⟨z, hz, hCoeffEq⟩ := hp.2 p.natDegree
    have hZNeZero : z ≠ 0 := by
      rintro rfl
      exact hp0 (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, ← hCoeffEq]; simp))
    exact_mod_cast (Int.one_le_abs hZNeZero).trans hz
  have hCompNeZero : g.comp p ≠ 0 := by rw [hComp42]; exact mul_ne_zero hp' hGNeZero14
  obtain ⟨N, hN⟩ := hN
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (e + 1) * H * ((e + 1) * H + 1) ^ e := ⟨_, rfl⟩
  obtain ⟨n, Q, hnPos16, hQBound, hQ, hValuation18⟩ := exists_bounded_quotient_denominator hCompNeZero (hg.comp hp) hGSize4 hN
  rw [← hM] at hQBound
  have hOneBounded2 : RationalPolynomialSize (1 : ℚ[X]) e H := IntegralPolynomialSize.to_rational_polynomial_size ⟨by simp, fun i => ⟨if i = 0 then 1 else 0,
    by split_ifs <;> simp; omega, by simp only [coeff_one]; split_ifs <;> simp_all⟩⟩ hOneLeH
  have hc := fun x : F => rational_function_height_error isCoprime_one_right (hp.to_rational_polynomial_size hOneLeH) hOneBounded2 F x
  have hAppliedBound := height_root_le_rational_size_bound hp'
    (hp.derivative2.to_rational_polynomial_size (by simpa using Nat.mul_le_mul (hp1.trans hp.1) hOneLeH)) F
  have hK : ((gapTransferErrorBound e H : ℕ) : ℝ) =
      e * (rationalHeightErrorBound e (e * H) : ℝ) + e * (rationalHeightErrorBound e H : ℝ) + M + 1 := by
    rw [hM]; unfold gapTransferErrorBound; push_cast; ring
  have hErrorNonneg : (0 : ℝ) ≤ rationalHeightErrorBound e H := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hProdsNonneg : 0 ≤ e * (rationalHeightErrorBound e H : ℝ) ∧ 0 ≤ e * (rationalHeightErrorBound e (e * H) : ℝ) :=
    ⟨mul_nonneg he0 hErrorNonneg, mul_nonneg he0 (Nat.cast_nonneg _)⟩
  have hLogBounds : log 2 < 1 ∧ log (n : ℝ) ≤ M := ⟨by linarith [Real.log_two_lt_d9], by
    linarith [Real.log_le_sub_one_of_pos (x := (n : ℝ)) (by exact_mod_cast hnPos16),
      (by exact_mod_cast hQBound : (n : ℝ) ≤ M)]⟩
  have hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1 := by
    intro F _ _ x v _ hx
    obtain ⟨P, hP, -⟩ := exists_bounded_int_polynomial hp
    exact hP ▸ valuation_aeval_int_poly_le_one P v hx
  have hDegGLe : (G.natDegree : ℝ) ≤ e := by exact_mod_cast hGSize4.1
  have hDegSmallGLe : (g.natDegree : ℝ) ≤ e := by exact_mod_cast hg.1
  have hm0 : (0 : ℝ) < p.natDegree := by exact_mod_cast hp1
  have hDegreeIdentity : g.natDegree * p.natDegree + 1 = p.natDegree + G.natDegree := by
    have h := congrArg natDegree hComp42
    rw [natDegree_comp, natDegree_mul hp' hGNeZero14, natDegree_derivative] at h
    omega
  set a : ℝ := (g.natDegree : ℝ) - 1 - ε / p.natDegree with haDef
  have hDegMinusEps : (G.natDegree : ℝ) - 1 - ε = p.natDegree * a := by
    have h := congrArg (Nat.cast (R := ℝ)) hDegreeIdentity
    push_cast at h
    rw [haDef]; field_simp; linarith
  have hALeE : a ≤ e := by linarith [div_pos hε0 hm0]
  intro x hXCond
  have htx := ht_nonneg x
  have htc := trunc_count_nonneg G x
  rw [hK]
  by_cases hx : aeval x (derivative p) = 0
  · have h2 : ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ e * (rationalHeightErrorBound e (e * H) : ℝ) :=
      calc ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ G.natDegree * ht x := by nlinarith
        _ ≤ e * (rationalHeightErrorBound e (e * H) : ℝ) := mul_le_mul hDegGLe (hAppliedBound    x hx) htx he0
    linarith
  rw [hDegMinusEps]
  by_cases ha : 0 ≤ a
  · have hgx : aeval (aeval x p) g ≠ 0 := by rw [← aeval_comp, hComp42, map_mul]; exact mul_ne_zero hx hXCond
    have h1 : a * ht (aeval x p) ≤ truncCount2    g (aeval x p) + (B + slack12) := hGap12 (aeval x p) hgx
    have h2 := hc x
    simp only [map_one, div_one, natDegree_one, Nat.max_zero] at h2
    have h3 : (p.natDegree : ℝ) * ht x - rationalHeightErrorBound e H ≤ ht (aeval x p) := by
      linarith [(abs_le.mp h2).1]
    have h4 := trunc_count_comp_le_of_power hnPos16.ne' hQ hnp     hValuation18 x hXCond
    have h5 : a * (p.natDegree * ht x - rationalHeightErrorBound e H) ≤ a * ht (aeval x p) :=
      mul_le_mul_of_nonneg_left h3 ha
    have hAErrorLe : a * (rationalHeightErrorBound e H : ℝ)      ≤ e * rationalHeightErrorBound e H :=
      mul_le_mul_of_nonneg_right hALeE hErrorNonneg
    nlinarith
  · have h1 : (p.natDegree : ℝ) * a * ht x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm0.le (not_le.mp ha).le) htx
    linarith

end ArithmeticResults
