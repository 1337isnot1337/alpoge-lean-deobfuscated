/- Reading edition
Recovers bounded rational coordinates for the real part and squared imaginary part from
two rational distances and constructs a quadratic field realizing complex conjugation.
-/

module

public import P.Consequences.R.RationalDistanceHeightReductions
public import P.Consequences.F.FieldDiscriminantFromGeneratorHouse

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField Module Polynomial StatementData ArithmeticCore.V.Vojta

private theorem re_of_rational_norms {z : ℂ} {r s : ℚ} (hr : ‖z‖ = r) (hs : ‖z - 1‖ = s) :
    z.re = (((r ^ 2 - s ^ 2 + 1) / 2 : ℚ) : ℝ) := by
  have hn := Complex.sq_norm z
  have hn1 := Complex.sq_norm (z - 1)
  rw [Complex.normSq_apply] at hn hn1
  rw [hr] at hn
  rw [hs] at hn1
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hn1
  push_cast
  linear_combination (hn1 - hn) / 2

private theorem bounded_re_and_im_sq {g b : ℕ} (hb : 2 ≤ b) (hg : g ≤ b) {z : ℂ}
    (h0 : BoundedRationalDistance g z 0) (h1 : BoundedRationalDistance g z 1) :
    ∃ a c : ℚ, RatHeightBound (b ^ 19) a ∧ RatHeightBound (b ^ 19) c ∧ (a : ℝ) = z.re ∧
      (c : ℝ) = z.im ^ 2 := by
  obtain ⟨r, hr, hr0⟩ := h0
  obtain ⟨s, hs, hs1⟩ := h1
  rw [dist_zero_right] at hr0
  rw [Complex.dist_eq] at hs1
  have hNorms := re_of_rational_norms hr0 hs1
  have hBaseCase : RatHeightBound b 1 := ⟨by simp; omega, by simp; omega⟩
  have htwo : RatHeightBound b 2 := ⟨by simpa using hb, by simp; omega⟩
  have ha := ((((hr.mono hg).pow 2).sub2 ((hs.mono hg).pow 2)).add hBaseCase).div3 htwo
  have hc := ((hr.mono hg).pow 2).sub2 (ha.pow 2)
  refine ⟨_, _, ha.mono ?_, hc.mono ?_, hNorms.symm, ?_⟩
  · calc 2 * (2 * b ^ 2 * b ^ 2) * b * b = 2 ^ 2 * b ^ 6 := by ring
      _ ≤ b ^ 2 * b ^ 6 := by gcongr
      _ ≤ b ^ 19 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  · calc 2 * b ^ 2 * (2 * (2 * b ^ 2 * b ^ 2) * b * b) ^ 2 = 2 ^ 5 * b ^ 14 := by ring
      _ ≤ b ^ 5 * b ^ 14 := by gcongr
      _ = b ^ 19 := by ring
  · have hn := Complex.sq_norm z
    rw [Complex.normSq_apply, hr0] at hn
    push_cast at hNorms ⊢
    rw [← hNorms]
    linear_combination hn

private theorem irreducible_sq_add_const_of_pos {k : ℚ} (hk : 0 < k) :
    Irreducible (X ^ 2 + C k : ℚ[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp) fun x hx => ?_
  have : x ^ 2 + k = 0 := by simpa using hx
  nlinarith [sq_nonneg x]

private theorem exists_const_add_mul_root {k : ℚ} {f : ℚ[X]} (hf : f = X ^ 2 + C k)
    (x : AdjoinRoot f) :
    ∃ a b : ℚ, x = AdjoinRoot.of f a + AdjoinRoot.of f b * AdjoinRoot.root f := by
  subst hf
  have hm : (X ^ 2 + C k : ℚ[X]).Monic := monic_X_pow_add_C k two_ne_zero
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk _ p), AdjoinRoot.modByMonicHom_mk]
  have hRemainderDegreeLe : (p %ₘ (X ^ 2 + C k)).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p hm (by
      intro h; simpa using congrArg natDegree h)
    rw [natDegree_X_pow_add_C] at this
    omega
  obtain ⟨b, a, h⟩ := exists_eq_X_add_C_of_natDegree_le_one hRemainderDegreeLe
  refine ⟨a, b, ?_⟩
  rw [h, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C]
  exact add_comm _ _

private theorem exists_quadratic_field_with_conj {m : ℕ} (hm : 0 < m) {v : ℂ} (hWitness : v ^ 2 = -m)
    (hvc : starRingEnd ℂ v = -v) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (τ : F ≃ₐ[ℚ] F) (φ : F →+* ℂ),
      finrank ℚ F = 2 ∧ (discr F).natAbs ≤ 4 * m ^ 2 ∧
        (∀ x, φ (τ x) = starRingEnd ℂ (φ x)) ∧ ∀ a c : ℚ, (a : ℂ) + c * v ∈ Set.range φ := by
  obtain ⟨f, hf⟩ : ∃ f : ℚ[X], f = X ^ 2 + C (m : ℚ) := ⟨_, rfl⟩
  have hirr := hf ▸ irreducible_sq_add_const_of_pos (k := m) (by exact_mod_cast hm)
  have : Fact (Irreducible f) := ⟨hirr⟩
  have : FiniteDimensional ℚ (AdjoinRoot f) := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : NumberField (AdjoinRoot f) := ⟨⟩
  set θ := AdjoinRoot.root f with hθ
  have hThetaSq : θ ^ 2 = -(m : AdjoinRoot f) := by
    have := AdjoinRoot.eval₂_root f
    simp only [hf, eval₂_add, eval₂_X_pow, eval₂_C] at this
    rw [eq_neg_of_add_eq_zero_left this, map_natCast]
  have hdim : finrank ℚ (AdjoinRoot f) = 2 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hf,
      natDegree_X_pow_add_C]
  have hint : IsIntegral ℤ θ := ⟨X ^ 2 + C (m : ℤ), monic_X_pow_add_C _ two_ne_zero, by
    simp [hThetaSq]⟩
  have htop : IntermediateField.adjoin ℚ ({θ} : Set (AdjoinRoot f)) = ⊤ :=
    eq_top_iff.2 fun x _ => IntermediateField.algebra_adjoin_le_adjoin ℚ _
      (AdjoinRoot.adjoinRoot_eq_top (f := f) ▸ Algebra.mem_top)
  have hnorm (ψ : AdjoinRoot f →+* ℂ) : ‖ψ θ‖ ≤ m := by
    have h2 : ‖ψ θ‖ ^ 2 = m := by
      rw [← norm_pow, ← map_pow, hThetaSq, map_neg, map_natCast, norm_neg, Complex.norm_natCast]
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [norm_nonneg (ψ θ)]
  have hdisc := log_discr_le_of_generator_house _ θ m (by exact_mod_cast hm) hint htop hnorm
  have hD : (discr (AdjoinRoot f)).natAbs ≤ 4 * m ^ 2 := by
    have hpos : (0 : ℝ) < |(discr (AdjoinRoot f) : ℝ)| := by
      exact_mod_cast abs_pos.2 (discr_ne_zero (AdjoinRoot f))
    rw [hdim, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) * Real.log (2 * m) = Real.log ((2 * m) ^ 2) by
      rw [Real.log_pow]; push_cast; ring] at hdisc
    have := (Real.log_le_log_iff hpos (by positivity)).1 hdisc
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
    exact_mod_cast this.trans_eq (by ring : ((2 : ℝ) * m) ^ 2 = 4 * m ^ 2)
  let σ : AdjoinRoot f →+* AdjoinRoot f :=
    AdjoinRoot.lift (AdjoinRoot.of f) (-θ) (by simp [hf, θ, hThetaSq])
  have hσ : σ θ = -θ := AdjoinRoot.lift_root _
  let φ : AdjoinRoot f →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) v (by simp [hf, hWitness])
  have hφ : φ θ = v := AdjoinRoot.lift_root _
  have hSigmaCompSelf : σ.comp σ = RingHom.id _ := by
    refine RingHom.ext fun x => ?_
    obtain ⟨a, b, rfl⟩ := exists_const_add_mul_root hf x
    rw [← hθ]
    simp [hσ]
  let τ : AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot f := (RingEquiv.ofRingHom σ σ hSigmaCompSelf hSigmaCompSelf).toRatAlgEquiv
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, τ, φ, hdim, hD, fun x => ?_,
    fun a c => ⟨AdjoinRoot.of f a + AdjoinRoot.of f c * θ, by simp [φ, hφ]⟩⟩
  have hTauEqSigma (y : AdjoinRoot f) : τ y = σ y := rfl
  obtain ⟨a, b, rfl⟩ := exists_const_add_mul_root hf x
  rw [← hθ, hTauEqSigma]
  simp [hσ, hφ, hvc]

theorem derive_quadratic_field_reduction : NormalizedFieldRealizationReduction := by
  intro G G' hG hGPrime g S w hS h0 h1 hw hImNeZero hw0 hw1
  set b := G g with hbDef
  have hb : 2 ≤ b := (Nat.le_add_left 2 g).trans (hG.1.add_two_le_growth g)
  have hgb : g ≤ b := (Nat.le_add_right g 2).trans (hG.1.add_two_le_growth g)
  have hN : b ^ 78 ≤ G' g :=
    hG.le (hG.1.twice_pow_le (hG.1.up (i := 1) le_rfl (by norm_num))
      ((by norm_num : 78 ≤ 1000).trans (hG.1.thousand_le_iterate g))) (by norm_num)
  obtain ⟨a, k, -, hk, hka, hImSq⟩ := bounded_re_and_im_sq hb hgb hw0 hw1
  have hKPos : 0 < k := by
    have : (0 : ℝ) < k := hImSq ▸ lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hImNeZero).symm
    exact_mod_cast this
  have hnum : 0 < k.num := Rat.num_pos.2 hKPos
  set m : ℕ := k.num.natAbs * k.den with hmDef
  have hm0 : 0 < m := Nat.mul_pos (Int.natAbs_pos.2 hnum.ne') k.den_pos
  have hMRatEq : (m : ℚ) = k * k.den ^ 2 := by
    have hn : ((k.num.natAbs : ℤ) : ℚ) = k.num := by exact_mod_cast Int.natAbs_of_nonneg hnum.le
    rw [hmDef, Nat.cast_mul, ← Int.cast_natCast (R := ℚ) k.num.natAbs, hn, sq, ← mul_assoc,
      Rat.mul_den_eq_num]
  have hMSqEq : (m : ℝ) = (k.den * w.im) ^ 2 := by
    have : ((m : ℚ) : ℝ) = ((k * k.den ^ 2 : ℚ) : ℝ) := by rw [hMRatEq]
    push_cast at this
    rw [this, hImSq]
    ring
  set v : ℂ := ((k.den * w.im : ℝ) : ℂ) * Complex.I with hvDef
  have hWitness : v ^ 2 = -m := by
    rw [hvDef, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ← hMSqEq]
    push_cast
    ring
  have hvc : starRingEnd ℂ v = -v := by simp [hvDef]
  obtain ⟨F, _, _, τ, φ, hdim, hD, hτ, hrange⟩ := exists_quadratic_field_with_conj hm0 hWitness hvc
  refine ⟨F, inferInstance, inferInstance, τ, φ, ⟨?_, ?_⟩, hτ, fun z hz => ?_, fun x hx0 hx1 => ?_⟩
  · rw [hdim]
    exact (hb.trans (Nat.le_self_pow (by norm_num) _)).trans hN
  · refine hD.trans (le_trans ?_ hN)
    calc 4 * m ^ 2 ≤ b ^ 2 * (b ^ 19 * b ^ 19) ^ 2 := by
          gcongr
          · exact (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_left hb 2
          · exact Nat.mul_le_mul hk.1 hk.2
      _ = b ^ 78 := by ring
  · obtain ⟨rZero, hr0⟩ := hS z hz 0 h0
    obtain ⟨r1, hr1⟩ := hS z hz 1 h1
    obtain ⟨r2, hRTwo⟩ := hS z hz w hw
    rw [sub_zero] at hr0
    have hNorms := re_of_rational_norms hr0 hr1
    set A : ℚ := (rZero ^ 2 - r1 ^ 2 + 1) / 2
    set P : ℚ := (rZero ^ 2 + (a ^ 2 + k) - r2 ^ 2) / 2 - A * a with hPEq
    have hP : (P : ℝ) = z.im * w.im := by
      have hn := Complex.sq_norm z
      have hzw := Complex.sq_norm (z - w)
      rw [Complex.normSq_apply, hr0] at hn
      rw [Complex.normSq_apply, hRTwo] at hzw
      simp only [Complex.sub_re, Complex.sub_im] at hzw
      rw [hPEq]
      push_cast
      linear_combination (1 / 2 : ℝ) * hn - (1 / 2 : ℝ) * hzw + (1 / 2 : ℝ) * hImSq +
        (((a : ℝ) + w.re) / 2 - z.re) * hka + (a : ℝ) * hNorms
    obtain ⟨x, hx⟩ := hrange A (P / (k.den * k))
    refine ⟨x, hx.trans (Complex.ext ?_ ?_)⟩
    · simp [hvDef, hNorms]
    · have hden : (k.den : ℝ) ≠ 0 := by exact_mod_cast k.den_pos.ne'
      simp only [hvDef, Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ratCast_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      push_cast
      rw [hP, hImSq]
      field_simp
      ring
  · obtain ⟨a', c, ha', hc, haPrimeSpec2, hImSqAlt⟩ := bounded_re_and_im_sq hb hgb hx0 hx1
    have hsq : (x - a') ^ 2 = -(c : F) := by
      apply φ.injective
      rw [map_pow, map_sub, map_neg, map_ratCast, map_ratCast]
      apply Complex.ext
      · simp [sq, ← haPrimeSpec2, hImSqAlt]
      · simp [sq, ← haPrimeSpec2]
    have h1 : ht x ≤ ht (x - a') + ht (a' : F) + Real.log 2 := by
      simpa using ht_add_le (x - a') (a' : F)
    have h2 : 2 * ht (x - a') = ht (c : F) := by
      rw [← ht_neg (c : F), ← hsq, ht_pow]
      norm_num
    have h3 := (hGPrime F c _).1 hc
    have h4 := (hGPrime F a' _).1 ha'
    have hOneLePow : (1 : ℝ) ≤ ((b ^ 19 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
    have h7 : ((3 * b ^ 19 : ℕ) : ℝ) ≤ G' g := by
      refine Nat.cast_le.2 (le_trans ?_ hN)
      calc 3 * b ^ 19 ≤ b ^ 2 * b ^ 19 := by gcongr; nlinarith
        _ ≤ b ^ 78 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    push_cast at h3 h4 hOneLePow h7
    linarith [Real.log_two_lt_d9]

end ArithmeticResults.HomogeneousMap
