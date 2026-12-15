/- Reading edition
Computes local j-invariant expansions at 0 and 1728 and uses rescaling symmetry to express
invariant power series in the corresponding j-parameter.
-/

module
public import P.Consequences.S.SpecialJTorsionInvariantExpansion

@[expose] public section

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve

private lemma familyCurve_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (specialJFamily j₀ t).map f = specialJFamily j₀ (f t) := by
  unfold specialJFamily
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private lemma map_two_cubic {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (x : R) : importedTwoCubic (W.map f) (f x) = f (importedTwoCubic W x) := by
  simp [importedTwoCubic, map_b₂, map_b₄, map_b₆, map_ofNat]

open Classical in
private lemma quotient_j_mul_discriminant_pow {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ)
    (P : W.toAffine.Point) (xs : ℕ → F) (hxs : ∀ k ∈ Finset.Ico 1 p, (k • P).xRep 0 = xs k)
    (hΔ : W.Δ ≠ 0) (hp : 0 < p) :
    torsionInvariant W p P * W.Δ ^ p =
      (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * xs k ^ 2 + W.b₂ * xs k + W.b₄)) ^ 3 *
        (∏ k ∈ Finset.Ico 1 p, importedTwoCubic W (xs k)) ^ 2 := by
  unfold torsionInvariant normalizedTorsionProduct
  rw [Finset.sum_congr rfl fun k hk => by rw [hxs k hk],
    Finset.prod_congr rfl fun k hk => by rw [hxs k hk]]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  field_simp
  ring

private lemma familyCurve_zero_discr_ne_zero (K : Type) [Field K] [CharZero K] (j₀ : ℤ) :
    (specialJFamily j₀ (0 : K)).Δ ≠ 0 := by
  unfold specialJFamily
  split_ifs <;> simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

open Classical in
private lemma constant_coeff_quotient_j {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (hp : 0 < p) (T : (specialJLaurentCurve K j₀).toAffine.Point)
    (T₀ : (specialJFamily j₀ (0 : K)).toAffine.Point) (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (hConstCoeff12 : ∀ k ∈ Finset.Ico 1 p, constantCoeff (xs k) = (k • T₀).xRep 0) (J : K⟦X⟧)
    (hIndexJ : torsionInvariant (specialJLaurentCurve K j₀) p T = HahnSeries.ofPowerSeries ℤ K J) :
    constantCoeff J = torsionInvariant (specialJFamily j₀ (0 : K)) p T₀ := by
  set ψ := HahnSeries.ofPowerSeries ℤ K
  set W₀ : WeierstrassCurve K⟦X⟧ := specialJFamily j₀ (X : K⟦X⟧)
  have hE : specialJLaurentCurve K j₀ = W₀.map ψ := by
    rw [familyCurve_map, HahnSeries.ofPowerSeries_X]
  have hSpecial : specialJFamily j₀ (0 : K) = W₀.map constantCoeff := by
    rw [familyCurve_map, constantCoeff_X]
  have hConstDiscNeZero : constantCoeff W₀.Δ ≠ 0 := by
    rw [← map_Δ, ← hSpecial]; exact familyCurve_zero_discr_ne_zero K j₀
  have hDiscZeroModelNe : W₀.Δ ≠ 0 := fun h => hConstDiscNeZero (by rw [h, map_zero])
  have hc₄ : (specialJLaurentCurve K j₀).c₄ = ψ W₀.c₄ := by rw [hE, map_c₄]
  have hb₂ : (specialJLaurentCurve K j₀).b₂ = ψ W₀.b₂ := by rw [hE, map_b₂]
  have hB4 : (specialJLaurentCurve K j₀).b₄ = ψ W₀.b₄ := by rw [hE, map_b₄]
  have hΔ : (specialJLaurentCurve K j₀).Δ = ψ W₀.Δ := by rw [hE, map_Δ]
  have htc : ∀ x, importedTwoCubic (specialJLaurentCurve K j₀) (ψ x) = ψ (importedTwoCubic W₀ x) := by
    intro x; rw [hE, map_two_cubic]
  have hPsiDisc : ψ W₀.Δ ≠ 0 := by
    rw [ne_eq, ← map_zero ψ]
    exact fun h => hDiscZeroModelNe (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h)
  have hL := quotient_j_mul_discriminant_pow (specialJLaurentCurve K j₀) p T (fun k => ψ (xs k)) hxs
    (by rw [hΔ]; exact hPsiDisc) hp
  rw [hIndexJ, hc₄, hb₂, hB4, hΔ, Finset.prod_congr rfl fun k _ => htc (xs k)] at hL
  have hN : J * W₀.Δ ^ p = (W₀.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + W₀.b₂ * xs k + W₀.b₄)) ^ 3 *
        (∏ k ∈ Finset.Ico 1 p, importedTwoCubic W₀ (xs k)) ^ 2 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simpa [map_mul, map_pow, map_add, map_sum, map_prod, map_ofNat] using hL
  have hc := congrArg constantCoeff hN
  simp only [map_mul, map_pow, map_add, map_sum, map_prod, map_ofNat] at hc
  have hR := quotient_j_mul_discriminant_pow (specialJFamily j₀ (0 : K)) p T₀ (fun k => constantCoeff (xs k))
    (fun k hk => (hConstCoeff12 k hk).symm) (familyCurve_zero_discr_ne_zero K j₀) hp
  have hC4Const : (specialJFamily j₀ (0 : K)).c₄ = constantCoeff W₀.c₄ := by rw [hSpecial, map_c₄]
  have hB2Const : (specialJFamily j₀ (0 : K)).b₂ = constantCoeff W₀.b₂ := by rw [hSpecial, map_b₂]
  have hB4Const : (specialJFamily j₀ (0 : K)).b₄ = constantCoeff W₀.b₄ := by rw [hSpecial, map_b₄]
  have hDiscConst : (specialJFamily j₀ (0 : K)).Δ = constantCoeff W₀.Δ := by rw [hSpecial, map_Δ]
  have hCubicConst : ∀ x, importedTwoCubic (specialJFamily j₀ (0 : K)) (constantCoeff x) =
      constantCoeff (importedTwoCubic W₀ x) := by
    intro x; rw [hSpecial, map_two_cubic]
  rw [hC4Const, hB2Const, hB4Const, hDiscConst, Finset.prod_congr rfl fun k _ => hCubicConst (xs k)] at hR
  exact mul_right_cancel₀ (pow_ne_zero p hConstDiscNeZero) (hc.trans hR.symm)

private lemma special_family_discriminant_ne_zero (K : Type) [Field K] [CharZero K] (j₀ : ℤ) :
    (specialJFamily j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
  intro h
  apply familyCurve_zero_discr_ne_zero K j₀
  have e : specialJFamily j₀ (0 : K) = (specialJFamily j₀ (X : K⟦X⟧)).map constantCoeff := by
    rw [familyCurve_map, constantCoeff_X]
  rw [e, map_Δ, h, map_zero]

private lemma laurentCurve_eq_map_familyCurve (K : Type) [Field K] (j₀ : ℤ) :
    specialJLaurentCurve K j₀ = (specialJFamily j₀ (X : K⟦X⟧)).map (HahnSeries.ofPowerSeries ℤ K) := by
  rw [familyCurve_map, HahnSeries.ofPowerSeries_X]

private lemma j_sub_eq_of_c4_cube_identity {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (S : K⟦X⟧)
    (h : (specialJFamily j₀ (X : K⟦X⟧)).c₄ ^ 3 = (S + (j₀ : K⟦X⟧)) * (specialJFamily j₀ (X : K⟦X⟧)).Δ) :
    jInv2 (specialJLaurentCurve K j₀) - (j₀ : LaurentSeries K) = HahnSeries.ofPowerSeries ℤ K S := by
  have hΔ : HahnSeries.ofPowerSeries ℤ K (specialJFamily j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
    rw [ne_eq, ← map_zero (HahnSeries.ofPowerSeries ℤ K)]
    exact fun h' => special_family_discriminant_ne_zero K j₀
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h')
  unfold jInv2
  rw [laurentCurve_eq_map_familyCurve, map_c₄, map_Δ, sub_eq_iff_eq_add, div_eq_iff hΔ, ← map_pow, h,
    map_mul, map_add, map_intCast]

private lemma special_j_expansion_at_1728 (K : Type) [Field K] [CharZero K] :
    jInv2 (specialJLaurentCurve K 1728) - ((1728 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K ((1728 : K) • (X ^ 2 * (1 - X ^ 2)⁻¹)) := by
  apply j_sub_eq_of_c4_cube_identity
  have hWitness : (1 - X ^ 2 : K⟦X⟧) * (1 - X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simp only [specialJFamily, ite_true, WeierstrassCurve.c₄, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈,
    smul_eq_C_mul, map_ofNat]
  push_cast
  linear_combination (-(2176782336 : K⟦X⟧) * X ^ 2) * hWitness

private lemma special_j_expansion_at_zero (K : Type) [Field K] [CharZero K] :
    jInv2 (specialJLaurentCurve K 0) - ((0 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K ((-1728 : K) • (X ^ 3 * (1 - X ^ 3)⁻¹)) := by
  apply j_sub_eq_of_c4_cube_identity
  have hWitness : (1 - X ^ 3 : K⟦X⟧) * (1 - X ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simp only [specialJFamily, show ((0 : ℤ) = 1728) = False by decide, ite_false,
    WeierstrassCurve.c₄, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, smul_eq_C_mul, map_neg, map_ofNat]
  push_cast
  linear_combination (-(2176782336 : K⟦X⟧) * X ^ 3) * hWitness

private lemma rescale_fixed_sub_const_eq_subst {K : Type} [Field K] (J : K⟦X⟧) (ζ : K) (e : ℕ) (he : e ≠ 0)
    (j : K) (hIndexJ : rescale ζ J = J) (hζ : ∀ n, ¬ e ∣ n → ζ ^ n ≠ 1) (h0 : constantCoeff J = j) :
    J - C j =
      (PowerSeries.mk fun m => if m = 0 then 0 else coeff (e * m) J).subst ((X : K⟦X⟧) ^ e) := by
  ext n
  rw [coeff_subst_X_pow he, map_sub, coeff_C]
  by_cases hn : e ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [ite_eq_left_of_eq_true _ _ (eq_true (dvd_mul_right e m)), coeff_mk,
      Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero he)]
    by_cases hm : m = 0
    · subst hm; simp [h0]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm),
        ite_eq_right_of_eq_false _ _ (eq_false (mul_ne_zero he hm)), sub_zero]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h : n = 0 => hn (h ▸ dvd_zero e))), sub_zero]
    have h1 := congrArg (coeff n) hIndexJ
    rw [coeff_rescale] at h1
    have h2 : (ζ ^ n - 1) * coeff n J = 0 := by rw [sub_mul, h1]; ring
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (hζ n hn))

private lemma eq_trunc_add_pow_mul_tail {K : Type} [Field K] (φ : K⟦X⟧) (μ : ℕ) :
    φ = (trunc μ φ : K⟦X⟧) + X ^ μ * PowerSeries.mk fun n => coeff (n + μ) φ := by
  ext n
  rw [map_add, Polynomial.coeff_coe, coeff_trunc, coeff_X_pow_mul', coeff_mk]
  by_cases h : n < μ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega)), zero_add, Nat.sub_add_cancel (by omega)]

private lemma subst_sub_aeval_trunc_eq {K : Type} [Field K] (φ S : K⟦X⟧) (hS : HasSubst S)
    (μ : ℕ) : φ.subst S - Polynomial.aeval S (trunc μ φ) =
      S ^ μ * (PowerSeries.mk fun n => coeff (n + μ) φ).subst S := by
  nth_rw 1 [eq_trunc_add_pow_mul_tail φ μ]
  rw [subst_add hS, subst_mul hS, subst_pow hS, subst_X hS, subst_coe hS]
  ring

private lemma exists_subst_of_rescale_fixed {K : Type} [Field K] (J : K⟦X⟧) (j c ζ : K) (e : ℕ)
    (he : e ≠ 0) (hc : c ≠ 0) (hIndexJ : rescale ζ J = J) (hζ : ∀ n, ¬ e ∣ n → ζ ^ n ≠ 1)
    (h0 : constantCoeff J = j) :
    ∃ φ : K⟦X⟧, constantCoeff φ = 0 ∧ HasSubst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) ∧
      φ.subst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) = J - C j := by
  have hWitness : (1 - X : K⟦X⟧) * (1 - X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  set σ : K⟦X⟧ := c • (X * (1 - X)⁻¹) with hSigmaDef
  have hConstZero : constantCoeff σ = 0 := by simp [σ]
  have hSigmaCoeffOne : coeff 1 σ = c := by
    simp [σ, coeff_succ_X_mul]
  have hσ1 : IsUnit (coeff 1 σ) := by rw [hSigmaCoeffOne]; exact hc.isUnit
  have hXe : HasSubst ((X : K⟦X⟧) ^ e) := HasSubst.X_pow he
  have hw : (1 - X ^ e : K⟦X⟧) * (1 - X ^ e)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [zero_pow he])
  have hSubstPow : σ.subst ((X : K⟦X⟧) ^ e) = c • (X ^ e * (1 - X ^ e)⁻¹) := by
    have h1 : σ * (1 - X) = c • X := by
      rw [hSigmaDef, smul_mul_assoc, mul_assoc, mul_comm _ (1 - X), hWitness, mul_one]
    clear_value σ
    have h2 := congrArg (substAlgHom hXe) h1
    simp only [map_mul, map_sub, map_one, map_smul, substAlgHom_X, coe_substAlgHom] at h2
    calc σ.subst ((X : K⟦X⟧) ^ e)
        = σ.subst ((X : K⟦X⟧) ^ e) * (1 - X ^ e) * (1 - X ^ e)⁻¹ := by rw [mul_assoc, hw, mul_one]
      _ = c • (X ^ e * (1 - X ^ e)⁻¹) := by rw [h2, smul_mul_assoc]
  have hHasSubst : HasSubst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp [zero_pow he])
  set H : K⟦X⟧ := PowerSeries.mk fun m => if m = 0 then 0 else coeff (e * m) J
  have hH := rescale_fixed_sub_const_eq_subst J ζ e he j hIndexJ hζ h0
  refine ⟨H.subst (σ.substInvOfIsUnit hσ1), ?_, hHasSubst, ?_⟩
  · exact constantCoeff_subst_eq_zero (constantCoeff_substInvOfIsUnit _ _) H (by simp [H])
  · rw [← hSubstPow, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hConstZero) hXe,
      subst_comp_subst_apply (HasSubst.substInvOfIsUnit σ hσ1)
        (HasSubst.of_constantCoeff_zero' hConstZero),
      subst_substInvOfIsUnit_left σ hConstZero hσ1, X_subst, hH]

private lemma aeval_ofPowerSeries {K : Type} [Field K] (S : K⟦X⟧) (P : Polynomial K) :
    Polynomial.aeval (HahnSeries.ofPowerSeries ℤ K S) P =
      HahnSeries.ofPowerSeries ℤ K (Polynomial.aeval S P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1

private lemma cube_root_pow_ne_one_of_not_dvd {K : Type} [Field K] [CharZero K] (θ : K)
    (hθ : θ ^ 2 + θ + 1 = 0) : ∀ n, ¬ 3 ∣ n → θ ^ n ≠ 1 := by
  have h3 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
  intro n hn h
  have hThetaPowMod : θ ^ n = θ ^ (n % 3) := by
    conv_lhs => rw [← Nat.mod_add_div n 3]
    rw [pow_add, pow_mul, h3, one_pow, mul_one]
  have hThreeNeZero : (3 : K) ≠ 0 := by norm_num
  rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with hr | hr
  · rw [hThetaPowMod, hr, pow_one] at h
    exact hThreeNeZero (by linear_combination hθ - (θ + 2) * h)
  · rw [hThetaPowMod, hr] at h
    exact hThreeNeZero (by linear_combination (θ - 1) * h - (θ - 2) * hθ)

private lemma neg_one_pow_ne_one_of_not_dvd {K : Type} [Field K] [CharZero K] :
    ∀ n, ¬ 2 ∣ n → (-1 : K) ^ n ≠ 1 := by
  intro n hn
  rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
  norm_num

open Classical in
theorem special_j_family_series_descent : ExpansionOfSpecializationAndSymmetry := by
  intro hEBound hTranslate hOrthogonalCore K _ _ p j₀ a b l θ T x₁ xL hp hFifth hπ hT h₁ hₗ hMeasure
  obtain ⟨T₀, hT₀, hk⟩ := hEBound K j₀ p T x₁ hp hFifth hT h₁
  choose! xs hxs hConstCoeff12 using hk
  obtain ⟨J, hIndexJ, hTranslateSpec⟩ := hTranslate K p j₀ a b l θ T x₁ xL hp hFifth hπ hT h₁ hₗ hMeasure
    fun k hk hkp => ⟨xs k, (hxs k hk hkp)⟩
  have hinj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
  have hlModPos : 0 < l % p := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hdl : (p : ℤ) ∣ l := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
    have h1 : (p : ℤ) ∣ 1 := by
      rcases hπ.1 with ⟨-, -, -, hd⟩ | ⟨-, -, -, hd⟩
      · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
      · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
    have : p ∣ 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hxsOne : xs 1 = x₁ := by
    apply hinj
    rw [← hxs 1 one_pos hp.one_lt, one_smul, h₁]
  have hXL : xs (l % p) = xL := by
    apply hinj
    rw [← hxs (l % p) hlModPos (Nat.mod_lt _ hp.pos), ← hT, mod_addOrderOf_nsmul, hₗ]
  have hXRepSmul : (l • T₀).xRep 0 = specialJAutomorphismX j₀ θ (T₀.xRep 0) := by
    have e1 := hConstCoeff12 1 one_pos hp.one_lt
    have el := hConstCoeff12 (l % p) hlModPos (Nat.mod_lt _ hp.pos)
    rw [hxsOne, one_smul] at e1
    rw [hXL, ← hT₀, mod_addOrderOf_nsmul] at el
    rw [← el, ← e1]
    exact hMeasure
  have hConstJ : constantCoeff J = j₀ := by
    rw [constant_coeff_quotient_j j₀ p hp.pos T T₀ xs (fun k hk => hxs k (by
        simp at hk; omega) (by simp at hk; omega)) (fun k hk => hConstCoeff12 k (by
        simp at hk; omega) (by simp at hk; omega)) J hIndexJ]
    exact hOrthogonalCore K p j₀ a b l θ T₀ hp hFifth hπ hT₀ hXRepSmul
  obtain ⟨c, ζ, e, he, hc, hQuarterBound, hζ, hExpansion32⟩ : ∃ (c ζ : K) (e : ℕ), e ≠ 0 ∧ c ≠ 0 ∧
      rescale ζ J = J ∧ (∀ n, ¬ e ∣ n → ζ ^ n ≠ 1) ∧
      jInv2 (specialJLaurentCurve K j₀) - (j₀ : LaurentSeries K) =
        HahnSeries.ofPowerSeries ℤ K (c • (X ^ e * (1 - X ^ e)⁻¹)) := by
    rcases hπ.1 with ⟨rfl, -, -, -⟩ | ⟨rfl, hθ, -, -⟩
    · exact ⟨1728, -1, 2, two_ne_zero, by norm_num, by simpa using hTranslateSpec,
        neg_one_pow_ne_one_of_not_dvd, special_j_expansion_at_1728 K⟩
    · exact ⟨-1728, θ, 3, three_ne_zero, by norm_num, by simpa using hTranslateSpec,
        cube_root_pow_ne_one_of_not_dvd θ hθ, special_j_expansion_at_zero K⟩
  obtain ⟨φ, hPhiSpec, hS, hRescale⟩ := exists_subst_of_rescale_fixed J (j₀ : K) c ζ e he hc hQuarterBound hζ hConstJ
  refine ⟨φ, hPhiSpec, fun μ => ⟨(PowerSeries.mk fun n => coeff (n + μ) φ).subst
    (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧), ?_⟩⟩
  have key := subst_sub_aeval_trunc_eq φ _ hS μ
  rw [hRescale] at key
  simp only [map_intCast] at key
  rw [hIndexJ, hExpansion32, aeval_ofPowerSeries, ← map_pow, ← map_mul, ← key, map_sub, map_sub, map_intCast]

end ArithmeticResults
