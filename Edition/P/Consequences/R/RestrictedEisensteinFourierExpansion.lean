/- Reading edition
Computes a normalized integral q-expansion of the weight-four Eisenstein sum restricted to
first coordinates congruent to ±1 modulo M using divisor sums.
-/

module
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace RestrictedEisensteinIntegralQExp

open Complex EisensteinSeries

def isPlusMinusOneMod (M : ℕ) (c : ℤ) : Prop := c ≡ 1 [ZMOD M] ∨ c ≡ -1 [ZMOD M]

instance (M : ℕ) : DecidablePred (isPlusMinusOneMod M) := fun _ ↦ by
  unfold isPlusMinusOneMod; infer_instance

lemma is_plus_minus_one_mod_neg (M : ℕ) (c : ℤ) : isPlusMinusOneMod M (-c) ↔ isPlusMinusOneMod M c := by
  unfold isPlusMinusOneMod
  constructor
  · rintro (h | h)
    · right; simpa using h.neg
    · left; simpa using h.neg
  · rintro (h | h)
    · right; simpa using h.neg
    · left; simpa using h.neg

lemma not_plus_minus_one_mod_zero {M : ℕ} (hM : 2 ≤ M) : ¬ isPlusMinusOneMod M 0 := by
  unfold isPlusMinusOneMod
  rintro (h | h)
  · have := Int.ModEq.dvd h
    have h1 : (M : ℤ) ∣ 1 := by simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h1
    omega
  · have := Int.ModEq.dvd h
    have h1 : (M : ℤ) ∣ 1 := by simpa using this
    have := Int.eq_one_of_dvd_one (by positivity) h1
    omega

def coeff (M n : ℕ) : ℤ :=
  ∑ x ∈ n.divisorsAntidiagonal, if isPlusMinusOneMod M x.1 then (x.2 : ℤ) ^ 3 else 0

noncomputable def term (M : ℕ) (q : ℂ) (x : ℕ+ × ℕ+) : ℂ :=
  if isPlusMinusOneMod M (x.1 : ℕ) then (x.2 : ℂ) ^ 3 * q ^ ((x.1 : ℕ) * x.2) else 0

lemma summable_restricted_terms (M : ℕ) {q : ℂ} (hq : ‖q‖ < 1) : Summable (term M q) := by
  have h := (summable_prod_mul_pow 3 hq).indicator {x : ℕ+ × ℕ+ | isPlusMinusOneMod M (x.1 : ℕ)}
  refine h.congr fun x ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, term]

lemma has_sum_coeff_eq_double_sum (M : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (coeff M n : ℂ) * q ^ n) (∑' x, term M q x) := by
  have h1 := sigmaAntidiagonalEquivProd.hasSum_iff.mpr (summable_restricted_terms M hq).hasSum
  have h2 : HasSum (fun n : ℕ+ ↦ (coeff M n : ℂ) * q ^ (n : ℕ)) (∑' x, term M q x) := by
    refine h1.sigma fun n ↦ ?_
    convert hasSum_fintype _ using 1
    have e : ∀ b : (n : ℕ).divisorsAntidiagonal, (term M q ∘ sigmaAntidiagonalEquivProd) ⟨n, b⟩ =
        (fun x : ℕ × ℕ ↦ if isPlusMinusOneMod M (x.1 : ℕ) then (x.2 : ℂ) ^ 3 * q ^ (x.1 * x.2)
          else 0) b.1 := fun b ↦ rfl
    rw [Fintype.sum_congr _ _ e, Finset.univ_eq_attach]
    erw [Finset.sum_attach ((n : ℕ).divisorsAntidiagonal)
      (fun x : ℕ × ℕ ↦ if isPlusMinusOneMod M (x.1 : ℕ) then (x.2 : ℂ) ^ 3 * q ^ (x.1 * x.2) else 0)]
    simp only [coeff, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
    split_ifs <;> simp
  have h3 : ∀ n ∉ Set.range ((↑) : ℕ+ → ℕ), (coeff M n : ℂ) * q ^ n = 0 := by
    intro n hn
    have : n = 0 := by
      by_contra h
      exact hn ⟨⟨n, Nat.pos_of_ne_zero h⟩, rfl⟩
    subst this
    simp [coeff]
  exact (PNat.coe_injective.hasSum_iff h3).mp h2

lemma eisenstein_row_eq_qseries (τ : ℍ) (c : ℕ+) :
    ∑' d : ℤ, eisSummand 4 ![((c : ℕ) : ℤ), d] τ = (-2 * π * Complex.I) ^ 4 / 6 *
      ∑' m : ℕ+, (m : ℂ) ^ 3 * Function.Periodic.qParam 1 τ ^ ((c : ℕ) * m) := by
  have H := qExpansion_identity_pnat (k := 3) (by norm_num) ⟨c * τ, by simpa using τ.2⟩
  have hFactThree : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num [Nat.factorial]
  have hq (m : ℕ) : cexp (2 * π * Complex.I * (c * τ)) ^ m = Function.Periodic.qParam 1 τ ^ ((c : ℕ) * m) := by
    rw [pow_mul, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [hFactThree] at H
  convert H using 1
  · refine tsum_congr fun d ↦ ?_
    simp [eisSummand]
  · simp [hq]

noncomputable def restrictedEisensteinRow (M : ℕ) (τ : ℍ) (c : ℤ) : ℂ :=
  if isPlusMinusOneMod M c then ∑' d : ℤ, eisSummand 4 ![c, d] τ else 0

lemma restricted_eisenstein_eq_double_sum {M : ℕ} (hM : 2 ≤ M) (τ : ℍ) :
    restrictedEisensteinSeries M τ = 2 * ((-2 * π * Complex.I) ^ 4 / 6) *
      ∑' x, term M (Function.Periodic.qParam 1 τ) x := by
  set S : Set (ℤ × ℤ) := {x | isPlusMinusOneMod M x.1}
  have hs : Summable fun x : ℤ × ℤ ↦ S.indicator (fun y ↦ eisSummand 4 ![y.1, y.2] τ) x := by
    simpa using (summable_prod_eisSummand (k := 4) (by norm_num) τ).indicator S
  have hSumIndicator (c : ℤ) : ∑' d : ℤ, S.indicator (fun y ↦ eisSummand 4 ![y.1, y.2] τ) (c, d) =
      restrictedEisensteinRow M τ c := by
    by_cases hc : isPlusMinusOneMod M c <;> simp [S, restrictedEisensteinRow, hc]
  have h1 : restrictedEisensteinSeries M τ =
      ∑' x : ℤ × ℤ, S.indicator (fun y ↦ eisSummand 4 ![y.1, y.2] τ) x := by
    rw [← tsum_subtype S (fun y ↦ eisSummand 4 ![y.1, y.2] τ)]
    let e : {v : Fin 2 → ℤ // v 0 ≡ 1 [ZMOD M] ∨ v 0 ≡ -1 [ZMOD M]} ≃ S :=
      (finTwoArrowEquiv ℤ).subtypeEquiv (q := (· ∈ S)) fun v ↦ Iff.rfl
    rw [← e.tsum_eq]
    refine tsum_congr fun v ↦ ?_
    change eisSummand 4 v.1 τ = eisSummand 4 ![v.1 0, v.1 1] τ
    congr 1
    funext i
    fin_cases i <;> rfl
  have heven : Function.Even (restrictedEisensteinRow M τ) := by
    intro c
    simp only [restrictedEisensteinRow, is_plus_minus_one_mod_neg]
    split_ifs
    · rw [← tsum_comp_neg]
      refine tsum_congr fun d ↦ ?_
      simp [eisSummand, ← neg_add, -neg_add_rev, Even.neg_zpow (by decide : Even (-4 : ℤ))]
    · rfl
  rw [h1, hs.tsum_prod, tsum_congr hSumIndicator,
    tsum_int_eq_zero_add_two_mul_tsum_pnat heven (hs.prod.congr hSumIndicator)]
  have h0 : restrictedEisensteinRow M τ 0 = 0 := by simp [restrictedEisensteinRow, not_plus_minus_one_mod_zero hM]
  have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos (by simpa using τ.im_pos)
  rw [h0, zero_add, nsmul_eq_mul, (summable_restricted_terms M hq).tsum_prod]
  push_cast
  rw [mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun c ↦ ?_
  by_cases hc : isPlusMinusOneMod M ((c : ℕ) : ℤ)
  · simp [restrictedEisensteinRow, hc, eisenstein_row_eq_qseries, term]
  · simp [restrictedEisensteinRow, hc, term]

end RestrictedEisensteinIntegralQExp

open RestrictedEisensteinIntegralQExp in
theorem restricted_eisenstein_integral_qexp : RestrictedEisensteinIntegralQExp := by
  refine ⟨(2 * ((-2 * π * Complex.I) ^ 4 / 6))⁻¹, by simp, fun M hM ↦ ⟨coeff M, fun τ ↦ ?_⟩⟩
  have hq : ‖Function.Periodic.qParam 1 τ‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos (by simpa using τ.im_pos)
  convert has_sum_coeff_eq_double_sum M hq using 1
  rw [restricted_eisenstein_eq_double_sum (by omega) τ, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul]

end ArithmeticResults
