/- Reading edition
Proves that specialization does not increase total degree and bounds coefficient and
evaluation houses by summing estimates for individual monomials.
-/

module
public import P.Vojta.E.EffectiveHeightTransferStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open MvPolynomial NumberField ArithmeticCore.V.QuotientClosure
open ArithmeticCore.HeightElimination (logHouse)

namespace liftedSpecializationHeightBound

variable {γ α : Type}

theorem specialize_mul {R : Type} [CommRing R] (c : γ → R) (p q : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (p * q) = specialize c p * specialize c q := by
  unfold ArithmeticCore.V.QuotientClosure.specialize
  exact map_mul _ _ _

theorem specialize_C {R : Type} [CommRing R] (c : γ → R) (k : ℤ) :
    specialize c (C k : MvPolynomial (γ ⊕ α) ℤ) = C (k : R) := by
  unfold ArithmeticCore.V.QuotientClosure.specialize
  simp

theorem specialize_X_inl_pow {R : Type} [CommRing R] (c : γ → R) (j : γ) (n : ℕ) :
    specialize c (X (.inl j) ^ n : MvPolynomial (γ ⊕ α) ℤ) = C (c j ^ n) := by
  unfold ArithmeticCore.V.QuotientClosure.specialize
  simp

theorem specialize_X_inr_pow {R : Type} [CommRing R] (c : γ → R) (l : α) (n : ℕ) :
    specialize c (X (.inr l) ^ n : MvPolynomial (γ ⊕ α) ℤ) = X l ^ n := by
  unfold ArithmeticCore.V.QuotientClosure.specialize
  simp

theorem sum_exponents_single_add {σ : Type} (i : σ) (n : ℕ) (m : σ →₀ ℕ) :
    ((Finsupp.single i n + m).sum fun _ e => e) = n + m.sum fun _ e => e := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem totalDegree_specialize_monomial_le3 {R : Type} [CommRing R] (c : γ → R) (k : ℤ) (m : γ ⊕ α →₀ ℕ) :
    (specialize c (monomial m k)).totalDegree ≤ m.sum fun _ e => e := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [monomial_zero', specialize_C, totalDegree_C]
    exact Nat.zero_le _
  | single_add i n m _ _ ih =>
    rw [monomial_single_add, specialize_mul, sum_exponents_single_add]
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
    rcases i with j | l
    · rw [specialize_X_inl_pow, totalDegree_C]
      exact Nat.zero_le _
    · rw [specialize_X_inr_pow, X_pow_eq_monomial]
      refine (totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_single_index rfl]
      rfl

theorem totalDegree_specialize_le {R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    (specialize c f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  unfold ArithmeticCore.V.QuotientClosure.specialize
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_specialize_monomial_le3 c (f.coeff m) m).trans (le_totalDegree hm)

variable {F : Type} [Field F] [NumberField F]

theorem house_int_cast_via_ring_of_integers (k : ℤ) : house ((k : 𝓞 F) : F) = |(k : ℝ)| := by
  rw [show ((k : 𝓞 F) : F) = (k : F) by simp, house_intCast]
  push_cast
  rfl

theorem house_coeff_specialize_monomial_le3 (c : γ → 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (hc : ∀ j, house (c j : F) ≤ B)
    (k : ℤ) (m : γ ⊕ α →₀ ℕ) (a : α →₀ ℕ) :
    house (((specialize c (monomial m k)).coeff a : 𝓞 F) : F) ≤ |(k : ℝ)| * B ^ (m.sum fun _ e => e) := by
  classical
  induction m using Finsupp.induction generalizing a with
  | zero =>
    rw [monomial_zero', specialize_C, coeff_C, Finsupp.sum_zero_index, pow_zero, mul_one]
    split_ifs
    · exact (house_int_cast_via_ring_of_integers k).le
    · simp [house]
  | single_add i n m _ _ ih =>
    rw [monomial_single_add, specialize_mul, sum_exponents_single_add, pow_add]
    rcases i with j | l
    · rw [specialize_X_inl_pow, coeff_C_mul]
      push_cast
      refine (house_mul_le _ _).trans ?_
      have h1 : house ((c j : F) ^ n) ≤ B ^ n :=
        (house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) (hc j) n)
      calc house ((c j : F) ^ n) * house (((specialize c (monomial m k)).coeff a : 𝓞 F) : F)
          ≤ B ^ n * (|(k : ℝ)| * B ^ (m.sum fun _ e => e)) :=
            mul_le_mul h1 (ih a) (house_nonneg _) (by positivity)
        _ = |(k : ℝ)| * (B ^ n * B ^ (m.sum fun _ e => e)) := by ring
    · rw [specialize_X_inr_pow, X_pow_eq_monomial, coeff_monomial_mul']
      split_ifs
      · rw [one_mul]
        refine (ih _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hB)
      · simp only [map_zero]
        simp [house]
        positivity

theorem house_evalParamsVars_monomial_le3 (c : γ → 𝓞 F) (x : α → 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (hcx : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ B) (k : ℤ) (m : γ ⊕ α →₀ ℕ) :
    house ((evaluationHom2 c x (monomial m k) : 𝓞 F) : F) ≤ |(k : ℝ)| * B ^ (m.sum fun _ e => e) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [monomial_zero', Finsupp.sum_zero_index, pow_zero, mul_one]
    have : evaluationHom2 c x (C k : MvPolynomial (γ ⊕ α) ℤ) = (k : 𝓞 F) := by simp [ArithmeticCore.V.evaluationHom2]
    rw [this]
    exact (house_int_cast_via_ring_of_integers k).le
  | single_add i n m _ _ ih =>
    rw [monomial_single_add, map_mul, map_pow, sum_exponents_single_add, pow_add]
    have hX : evaluationHom2 c x (X i : MvPolynomial (γ ⊕ α) ℤ) = Sum.elim c x i := by simp [ArithmeticCore.V.evaluationHom2]
    rw [hX]
    push_cast
    refine (house_mul_le _ _).trans ?_
    have h1 : house (((Sum.elim c x i : 𝓞 F) : F) ^ n) ≤ B ^ n :=
      (house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) (hcx i) n)
    calc house (((Sum.elim c x i : 𝓞 F) : F) ^ n) * house ((evaluationHom2 c x (monomial m k) : 𝓞 F) : F)
        ≤ B ^ n * (|(k : ℝ)| * B ^ (m.sum fun _ e => e)) := mul_le_mul h1 ih (house_nonneg _) (by positivity)
      _ = |(k : ℝ)| * (B ^ n * B ^ (m.sum fun _ e => e)) := by ring

theorem weighted_coeff_sum_le_of_bounded {σ : Type} {g : ℕ} {f : MvPolynomial σ ℤ} (hf : Bounded2 g f) {B : ℝ} (hB : 1 ≤ B) :
    ∑ m ∈ f.support, |((f.coeff m : ℤ) : ℝ)| * B ^ (m.sum fun _ e => e) ≤ 2 ^ g * B ^ g := by
  calc ∑ m ∈ f.support, |((f.coeff m : ℤ) : ℝ)| * B ^ (m.sum fun _ e => e)
      ≤ ∑ m ∈ f.support, |((f.coeff m : ℤ) : ℝ)| * B ^ g :=
        Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hB ((le_totalDegree hm).trans hf.1)) (abs_nonneg _)
    _ = ((∑ m ∈ f.support, (f.coeff m).natAbs : ℕ) : ℝ) * B ^ g := by
        rw [← Finset.sum_mul, Nat.cast_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Nat.cast_natAbs, Int.cast_abs]
    _ ≤ 2 ^ g * B ^ g := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hf.2

theorem logHouse_le_of_house_le_two_pow_mul2 (z : 𝓞 F) {g N : ℕ} {L : ℝ} (hL : 1 ≤ L) (hN : 2 * g ≤ N)
    (hz : house (z : F) ≤ 2 ^ g * Real.exp L ^ g) : logHouse z ≤ N * L := by
  have h2 : (2 : ℝ) ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hz' : max 1 (house (z : F)) ≤ Real.exp ((2 * g : ℕ) * L) := by
    refine max_le (Real.one_le_exp (by positivity)) (hz.trans ?_)
    calc (2 : ℝ) ^ g * Real.exp L ^ g ≤ Real.exp L ^ g * Real.exp L ^ g :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h2 g) (by positivity)
      _ = Real.exp ((2 * g : ℕ) * L) := by rw [Real.exp_nat_mul, ← pow_add, ← two_mul]
  unfold ArithmeticCore.HeightElimination.logHouse
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  refine hz'.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by linarith)))
  exact_mod_cast hN

theorem house_le_exp_of_log_house_le2 (z : 𝓞 F) {L : ℝ} (hz : logHouse z ≤ L) : house (z : F) ≤ Real.exp L := by
  unfold ArithmeticCore.HeightElimination.logHouse at hz
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))] at hz
  exact (le_max_right _ _).trans hz

end liftedSpecializationHeightBound

open liftedSpecializationHeightBound in
theorem specialization_height_bound_of_lift : liftedSpecializationHeightBound := by
  intro G G' hG γ α f g hf
  have hg : g + g ≤ G' g := hG.le (hG.1.val_add_le (i := 0) le_rfl le_rfl) (by norm_num)
  have hN : 2 * g ≤ G' g := by omega
  refine ⟨fun R _ c => (totalDegree_specialize_le c f).trans (hf.1.trans (by omega)), ?_⟩
  intro F _ _ c L hL hc
  have hB : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
  have hHouseLe : ∀ j, house (c j : F) ≤ Real.exp L := fun j => house_le_exp_of_log_house_le2 _ (hc j)
  refine ⟨fun a => logHouse_le_of_house_le_two_pow_mul2 _ hL hN ?_, fun x hx => logHouse_le_of_house_le_two_pow_mul2 _ hL hN ?_⟩
  · conv_lhs => rw [f.as_sum]
    unfold ArithmeticCore.V.QuotientClosure.specialize
    rw [map_sum, coeff_sum]
    push_cast
    refine (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans (weighted_coeff_sum_le_of_bounded hf hB))
    exact house_coeff_specialize_monomial_le3 c hB hHouseLe _ m a
  · have hcx : ∀ i, house ((Sum.elim c x i : 𝓞 F) : F) ≤ Real.exp L := by
      rintro (j | l)
      · exact hHouseLe j
      · exact house_le_exp_of_log_house_le2 _ (hx l)
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    push_cast
    refine (house_sum_le_sum_house _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans (weighted_coeff_sum_le_of_bounded hf hB))
    exact house_evalParamsVars_monomial_le3 c x hB hcx _ m

end ArithmeticCore.V.Vojta.TransferCertificate
