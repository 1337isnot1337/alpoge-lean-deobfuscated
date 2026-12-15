/- Reading edition
Computes the ramification exponent of the residue prime, proves it is positive, and shows
its predecessor power divides the different ideal. This bounds the summed correction terms
by the different.
-/

import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4
open scoped Classical

namespace correction_sum_holds

open IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

def ex (P : PrimeUniformizerData F) (l : FinitePlace F) : ℕ :=
  multiplicity l.maximalIdeal.asIdeal (Ideal.span {((P.p l : ℕ) : 𝓞 F)})

lemma one_lt_absNorm_place (l : FinitePlace F) : (1 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm l.maximalIdeal

lemma prime_mul_norm_pow_eq_one (P : PrimeUniformizerData F) (l : FinitePlace F) :
    l (P.p l : F) * (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ^ ex P l = 1 := by
  have hx : ((P.p l : ℕ) : 𝓞 F) ≠ 0 := by exact_mod_cast (P.prime l).ne_zero
  have := FinitePlace.apply_mul_absNorm_pow_eq_one l hx
  simpa [ex] using this

lemma one_le_ex3 (P : PrimeUniformizerData F) (l : FinitePlace F) : 1 ≤ ex P l := by
  by_contra h
  have h0 : ex P l = 0 := by omega
  have := prime_mul_norm_pow_eq_one P l
  rw [h0, pow_zero, mul_one] at this
  have := P.lt l
  linarith

lemma eq_ex_sub_one_mul_log_abs_norm (P : PrimeUniformizerData F) (l : FinitePlace F) :
    P.ramificationIndex l = ((ex P l - 1 : ℕ) : ℝ) * logAbsNorm l := by
  have hN : (1 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := one_lt_absNorm_place l
  have hAbsNormPos : (0 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal := by linarith
  have hp := prime_mul_norm_pow_eq_one P l
  have hm := one_le_ex3 P l
  have hPlaceEqInvPow : l (P.p l : F) = ((Ideal.absNorm l.maximalIdeal.asIdeal : ℝ) ^ ex P l)⁻¹ :=
    eq_inv_of_mul_eq_one_left hp
  have hExpNegEqInvNorm : Real.exp (-logAbsNorm l) = (Ideal.absNorm l.maximalIdeal.asIdeal : ℝ)⁻¹ := by
    rw [logAbsNorm, Real.exp_neg, Real.exp_log hAbsNormPos]
  obtain ⟨k, hk⟩ : ∃ k, ex P l = k + 1 := ⟨ex P l - 1, by omega⟩
  unfold PrimeUniformizerData.ramificationIndex
  rw [map_div₀, P.size l, hExpNegEqInvNorm, hPlaceEqInvPow, hk, Nat.add_sub_cancel, logAbsNorm, ← Real.log_pow]
  congr 1
  rw [pow_succ]
  field_simp

lemma pow_pred_dvd_different (P : PrimeUniformizerData F) (l : FinitePlace F) :
    l.maximalIdeal.asIdeal ^ (ex P l - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  have : Fact (P.p l).Prime := ⟨P.prime l⟩
  refine pow_sub_one_dvd_differentIdeal (A := ℤ) (p := Ideal.span {((P.p l : ℕ) : ℤ)})
    _ _ ?_ ?_
  · simp [(P.prime l).ne_zero]
  · rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact pow_multiplicity_dvd _ _

end correction_sum_holds

theorem correction_sum_holds : CorrectionSumFact := by
  intro F _ _ P
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hS : (Function.support P.ramificationIndex).Finite := by
    have hfin := Ideal.finite_factors (R := 𝓞 F) (I := differentIdeal ℤ (𝓞 F)) hD
    refine (hfin.preimage FinitePlace.maximalIdeal_injective.injOn).subset ?_
    intro l hl
    simp only [Function.mem_support, Set.mem_preimage, Set.mem_ofPred_eq] at hl ⊢
    rw [correction_sum_holds.eq_ex_sub_one_mul_log_abs_norm] at hl
    have h1 : correction_sum_holds.ex P l - 1 ≠ 0 := by
      intro h; apply hl; simp [h]
    exact (dvd_pow_self _ h1).trans (correction_sum_holds.pow_pred_dvd_different P l)
  refine ⟨hS, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hS.coe_toFinset.symm.subset]
  set s := hS.toFinset
  have hIdealProdDvd : (∏ l ∈ s, l.maximalIdeal.asIdeal ^ (correction_sum_holds.ex P l - 1)) ∣
      differentIdeal ℤ (𝓞 F) := by
    refine Finset.prod_dvd_of_coprime ?_ (fun l _ => correction_sum_holds.pow_pred_dvd_different P l)
    intro a _ b _ hab
    refine IsCoprime.pow ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne a.maximalIdeal.isMaximal b.maximalIdeal.isMaximal
      (fun h => hab (FinitePlace.maximalIdeal_injective
        (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)))
  have hn : Ideal.absNorm (∏ l ∈ s, l.maximalIdeal.asIdeal ^ (correction_sum_holds.ex P l - 1)) ∣
      (discr F).natAbs := by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hIdealProdDvd)
  rw [map_prod] at hn
  simp only [map_pow] at hn
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) hn
  have hpos : ∀ l : FinitePlace F, (0 : ℝ) < Ideal.absNorm l.maximalIdeal.asIdeal :=
    fun l => by linarith [correction_sum_holds.one_lt_absNorm_place l]
  have hsum : ∑ l ∈ s, P.ramificationIndex l = Real.log (((∏ l ∈ s,
      Ideal.absNorm l.maximalIdeal.asIdeal ^ (correction_sum_holds.ex P l - 1) : ℕ) : ℝ)) := by
    push_cast
    rw [Real.log_prod]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [correction_sum_holds.eq_ex_sub_one_mul_log_abs_norm, Real.log_pow, logAbsNorm]
    · intro l _
      exact pow_ne_zero _ (hpos l).ne'
  rw [hsum, logAbsDiscriminant2]
  have hd : (((discr F).natAbs : ℕ) : ℝ) = |(discr F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hd]
  apply Real.log_le_log
  · push_cast
    exact Finset.prod_pos fun l _ => pow_pos (hpos l) _
  · exact_mod_cast hle

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
