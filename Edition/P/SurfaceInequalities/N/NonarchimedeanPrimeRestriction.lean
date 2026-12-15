/- Reading edition
Shows algebraic integers have nonarchimedean absolute value at most one, that elements
below one form a prime ideal, and computes absolute values via uniformizer powers, proving
a restriction fact.
-/

import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4
open scoped Classical

namespace restriction_place_holds

theorem abs_le_one_of_is_integral2 {K : Type*} [Field K] (f : AbsoluteValue K ℝ)
    (hf : IsNonarchimedean f) {x : K} (hx : IsIntegral ℤ x) : f x ≤ 1 := by
  obtain ⟨p, hm, hp⟩ := hx
  by_contra h
  push_neg at h
  have hAevalZero : Polynomial.aeval x p = 0 := by rwa [Polynomial.aeval_def]
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at hAevalZero
  have hxm : x ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i • x ^ i :=
    eq_neg_of_add_eq_zero_right hAevalZero
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · rw [h0] at hAevalZero
    simp at hAevalZero
  obtain ⟨b, hb, hle⟩ := hf.finset_image_add_of_nonempty (g := fun i => p.coeff i • x ^ i)
    (Finset.nonempty_range_iff.mpr hpos.ne')
  have hc : f (p.coeff b : K) ≤ 1 :=
    hf.apply_intCast_le_one (map_zero_le f 1) (map_one f) (map_neg_eq_map f)
  have h1 : f (x ^ p.natDegree) ≤ f x ^ b := by
    rw [hxm, AbsoluteValue.map_neg]
    refine hle.trans ?_
    simp only [zsmul_eq_mul, map_mul, map_pow]
    calc f (p.coeff b : K) * f x ^ b ≤ 1 * f x ^ b :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (f.nonneg x) _)
      _ = f x ^ b := one_mul _
  have h2 : f x ^ b < f x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.mp hb)
  rw [map_pow] at h1
  linarith

variable {F : Type} [Field F] [NumberField F]

def idealOfAbsLtOne (f : AbsoluteValue F ℝ) (hf : IsNonarchimedean f) (hle : ∀ y : 𝓞 F, f y ≤ 1) :
    Ideal (𝓞 F) where
  carrier := {y | f y < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact lt_of_le_of_lt (hf _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
    calc f c * f a ≤ 1 * f a := mul_le_mul_of_nonneg_right (hle c) (f.nonneg _)
      _ < 1 := by rw [one_mul]; exact ha

theorem smallIdeal_isPrime (f : AbsoluteValue F ℝ) (hf : IsNonarchimedean f)
    (hle : ∀ y : 𝓞 F, f y ≤ 1) : (idealOfAbsLtOne f hf hle).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one]
    show ¬ f ((1 : 𝓞 F) : F) < 1
    simp
  mem_or_mem' {a b} hab := by
    show f a < 1 ∨ f b < 1
    have hab' : f a * f b < 1 := by
      have : f ((a * b : 𝓞 F) : F) < 1 := hab
      simpa using this
    by_contra h
    push_neg at h
    have : 1 ≤ f a * f b := by nlinarith
    linarith

theorem exists_mul_eq_uniformizer_pow_mul (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {π : 𝓞 F}
    (hπ : π ∈ P.asIdeal) (hPiNotSq2 : π ∉ P.asIdeal ^ 2) {x : 𝓞 F} (hx : x ≠ 0) :
    ∃ (k : ℕ) (s z : 𝓞 F), s ∉ P.asIdeal ∧ z ∉ P.asIdeal ∧ s * x = π ^ k * z := by
  classical
  have hex : ∃ n, x ∉ P.asIdeal ^ n := by
    by_contra h
    push_neg at h
    have hm : x ∈ ⨅ n : ℕ, P.asIdeal ^ n := Submodule.mem_iInf _ |>.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P.asIdeal P.isPrime.ne_top] at hm
    exact hx ((Submodule.mem_bot _).mp hm)
  have hN : x ∉ P.asIdeal ^ Nat.find hex := Nat.find_spec hex
  have hFindNeZero : Nat.find hex ≠ 0 := by
    intro h
    apply hN
    rw [h, pow_zero]
    simp
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hFindNeZero
  have hxk : x ∈ P.asIdeal ^ k := by
    by_contra h
    exact Nat.find_min hex (by omega : k < Nat.find hex) h
  rw [hk] at hN
  have hdvd : P.asIdeal ∣ Ideal.span {π} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  obtain ⟨J, hJEq⟩ := hdvd
  have hJP : ¬ J ≤ P.asIdeal := by
    intro h
    apply hPiNotSq2
    have : Ideal.span {π} ≤ P.asIdeal ^ 2 := by
      rw [hJEq, pow_two]
      exact Ideal.mul_mono_right h
    exact this (Ideal.mem_span_singleton_self π)
  have hJPowNotLe : ¬ J ^ k ≤ P.asIdeal := fun h => hJP (Ideal.IsPrime.le_of_pow_le h)
  obtain ⟨s, hsMem, hsP⟩ := Set.not_subset.mp hJPowNotLe
  have hsx : s * x ∈ Ideal.span {π ^ k} := by
    have : J ^ k * P.asIdeal ^ k = Ideal.span {π ^ k} := by
      rw [← mul_pow, mul_comm, ← hJEq, Ideal.span_singleton_pow]
    rw [← this]
    exact Ideal.mul_mem_mul hsMem hxk
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hsx
  refine ⟨k, s, z, hsP, fun hMem => ?_, by rw [← hz, mul_comm]⟩
  have hmem : s * x ∈ P.asIdeal ^ (k + 1) := by
    rw [← hz, pow_succ']
    exact Ideal.mul_mem_mul hMem (Ideal.pow_mem_pow hπ k)
  rcases Ideal.IsPrime.mul_mem_pow _ hmem with h | h
  · exact hsP h
  · exact hN h

theorem abs_eq_pow_of_mul_eq_pow_mul (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (f : AbsoluteValue F ℝ)
    (hle : ∀ y : 𝓞 F, f y ≤ 1) (hlt : ∀ y : 𝓞 F, f y < 1 ↔ y ∈ P.asIdeal)
    {π x s z : 𝓞 F} {k : ℕ} (hs : s ∉ P.asIdeal) (hz : z ∉ P.asIdeal)
    (h : s * x = π ^ k * z) :
    f x = f π ^ k := by
  have h1 : ∀ y : 𝓞 F, y ∉ P.asIdeal → f y = 1 := fun y hy =>
    le_antisymm (hle y) (not_lt.mp fun h' => hy ((hlt y).mp h'))
  have := congrArg (fun y : 𝓞 F => f (y : F)) h
  push_cast at this
  simp only [map_mul, map_pow] at this
  rw [h1 s hs, h1 z hz] at this
  simpa using this

end restriction_place_holds

theorem restriction_place_holds : FinitePlaceRestriction := by
  intro F _ _ _ v hvSpec ⟨n, hnNeZero, hn⟩
  let w : AbsoluteValue F ℝ := v.comp (algebraMap F Qbar).injective
  have hw : ∀ a : F, w a = v (up a) := fun a => rfl
  have hNonarch : IsNonarchimedean w := fun a b => by
    simp only [hw, map_add]
    exact hvSpec _ _
  have hle : ∀ y : 𝓞 F, w y ≤ 1 := fun y =>
    restriction_place_holds.abs_le_one_of_is_integral2 w hNonarch (RingOfIntegers.isIntegral_coe y)
  have hprime := restriction_place_holds.smallIdeal_isPrime w hNonarch hle
  have hRestrNeBot : restriction_place_holds.idealOfAbsLtOne w hNonarch hle ≠ ⊥ := by
    intro h
    have hmem : (n : 𝓞 F) ∈ restriction_place_holds.idealOfAbsLtOne w hNonarch hle := by
      show w ((n : 𝓞 F) : F) < 1
      rw [hw]
      simpa using hn
    rw [h, Submodule.mem_bot] at hmem
    exact hnNeZero (by exact_mod_cast hmem)
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨_, hprime, hRestrNeBot⟩
  let l : FinitePlace F := FinitePlace.mk P
  have hLtOneIff : ∀ y : 𝓞 F, w y < 1 ↔ y ∈ P.asIdeal := fun y => Iff.rfl
  have hll : ∀ y : 𝓞 F, l.1 y ≤ 1 := fun y => FinitePlace.norm_le_one F P y
  have hlt : ∀ y : 𝓞 F, l.1 y < 1 ↔ y ∈ P.asIdeal := fun y =>
    FinitePlace.norm_lt_one_iff_mem F P y
  obtain ⟨π, hPiMem, hPiNotSq2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P.asIdeal P.ne_bot
    P.isPrime.ne_top 1
  rw [pow_one] at hPiMem
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    exact hPiNotSq2 (Submodule.zero_mem _)
  have hPiNeZeroF : (π : F) ≠ 0 := by exact_mod_cast hPiNeZero
  have hWPiBounds : 0 < w π ∧ w π < 1 := ⟨w.pos hPiNeZeroF, (hLtOneIff π).mpr hPiMem⟩
  have hLPiBounds : 0 < l.1 π ∧ l.1 π < 1 := ⟨l.1.pos hPiNeZeroF, (hlt π).mpr hPiMem⟩
  have key : ∀ a : F, l.1 a < 1 → w a < 1 := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
    have hdNeZero : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at ha0
    obtain ⟨exponentC, sc, zc, hcScale, hcInput, hc⟩ := restriction_place_holds.exists_mul_eq_uniformizer_pow_mul P hPiMem hPiNotSq2 hc0
    obtain ⟨exponentD, sd, hdScale, hsD, hZAux, hDegreeLe⟩ := restriction_place_holds.exists_mul_eq_uniformizer_pow_mul P hPiMem hPiNotSq2 hdNeZero
    have lc := restriction_place_holds.abs_eq_pow_of_mul_eq_pow_mul P l.1 hll hlt hcScale hcInput hc
    have ld := restriction_place_holds.abs_eq_pow_of_mul_eq_pow_mul P l.1 hll hlt hsD hZAux hDegreeLe
    have hValue := restriction_place_holds.abs_eq_pow_of_mul_eq_pow_mul P w hle hLtOneIff hcScale hcInput hc
    have wd := restriction_place_holds.abs_eq_pow_of_mul_eq_pow_mul P w hle hLtOneIff hsD hZAux hDegreeLe
    rw [map_div₀, lc, ld, div_lt_one (pow_pos hLPiBounds.1 _)] at ha
    have hk : exponentD < exponentC := (pow_lt_pow_iff_right_of_lt_one₀ hLPiBounds.1 hLPiBounds.2).mp ha
    rw [map_div₀, hValue, wd, div_lt_one (pow_pos hWPiBounds.1 _)]
    exact pow_lt_pow_right_of_lt_one₀ hWPiBounds.1 hWPiBounds.2 hk
  have hnt : l.1.IsNontrivial := ⟨π, hPiNeZeroF, hLPiBounds.2.ne⟩
  have heq := AbsoluteValue.isEquiv_of_lt_one_imp hnt key
  obtain ⟨c, hc, hRpowEq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq
  exact ⟨l, hvSpec, c, hc, fun a => (congrFun hRpowEq a).symm⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
