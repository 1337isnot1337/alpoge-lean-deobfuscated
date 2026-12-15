/- Reading edition
Builds integer polynomials with small coefficients avoiding primes above q, defines
explicit degree and height constants, proves them primitive recursive, and shows they
dominate the required height bounds.
-/

module
public import P.AbelianHeights.N.NumberFieldComputableBoundInputs
public import P.AbelianHeights.P.PrimeAvoidingIntegerCombinations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField Height MvPolynomial IsDedekindDomain Module

private lemma coeff_prod_one_sub_pow_bounds {ι : Type} (M : ℕ) (hM : 1 ≤ M) (T : Finset ι) :
    (∀ m, |(((∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m : ℤ) : ℝ)| ≤ 1) ∧
      ∀ m j, j ∉ T → m j ≠ 0 → (∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun m => ?_, fun m j _ hm => ?_⟩
    · simp only [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    · simp only [Finset.prod_empty, coeff_one]
      rw [ite_eq_right_iff]
      rintro rfl
      exact absurd rfl hm
  | insert a T haSpec ih =>
    obtain ⟨hb, hs⟩ := ih
    rw [Finset.prod_insert haSpec]
    set p := ∏ j ∈ T, (1 - X j ^ M : MvPolynomial ι ℤ)
    have key : ∀ m, ((1 - X a ^ M) * p).coeff m =
        p.coeff m - if Finsupp.single a M ≤ m then p.coeff (m - Finsupp.single a M) else 0 := by
      intro m
      rw [sub_mul, one_mul, coeff_sub, mul_comm, X_pow_eq_monomial, coeff_mul_monomial']
      simp
    refine ⟨fun m => ?_, fun m j hj hm => ?_⟩
    · rw [key]
      split_ifs with h
      · have hMNe : m a ≠ 0 := by
          have := h a
          simp only [Finsupp.single_eq_same] at this
          omega
        rw [hs m a haSpec hMNe, zero_sub]
        push_cast
        rw [abs_neg]
        exact hb _
      · simpa using hb m
    · rw [key]
      have hjNeA : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      have hJNotMem : j ∉ T := fun h => hj (Finset.mem_insert_of_mem h)
      rw [hs m j hJNotMem hm]
      split_ifs with h
      · rw [hs _ j hJNotMem]
        · simp
        · simpa [Finsupp.single_apply, Ne.symm hjNeA] using hm
      · simp

private lemma exists_nonvanishing_mod_prime_poly (d g : ℕ) (ι : Type) [Fintype ι] (L : Type)
    [Field L] [NumberField L] (hL : finrank ℚ L ≤ d) (ω : ι → 𝓞 L) (q : ℕ) (hq : q.Prime)
    (hqLe9 : q ≤ d)
    (hω : ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal → ∃ f, ω f ∉ w.asIdeal) :
    ∃ Φ : ι → MvPolynomial ι ℤ,
      (∀ f, (Φ f).totalDegree ≤ (Fintype.card ι + 1) * ((g + 1) * (d ^ d).factorial)) ∧
        (∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ 1) ∧
        ∀ w : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ w.asIdeal →
          ∑ f, aeval ω (Φ f) * ω f ^ g ∉ w.asIdeal := by
  classical
  set M := (g + 1) * (d ^ d).factorial with hM
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hGLeM : g ≤ M := le_trans (Nat.le_succ g) (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
  set σ := Fintype.equivFin ι
  let Φ : ι → MvPolynomial ι ℤ := fun f =>
    X f ^ (M - g) * ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - X j ^ M)
  refine ⟨Φ, fun f => ?_, fun f m => ?_, fun w hw => ?_⟩
  ·
    have h1 : ∀ j, (1 - X j ^ M : MvPolynomial ι ℤ).totalDegree ≤ M := fun j =>
      (totalDegree_sub _ _).trans (by simp)
    calc (Φ f).totalDegree
        ≤ (X f ^ (M - g) : MvPolynomial ι ℤ).totalDegree +
            (∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - X j ^ M :
              MvPolynomial ι ℤ)).totalDegree := totalDegree_mul _ _
      _ ≤ M + Fintype.card ι * M := by
          gcongr
          · rw [totalDegree_X_pow]
            omega
          · refine (totalDegree_finsetProd _ _).trans ?_
            refine (Finset.sum_le_card_nsmul _ _ M fun j _ => h1 j).trans ?_
            rw [smul_eq_mul]
            gcongr
            exact Finset.card_filter_le _ _
      _ = (Fintype.card ι + 1) * M := by ring
  ·
    obtain ⟨hb, -⟩ :=
      coeff_prod_one_sub_pow_bounds M hM1 (Finset.univ.filter (fun j => σ j < σ f))
    change |(((X f ^ (M - g) * ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f),
      (1 - X j ^ M : MvPolynomial ι ℤ)).coeff m : ℤ) : ℝ)| ≤ 1
    rw [mul_comm, X_pow_eq_monomial, coeff_mul_monomial']
    split_ifs
    · simpa using hb _
    · simp
  ·
    intro hmem
    set F := 𝓞 L ⧸ w.asIdeal
    let _ : Field F := Ideal.Quotient.field w.asIdeal
    let _ : Fintype F := Fintype.ofFinite F
    set π := Ideal.Quotient.mk w.asIdeal
    have hcard : Fintype.card F ≤ d ^ d := by
      have hdvd : ((Ideal.absNorm w.asIdeal : ℕ) : ℤ) ∣ Algebra.norm ℤ (q : 𝓞 L) :=
        Ideal.absNorm_dvd_norm_of_mem hw
      rw [show (q : 𝓞 L) = algebraMap ℤ (𝓞 L) (q : ℤ) by simp, Algebra.norm_algebraMap,
        RingOfIntegers.rank] at hdvd
      have hNormDvd : Ideal.absNorm w.asIdeal ∣ q ^ finrank ℚ L := by exact_mod_cast hdvd
      have hpos : 0 < q ^ finrank ℚ L := pow_pos hq.pos _
      have habs : Ideal.absNorm w.asIdeal = Fintype.card F := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      rw [← habs]
      calc Ideal.absNorm w.asIdeal ≤ q ^ finrank ℚ L := Nat.le_of_dvd hpos hNormDvd
        _ ≤ q ^ d := Nat.pow_le_pow_right hq.pos hL
        _ ≤ d ^ d := Nat.pow_le_pow_left hqLe9 d
    have hPowM : ∀ a : F, a ≠ 0 → a ^ M = 1 := by
      intro a ha
      have h1 : a ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
      have h2 : 1 < Fintype.card F := Fintype.one_lt_card
      have hCardDvd : Fintype.card F - 1 ∣ M :=
        (Nat.dvd_factorial (by omega) (by omega)).trans (Dvd.intro_left _ rfl)
      obtain ⟨k, hk⟩ := hCardDvd
      rw [hk, pow_mul, h1, one_pow]
    obtain ⟨f₀, hf₀, hMinSpec⟩ :=
      (Finset.univ.filter (fun f => ω f ∉ w.asIdeal)).exists_min_image σ
        (by obtain ⟨f, hf⟩ := hω w hw; exact ⟨f, by simp [hf]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₀ hMinSpec
    have hbelow : ∀ j, σ j < σ f₀ → π (ω j) = 0 := by
      intro j hj
      rw [Ideal.Quotient.eq_zero_iff_mem]
      by_contra hValAux3
      exact absurd (hMinSpec j hValAux3) (not_le.mpr hj)
    have hPowOne : π (ω f₀) ^ M = 1 := hPowM _ (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
    have hsum : π (∑ f, aeval ω (Φ f) * ω f ^ g) = 1 := by
      have hValLe7 : ∀ f, π (aeval ω (Φ f) * ω f ^ g) = π (ω f) ^ M *
          ∏ j ∈ Finset.univ.filter (fun j => σ j < σ f), (1 - π (ω j) ^ M) := by
        intro f
        simp only [Φ, map_mul, map_pow, map_prod, map_sub, map_one, aeval_X]
        rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hGLeM]
      rw [map_sum, Finset.sum_eq_single f₀]
      · rw [hValLe7, hPowOne, one_mul]
        refine Finset.prod_eq_one fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hbelow j hj, zero_pow (by omega), sub_zero]
      · intro f _ hf
        rw [hValLe7]
        rcases lt_or_gt_of_ne (σ.injective.ne hf) with h | h
        · rw [hbelow f h, zero_pow (by omega), zero_mul]
        · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := f₀) (by simp [h]) ?_)
          rw [hPowOne, sub_self]
      · simp
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem] at hsum
    exact zero_ne_one hsum

def degreeBound31 (N : ℕ) : ℕ := (N + 1) * ((N + 1) * (N ^ N).factorial)

def heightConstant5 (N : ℕ) : ℕ :=
  (N + 1) * (degreeBound31 N + 1) ^ N *
    (N * (degreeBound31 N + 1) + N + 3 + degreeBound31 N) + N

private lemma degree_le_degreeBound {N d g k : ℕ} (hd : d ≤ N) (hg : g ≤ N)
    (hk : k ≤ N) : (k + 1) * ((g + 1) * (d ^ d).factorial) ≤ degreeBound31 N := by
  have h1 : d ^ d ≤ N ^ N := by
    rcases Nat.eq_zero_or_pos d with rfl | hdNonneg
    · rcases Nat.eq_zero_or_pos N with rfl | hNNonneg10
      · simp
      · simpa using Nat.one_le_pow N N hNNonneg10
    · calc d ^ d ≤ N ^ d := Nat.pow_le_pow_left hd d
        _ ≤ N ^ N := Nat.pow_le_pow_right (by omega) hd
  have h2 := Nat.factorial_le h1
  unfold degreeBound31
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h2)

private lemma primrec_nat_pow5 : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨a, n⟩ := p
  dsimp only
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

private lemma primrec_factorial6 : Primrec Nat.factorial := by
  have h : Primrec fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => rw [Nat.factorial_succ, ← ih]

private lemma primrec_degreeBound2 : Primrec degreeBound31 := by
  have hsucc : Primrec fun N : ℕ => N + 1 := Primrec.succ
  have h : Primrec fun N : ℕ => (N + 1) * ((N + 1) * (N ^ N).factorial) :=
    Primrec.nat_mul.comp hsucc (Primrec.nat_mul.comp hsucc
      (primrec_factorial6.comp (primrec_nat_pow5.comp Primrec.id Primrec.id)))
  exact h.of_eq fun N => rfl

theorem computable_heightConstant3 : Computable heightConstant5 := by
  have hE := primrec_degreeBound2
  have hsucc : Primrec fun N : ℕ => N + 1 := Primrec.succ
  have hPrimrec : Primrec fun N : ℕ => degreeBound31 N + 1 := Primrec.succ.comp hE
  have hP : Primrec fun N : ℕ => (degreeBound31 N + 1) ^ N :=
    primrec_nat_pow5.comp hPrimrec Primrec.id
  have hX : Primrec fun N : ℕ =>
      N * (degreeBound31 N + 1) + N + 3 + degreeBound31 N :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp Primrec.id hPrimrec) Primrec.id) (Primrec.const 3)) hE
  have h : Primrec fun N : ℕ => (N + 1) * (degreeBound31 N + 1) ^ N *
      (N * (degreeBound31 N + 1) + N + 3 + degreeBound31 N) + N :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hsucc hP) hX) Primrec.id
  exact (h.of_eq fun N => rfl).to_comp

private lemma heightConstant_dominates {N k g D₀ : ℕ}
    (hD0Eq : degreeBound31 N = D₀)
    (hk : k ≤ N) (hg : g ≤ N) :
    (g : ℝ) ≤ heightConstant5 N ∧
      (k + 1) * ((D₀ : ℝ) + 1) ^ k * (k * Real.log (D₀ + 1) + Real.log ((N : ℝ) + 1)) +
        Real.log k ≤ heightConstant5 N ∧
      2 * (k + 1) * ((D₀ : ℝ) + 1) ^ k ≤ heightConstant5 N ∧
      (k + 1) * ((D₀ : ℝ) + 1) ^ k * D₀ + g ≤ heightConstant5 N := by
  have hNNonneg10 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD0 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg D₀
  have hKLe : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hGLe : (g : ℝ) ≤ N := by exact_mod_cast hg
  set a : ℝ := ((D₀ : ℝ) + 1) ^ k with ha
  set β : ℝ := k * Real.log (D₀ + 1) + Real.log ((N : ℝ) + 1) with hβ
  set P : ℝ := ((D₀ : ℝ) + 1) ^ N with hP
  have hP0 : 0 ≤ P := by positivity
  have hOneLeA9 : 1 ≤ a := one_le_pow₀ (by linarith)
  have hALeP : a ≤ P := pow_le_pow_right₀ (by linarith) hk
  have hProdNonneg : 0 ≤ ((N : ℝ) + 1) * P := by positivity
  have hBetaNonneg7 : 0 ≤ β := by
    have : 0 ≤ Real.log ((D₀ : ℝ) + 1) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    positivity
  have hF : (heightConstant5 N : ℝ) =
      (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N := by
    rw [hP, ← hD0Eq]
    unfold heightConstant5
    push_cast
    ring
  have hBetaLe : β ≤ N * ((D₀ : ℝ) + 1) + (N + 1) := by
    have h1 : Real.log ((D₀ : ℝ) + 1) ≤ (D₀ : ℝ) + 1 := Real.log_le_self (by linarith)
    have h2 : Real.log ((N : ℝ) + 1) ≤ N + 1 := Real.log_le_self (by linarith)
    have h3 : (k : ℝ) * Real.log ((D₀ : ℝ) + 1) ≤ N * ((D₀ : ℝ) + 1) :=
      mul_le_mul hKLe h1 (Real.log_nonneg (by linarith)) hNNonneg10
    rw [hβ]
    linarith
  have hka : (k + 1) * a ≤ (N + 1) * P := mul_le_mul (by linarith) hALeP (by linarith) (by linarith)
  rw [hF]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 0 ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) := by positivity
    linarith
  · have h1 : (k + 1) * a * β ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + (N + 1)) :=
      mul_le_mul hka hBetaLe hBetaNonneg7 hProdNonneg
    have h2 : Real.log k ≤ N := (Real.log_le_self (Nat.cast_nonneg k)).trans hKLe
    have h3 : 0 ≤ (N + 1) * P * (2 + D₀) := by positivity
    have h4 : (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N =
        (N + 1) * P * (N * ((D₀ : ℝ) + 1) + (N + 1)) + (N + 1) * P * (2 + D₀) + N := by ring
    linarith
  · have h1 : 2 * (k + 1) * a ≤ (N + 1) * P * 2 := by nlinarith
    have h3 : 0 ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 1 + D₀) := by positivity
    have h4 : (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N =
        (N + 1) * P * 2 + (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 1 + D₀) + N := by ring
    linarith
  · have h1 : (k + 1) * a * D₀ ≤ (N + 1) * P * D₀ := mul_le_mul_of_nonneg_right hka hD0
    have h3 : 0 ≤ (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3) := by positivity
    have h4 : (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3 + D₀) + N =
        (N + 1) * P * D₀ + (N + 1) * P * (N * ((D₀ : ℝ) + 1) + N + 3) + N := by ring
    linarith

theorem heightConstant_bound_holds : PrimeIntegralBezoutWith heightConstant5 := by
  classical
  intro N d g ι _ hDLe hgEq hkLe L _ _ hL ω S hOmega hint hprim
  set D₀ : ℕ := degreeBound31 N with hD0Eq
  set k : ℕ := Fintype.card ι with hk
  have hFactorialLe : (k + 1) * ((g + 1) * (d ^ d).factorial) ≤ D₀ :=
    degree_le_degreeBound hDLe hgEq hkLe
  set c : ℝ := N + 1 with hc
  set a : ℝ := ((D₀ : ℝ) + 1) ^ k with ha
  set β : ℝ := k * Real.log (D₀ + 1) + Real.log c with hβ
  have hNNonneg10 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hD0 : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg D₀
  have hc1 : 1 ≤ c := by rw [hc]; linarith
  have hOneLeA9 : 1 ≤ a := one_le_pow₀ (by linarith)
  have hBetaNonneg7 : 0 ≤ β := by
    have : 0 ≤ Real.log ((D₀ : ℝ) + 1) := Real.log_nonneg (by linarith)
    have : 0 ≤ Real.log c := Real.log_nonneg hc1
    positivity
  have hLogKNonneg : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  have hSpec := heightConstant_dominates (D₀ := D₀) hD0Eq.symm hkLe hgEq
  set constVal : ℝ := (heightConstant5 N : ℝ) with hCK2
  have hGLeConst : (g : ℝ) ≤ constVal := hSpec.1
  have hA1 : (k + 1) * a * β + Real.log k ≤ constVal := hSpec.2.1
  have hA2 : 2 * (k + 1) * a ≤ constVal := hSpec.2.2.1
  have hLinearLe : (k + 1) * a * D₀ + g ≤ constVal := hSpec.2.2.2
  have hConstNonneg : 0 ≤ constVal := Nat.cast_nonneg _
  clear hSpec
  set n : ℝ := (finrank ℚ L : ℝ) with hn
  have hNNonneg : 0 ≤ n := Nat.cast_nonneg _
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hswap : ∀ y : L, logHeight ![(1 : L), y] = logHeight₁ y := fun y => by
    rw [logHeight_swap, logHeight₁_eq_logHeight]
  simp only [hswap]
  set T : ℝ := ∑ f, logHeight₁ (ω f) with hT
  have hTNonneg : 0 ≤ T := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  let ω' : ι → 𝓞 L := fun f => ⟨ω f, hint f⟩
  have hOmegaCoe : ∀ f, algebraMap (𝓞 L) L (ω' f) = ω f := fun _ => rfl
  rcases S.eq_empty_or_nonempty with rfl | hS
  ·
    obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp hOmega
    have hf₀' : ω f₀ ≠ 0 := by simpa using hf₀
    let A : ι → L := Pi.single f₀ (ω f₀ ^ g)⁻¹
    refine ⟨A, ?_, by simp, fun f => ?_⟩
    · rw [Fintype.sum_eq_single f₀ (fun f hf => by simp [A, hf])]
      simpa [A] using inv_mul_cancel₀ (pow_ne_zero g hf₀')
    · have hA : logHeight₁ (A f) ≤ g * T := by
        by_cases hf : f = f₀
        · subst hf
          rw [show A f = (ω f ^ g)⁻¹ by simp [A], logHeight₁_inv, logHeight₁_pow]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ _))
            (Nat.cast_nonneg g)
        · rw [show A f = 0 by simp [A, hf], logHeight₁_zero]
          positivity
      simp only [Finset.sum_empty, zero_add, mul_one]
      have h1 : (g : ℝ) * T ≤ constVal * T := mul_le_mul_of_nonneg_right hGLeConst hTNonneg
      have h2 : 0 ≤ constVal * Real.log |(discr L : ℝ)| := mul_nonneg hConstNonneg hδ
      have h3 : 0 ≤ constVal * n := mul_nonneg hConstNonneg hNNonneg
      have h4 : constVal * (T + Real.log |(discr L : ℝ)| + n) =
          constVal * T + constVal * Real.log |(discr L : ℝ)| + constVal * n := by ring
      linarith
  have hPrimeMem : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      ∃ f, ω' f ∉ w.asIdeal := by
    intro q hq w hw
    obtain ⟨f, hf⟩ := hprim q hq w hw
    refine ⟨f, ?_⟩
    rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L), hOmegaCoe]
    exact hf
  have key : ∀ q ∈ S, ∃ Φ : ι → MvPolynomial ι ℤ, (∀ f, (Φ f).totalDegree ≤ D₀) ∧
      (∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ c) ∧
      ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        ∑ f, aeval ω' (Φ f) * ω' f ^ g ∉ w.asIdeal := by
    intro q hq
    by_cases hqLe9 : (q : ℕ) ≤ d
    · obtain ⟨Φ, h1, h2, h3⟩ :=
        exists_nonvanishing_mod_prime_poly d g ι L hL ω' q q.prop hqLe9 (hPrimeMem q hq)
      exact ⟨Φ, fun f => (h1 f).trans hFactorialLe, fun f m => (h2 f m).trans hc1, h3⟩
    · obtain ⟨l, hl, hw⟩ :=
        exists_small_nonvanishing_combination d g ι L hL ω' q q.prop (not_le.mp hqLe9) (hPrimeMem q hq)
      refine ⟨fun f => MvPolynomial.C (l f : ℤ),
        fun f => by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, fun f m => ?_,
        fun w hqw => by simpa using hw w hqw⟩
      rw [MvPolynomial.coeff_C]
      split_ifs
      · rw [hc]
        push_cast
        rw [abs_of_nonneg (by positivity)]
        have : (l f : ℝ) ≤ N := by exact_mod_cast (hl f).trans hDLe
        linarith
      · simp only [Int.cast_zero, abs_zero]
        linarith
  choose! termPoly hDegLe17 hPhiCont hConj6 using key
  obtain ⟨e, he1, he0, hESpec⟩ := exists_crt_idempotents S
  set Φ : ι → MvPolynomial ι ℤ := fun f => ∑ q ∈ S, MvPolynomial.C (e q) * termPoly q f with hΦ
  set B : ι → 𝓞 L := fun f => aeval ω' (Φ f) with hB
  set x : 𝓞 L := ∑ f, B f * ω' f ^ g with hx
  set X : Nat.Primes → 𝓞 L := fun q => ∑ f, aeval ω' (termPoly q f) * ω' f ^ g with hX
  have hXSum : x = ∑ q ∈ S, (e q : 𝓞 L) * X q := by
    simp only [hx, hB, hΦ, hX, map_sum, map_mul, MvPolynomial.aeval_C, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun f _ => ?_
    simp [mul_assoc]
  have hxw : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      x ∉ w.asIdeal := by
    intro q hq w hw hQMem
    apply hConj6 q hq w hw
    have hsplit : x = X q + ((e q - 1 : ℤ) : 𝓞 L) * X q +
        ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [hXSum, ← Finset.add_sum_erase S _ hq]
      push_cast
      ring
    have hDvdMem : ∀ z : ℤ, ((q : ℕ) : ℤ) ∣ z → (z : 𝓞 L) ∈ w.asIdeal := by
      rintro z ⟨t, rfl⟩
      push_cast
      exact w.asIdeal.mul_mem_right _ hw
    have h1 : ((e q - 1 : ℤ) : 𝓞 L) * X q ∈ w.asIdeal :=
      w.asIdeal.mul_mem_right _ (hDvdMem _ (he1 q hq))
    have h2 : ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p ∈ w.asIdeal :=
      w.asIdeal.sum_mem fun p hp => w.asIdeal.mul_mem_right _
        (hDvdMem _ (he0 p (Finset.mem_of_mem_erase hp) q hq (Finset.ne_of_mem_erase hp).symm))
    have h3 : X q = x - ((e q - 1 : ℤ) : 𝓞 L) * X q - ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [hsplit]
      ring
    change X q ∈ w.asIdeal
    rw [h3]
    exact w.asIdeal.sub_mem (w.asIdeal.sub_mem hQMem h1) h2
  obtain ⟨q₀, hq₀⟩ := hS
  obtain ⟨w₀, hw₀⟩ := exists_prime_above2 L q₀ q₀.prop
  have hx0 : x ≠ 0 := fun h => hxw q₀ hq₀ w₀ hw₀ (h ▸ w₀.asIdeal.zero_mem)
  set xField : L := algebraMap (𝓞 L) L x with hxL
  have hXNe : xField ≠ 0 := by
    rw [hxL, ← map_zero (algebraMap (𝓞 L) L)]
    exact (FaithfulSMul.algebraMap_injective (𝓞 L) L).ne hx0
  refine ⟨fun f => algebraMap (𝓞 L) L (B f) / xField, ?_, ?_, fun f => ?_⟩
  · have hsum : ∑ f, algebraMap (𝓞 L) L (B f) / xField * ω f ^ g = xField / xField := by
      rw [hxL, hx, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, hOmegaCoe]
      ring
    rw [hsum, div_self hXNe]
  · intro f q hq w hw
    have hValOne : w.valuation L xField = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr (hxw q hq w hw)
    rw [map_div₀, hValOne, div_one]
    exact w.valuation_le_one _
  set primeProd : ℝ := ∏ p ∈ S, ((p : ℕ) : ℝ) with hPBound
  set sq : ℝ := ∑ p ∈ S, Real.log ((p : ℕ) : ℝ) with hsq
  have hp1 : ∀ p : Nat.Primes, (1 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p => by
    exact_mod_cast p.prop.one_lt.le
  have hProdCast : primeProd = ((∏ p ∈ S, (p : ℕ) : ℕ) : ℝ) := by
    rw [hPBound]
    push_cast
    rfl
  have hPowCardLe : 2 ^ S.card ≤ ∏ p ∈ S, (p : ℕ) :=
    Finset.pow_card_le_prod S _ 2 fun p _ => p.prop.two_le
  have hOneLeProd : 1 ≤ primeProd := by
    rw [hProdCast]
    exact_mod_cast (Nat.one_le_two_pow).trans hPowCardLe
  have hLogProd : Real.log primeProd = sq := by
    rw [hPBound, Real.log_prod]
    exact fun p _ => by linarith [hp1 p]
  have hSqNonneg : 0 ≤ sq := Finset.sum_nonneg fun p _ => Real.log_nonneg (hp1 p)
  have hDegLe : ∀ f, (Φ f).totalDegree ≤ D₀ := fun f => by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun q hq => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hDegLe17 q hq f
  have hcoeff : ∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ primeProd * primeProd * c := fun f m => by
    have hCoeffSum : (Φ f).coeff m = ∑ q ∈ S, e q * (termPoly q f).coeff m := by
      simp only [hΦ, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    rw [hCoeffSum]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hValLe7 : ∀ q ∈ S, |(e q : ℝ) * ((termPoly q f).coeff m : ℝ)| ≤ primeProd * c := fun q hq => by
      rw [abs_mul]
      have he : |(e q : ℝ)| ≤ primeProd := by
        rw [abs_of_nonneg (by exact_mod_cast (hESpec q hq).1), hPBound]
        exact_mod_cast (hESpec q hq).2
      exact mul_le_mul he (hPhiCont q hq f m) (abs_nonneg _) (by linarith)
    refine (Finset.sum_le_sum hValLe7).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.card : ℝ) ≤ primeProd := by
      rw [hProdCast]
      exact_mod_cast (Nat.lt_two_pow_self).le.trans hPowCardLe
    have : 0 ≤ primeProd * c := by positivity
    nlinarith
  have hOneLeMul : 1 ≤ primeProd * primeProd * c := by
    have : 1 ≤ primeProd * primeProd := one_le_mul_of_one_le_of_one_le hOneLeProd hOneLeProd
    nlinarith
  set R : ℝ := a * (n * (k * Real.log (D₀ + 1) + Real.log (primeProd * primeProd * c)) + D₀ * T) with hR
  have hHeightB : ∀ f, logHeight₁ (algebraMap (𝓞 L) L (B f)) ≤ R := fun f => by
    have hBEval : algebraMap (𝓞 L) L (B f) = aeval ω (Φ f) := by
      rw [hB, ← MvPolynomial.aeval_algebraMap_apply]
      rfl
    rw [hBEval]
    exact log_height_aeval_le_of_degree_coeff_bounds ω (Φ f) D₀ (primeProd * primeProd * c) (hDegLe f) (hcoeff f) hOneLeMul
  have hxh : logHeight₁ xField ≤ n * Real.log k + (k * R + g * T) := by
    have hxs : xField = ∑ f, algebraMap (𝓞 L) L (B f) * ω f ^ g := by
      rw [hxL, hx, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, hOmegaCoe]
    rw [hxs]
    refine (logHeight₁_sum_le _ _).trans ?_
    rw [totalWeight_eq_finrank, Finset.card_univ, ← hk, ← hn]
    gcongr
    refine (Finset.sum_le_sum fun f _ => (logHeight₁_mul_le _ _).trans
      (add_le_add (hHeightB f) (logHeight₁_pow (ω f) g).le)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hk, nsmul_eq_mul,
      ← Finset.mul_sum]
  have hQuotHeight : logHeight₁ (algebraMap (𝓞 L) L (B f) / xField) ≤
      R + (n * Real.log k + (k * R + g * T)) := by
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    exact add_le_add (hHeightB f) hxh
  refine hQuotHeight.trans ?_
  rw [hR, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), hLogProd]
  have hNSqNonneg : 0 ≤ n * sq := mul_nonneg hNNonneg hSqNonneg
  calc _ = ((k + 1) * a * β + Real.log k) * n + (2 * (k + 1) * a) * (n * sq) +
        ((k + 1) * a * D₀ + g) * T := by rw [hβ]; ring
    _ ≤ constVal * n + constVal * (n * sq) + constVal * T := by
        gcongr
    _ ≤ constVal * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) := by
        have := mul_nonneg hConstNonneg hδ
        have : constVal * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) =
            constVal * n + constVal * (n * sq) + constVal * T + constVal * Real.log |(discr L : ℝ)| := by ring
        linarith

theorem exists_computable_height_bound2 : ComputablePrimeBezout :=
  ⟨heightConstant5, computable_heightConstant3, heightConstant_bound_holds⟩

end ArithmeticCore.AbelianHeights2
