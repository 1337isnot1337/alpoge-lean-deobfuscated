/- Reading edition
Develops degree bounds for bivariate box polynomials and power series vanishing orders,
then combines nonvanishing of shifted series solutions to build an auxiliary polynomial
coprime to a given polynomial for huge primes.
-/

module
public import P.Consequences.A.AuxiliaryPolynomialHeightCriteria

@[expose] public section

namespace ArithmeticResults

open PowerSeries

private theorem boxPolynomial_eq_sum_monomial (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    bivariateOfCoeffs3 D b = ∑ k, MvPolynomial.monomial
      (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)) (b k) := by
  unfold bivariateOfCoeffs3
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, mul_one]

private theorem coeff_boxPolynomial (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (k : Fin (D + 1) × Fin (D + 1)) :
    (bivariateOfCoeffs3 D b).coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)) = b k := by
  rw [boxPolynomial_eq_sum_monomial, MvPolynomial.coeff_sum, Finset.sum_eq_single k]
  · simp [MvPolynomial.coeff_monomial]
  · intro k' _ hk'
    rw [MvPolynomial.coeff_monomial]
    refine ite_eq_right_iff.mpr fun h => ?_
    exfalso
    apply hk'
    have h0 : (k'.1 : ℕ) = k.1 := by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 : (k'.2 : ℕ) = k.2 := by simpa using congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem support_exponent_le2 (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (bivariateOfCoeffs3 D b).support) (i : Fin 2) : m i ≤ D := by
  classical
  rw [boxPolynomial_eq_sum_monomial] at hm
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  have hk' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hk)
  subst hk'
  have h1 := k.1.is_lt
  have h2 := k.2.is_lt
  fin_cases i <;> simp <;> omega

private theorem degreeOf_boxPolynomial_le (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ)
    (i : Fin 2) : (bivariateOfCoeffs3 D b).degreeOf i ≤ D :=
  MvPolynomial.degreeOf_le_iff.mpr fun _ hm => support_exponent_le2 D b hm i

private theorem totalDegree_boxPolynomial_le (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    (bivariateOfCoeffs3 D b).totalDegree ≤ 2 * D := by
  unfold bivariateOfCoeffs3
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
  have h3 := k.1.is_lt
  have h4 := k.2.is_lt
  omega

private theorem boxPolynomial_ne_zero {D : ℕ} {b : Fin (D + 1) × Fin (D + 1) → ℚ} (hb : b ≠ 0) :
    bivariateOfCoeffs3 D b ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hb
  intro h
  apply hk
  rw [← coeff_boxPolynomial D b k, h]
  simp

private theorem exists_box_coeffs {D : ℕ} {H : MvPolynomial (Fin 2) ℚ}
    (hH : ∀ i, H.degreeOf i ≤ D) : ∃ b, H = bivariateOfCoeffs3 D b := by
  refine ⟨fun k => H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)), ?_⟩
  ext m
  have hm : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
    ext i
    fin_cases i <;> simp
  by_cases h : m 0 ≤ D ∧ m 1 ≤ D
  · have := coeff_boxPolynomial D
      (fun k => H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ)))
      (⟨m 0, by omega⟩, ⟨m 1, by omega⟩)
    rw [hm]
    exact this.symm
  · have h1 : m ∉ H.support := fun hs => h ⟨(MvPolynomial.monomial_le_degreeOf 0 hs).trans (hH 0),
      (MvPolynomial.monomial_le_degreeOf 1 hs).trans (hH 1)⟩
    have h2 : m ∉ (bivariateOfCoeffs3 D fun k =>
        H.coeff (Finsupp.single 0 (k.1 : ℕ) + Finsupp.single 1 (k.2 : ℕ))).support := fun hs =>
      h ⟨support_exponent_le2 D _ hs 0, support_exponent_le2 D _ hs 1⟩
    rw [MvPolynomial.notMem_support_iff.mp h1, MvPolynomial.notMem_support_iff.mp h2]

private theorem degreeOf_zero_mul {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) : (f * g).degreeOf 0 = f.degreeOf 0 + g.degreeOf 0 := by
  rw [← MvPolynomial.natDegree_finSuccEquiv, ← MvPolynomial.natDegree_finSuccEquiv,
    ← MvPolynomial.natDegree_finSuccEquiv, map_mul, Polynomial.natDegree_mul]
  · exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv K 1).injective).mpr hf
  · exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv K 1).injective).mpr hg

private theorem degreeOf_mul_eq2 {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hf : f ≠ 0) (hg : g ≠ 0) (i : Fin 2) :
    (f * g).degreeOf i = f.degreeOf i + g.degreeOf i := by
  fin_cases i
  · exact degreeOf_zero_mul hf hg
  · have hr : ∀ q : MvPolynomial (Fin 2) K,
        q.degreeOf 1 = (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q).degreeOf 0 := by
      intro q
      have := MvPolynomial.degreeOf_rename_of_injective (p := q)
        (Equiv.swap (0 : Fin 2) 1).injective 1
      rw [Equiv.swap_apply_right] at this
      exact this.symm
    have hinj := MvPolynomial.rename_injective (R := K) _ (Equiv.swap (0 : Fin 2) 1).injective
    simp only [Fin.mk_one, Fin.isValue]
    rw [hr, hr f, hr g, map_mul]
    exact degreeOf_zero_mul ((map_ne_zero_iff _ hinj).mpr hf) ((map_ne_zero_iff _ hinj).mpr hg)

private theorem degreeOf_le_of_dvd {K : Type} [Field K] {f g : MvPolynomial (Fin 2) K}
    (hfg : f ∣ g) (hg : g ≠ 0) (i : Fin 2) : f.degreeOf i ≤ g.degreeOf i := by
  obtain ⟨t, rfl⟩ := hfg
  rw [degreeOf_mul_eq2 (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  omega

private theorem degreeOf_map_le {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : MvPolynomial (Fin 2) R) (i : Fin 2) :
    (MvPolynomial.map f q).degreeOf i ≤ q.degreeOf i := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.degreeOf_eq_sup]
  exact Finset.sup_mono (MvPolynomial.support_map_subset f q)

private theorem totalDegree_map_le {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (q : MvPolynomial (Fin 2) R) : (MvPolynomial.map f q).totalDegree ≤ q.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f q)

private theorem totalDegree_pos_of_irreducible {K : Type} [Field K] {q : MvPolynomial (Fin 2) K}
    (hq : Irreducible q) : 0 < q.totalDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
  apply hq.not_isUnit
  rw [h0]
  have hc : q.coeff 0 ≠ 0 := by
    intro hc
    rw [hc, map_zero] at h0
    exact hq.ne_zero h0
  exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

private theorem exists_split_coprime_part {K : Type} [Field K] (B : MvPolynomial (Fin 2) K) :
    ∀ F : MvPolynomial (Fin 2) K, F ≠ 0 →
      ∃ G H : MvPolynomial (Fin 2) K, ∃ n : ℕ, F = G * H ∧ G ∣ B ^ n ∧ IsRelPrime H B := by
  intro F
  induction hN : F.totalDegree using Nat.strong_induction_on generalizing F with
  | _ N ih =>
  intro hF
  by_cases hrel : IsRelPrime F B
  · exact ⟨1, F, 0, (one_mul F).symm, by simp, hrel⟩
  · obtain ⟨d, hdDvdF, hdDvdB, hdu⟩ : ∃ d, d ∣ F ∧ d ∣ B ∧ ¬ IsUnit d := by
      by_contra hNonzero
      apply hrel
      intro d hdDvdF hdDvdB
      by_contra hdu
      exact hNonzero ⟨d, hdDvdF, hdDvdB, hdu⟩
    have hDNeZero : d ≠ 0 := by
      rintro rfl
      exact hF (zero_dvd_iff.mp hdDvdF)
    obtain ⟨q, hq, hQDvd⟩ := WfDvdMonoid.exists_irreducible_factor hdu hDNeZero
    obtain ⟨F', rfl⟩ := hQDvd.trans hdDvdF
    have hF' : F' ≠ 0 := right_ne_zero_of_mul hF
    have hDegMul3 := MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hF'
    have hpos := totalDegree_pos_of_irreducible hq
    obtain ⟨G, H, n, hGH, hCoprimePart, hPowPart⟩ := ih F'.totalDegree (by omega) F' rfl hF'
    refine ⟨q * G, H, n + 1, by rw [hGH, mul_assoc], ?_, hPowPart⟩
    rw [pow_succ']
    exact mul_dvd_mul (hQDvd.trans hdDvdB) hCoprimePart

private theorem X_pow_dvd_of_mul_dvd {K : Type} [Field K] {g h : K⟦X⟧} {M N c : ℕ}
    (hgh : (X : K⟦X⟧) ^ M ∣ g * h) (hg : g ≠ 0) (hc : order g ≤ c) (hNM : N + c ≤ M) :
    (X : K⟦X⟧) ^ N ∣ h := by
  by_cases hh : h = 0
  · rw [hh]
    exact dvd_zero _
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  apply coeff_of_lt_order
  have h1 : (M : ℕ∞) ≤ order (g * h) := nat_le_order _ _ (PowerSeries.X_pow_dvd_iff.mp hgh)
  rw [order_mul] at h1
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hg)
  obtain ⟨e, he⟩ := ENat.ne_top_iff_exists.mp (order_eq_top.not.mpr hh)
  rw [← ha, ← he] at h1
  rw [← ha] at hc
  rw [← he]
  have h2 : M ≤ a + e := by exact_mod_cast h1
  have h3 : a ≤ c := by exact_mod_cast hc
  exact_mod_cast (by omega : m < e)

private theorem order_aeval_le_of_dvd_pow {K : Type} [Field K] {v : Fin 2 → K⟦X⟧}
    (hWitness : ∀ (A : MvPolynomial (Fin 2) K) (δ : ℕ), Irreducible A → (∀ i, A.degreeOf i ≤ δ) →
      (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ MvPolynomial.aeval v A → MvPolynomial.aeval v A = 0)
    {B' : MvPolynomial (Fin 2) K} (hB' : B' ≠ 0) {δ₀ : ℕ} (hδ₀ : ∀ i, B'.degreeOf i ≤ δ₀) (n : ℕ) :
    ∀ R : MvPolynomial (Fin 2) K, R ∣ B' ^ n → MvPolynomial.aeval v R ≠ 0 →
      order (MvPolynomial.aeval v R) ≤ (60 * δ₀ * R.totalDegree : ℕ) := by
  intro R
  induction hN : R.totalDegree using Nat.strong_induction_on generalizing R with
  | _ N ih =>
  intro hDvd hR
  have hRNeZero : R ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  by_cases hu : IsUnit R
  · have hcu := PowerSeries.isUnit_iff_constantCoeff.mp (hu.map (MvPolynomial.aeval v))
    have h0 : order (MvPolynomial.aeval v R) = 0 := by
      by_contra hNonzero
      exact hcu.ne_zero (order_ne_zero_iff_constCoeff_eq_zero.mp hNonzero)
    rw [h0]
    exact bot_le
  · obtain ⟨q, hq, s, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hu hRNeZero
    have hs0 : s ≠ 0 := right_ne_zero_of_mul hRNeZero
    rw [map_mul] at hR ⊢
    have hqEvalNe : MvPolynomial.aeval v q ≠ 0 := left_ne_zero_of_mul hR
    have hsEvalNe : MvPolynomial.aeval v s ≠ 0 := right_ne_zero_of_mul hR
    have hDegMul3 := MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hs0
    have hpos := totalDegree_pos_of_irreducible hq
    have hQDvdB : q ∣ B' :=
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq).dvd_of_dvd_pow
        (dvd_of_mul_right_dvd hDvd)
    have hDegreeOfQLe : ∀ i, q.degreeOf i ≤ δ₀ := fun i => (degreeOf_le_of_dvd hQDvdB hB' i).trans (hδ₀ i)
    have hδ : ∀ i, q.degreeOf i ≤ max (q.degreeOf 0) (q.degreeOf 1) := by
      intro i
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hqMaxDeg : max (q.degreeOf 0) (q.degreeOf 1) ≤ δ₀ := max_le (hDegreeOfQLe 0) (hDegreeOfQLe 1)
    have hMaxDegreeLeTotal : max (q.degreeOf 0) (q.degreeOf 1) ≤ q.totalDegree :=
      max_le (MvPolynomial.degreeOf_le_totalDegree q 0) (MvPolynomial.degreeOf_le_totalDegree q 1)
    have hOrderQBound : order (MvPolynomial.aeval v q) ≤
        (60 * max (q.degreeOf 0) (q.degreeOf 1) ^ 2 : ℕ) := by
      by_contra hlt
      rw [not_le] at hlt
      apply hqEvalNe
      apply hWitness q _ hq hδ
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      apply coeff_of_lt_order
      exact lt_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.mp hm) hlt
    have hInductionS := ih s.totalDegree (by omega) s rfl (dvd_of_mul_left_dvd hDvd) hsEvalNe
    rw [order_mul]
    refine (add_le_add hOrderQBound hInductionS).trans ?_
    rw [← Nat.cast_add, Nat.cast_le, ← hN, hDegMul3]
    have hsq : max (q.degreeOf 0) (q.degreeOf 1) ^ 2 ≤ δ₀ * q.totalDegree := by
      rw [sq]
      exact Nat.mul_le_mul hqMaxDeg hMaxDegreeLeTotal
    nlinarith

private theorem ne_zero_of_cm_param {K : Type} [Field K] [CharZero K] {p : ℕ} (hp : p.Prime)
    {j₀ : ℤ} {u : K} (h : isSpecialJPrimeSlope p j₀ u) : u ≠ 0 := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rintro rfl
  obtain ⟨a, b, θ, ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩⟩ := h
  · have h1 : ((a : K) + b * θ) ^ 4 = 0 := by
      rw [← hu]
      ring
    have h2 : (a : K) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
    have hab' : (a : K) ^ 2 + (b : K) ^ 2 = p := by exact_mod_cast hab
    apply hp0
    rw [← hab']
    linear_combination ((a : K) - b * θ) * h2 + (b : K) ^ 2 * hθ
  · have h1 : ((a : K) + b * θ) ^ 6 = 0 := by
      rw [← hu]
      ring
    have h2 : (a : K) + b * θ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h1
    have hab' : (a : K) ^ 2 - a * b + (b : K) ^ 2 = p := by exact_mod_cast hab
    apply hp0
    rw [← hab']
    linear_combination ((a : K) - b - b * θ) * h2 + (b : K) ^ 2 * hθ

private theorem map_aeval_eq_aeval_map2 {E L : Type} [Field E] [CharZero E] [Field L] [CharZero L]
    (ι : E →+* L) (v : Fin 2 → E⟦X⟧) (Q : MvPolynomial (Fin 2) ℚ) :
    PowerSeries.map ι (MvPolynomial.aeval v Q) =
      MvPolynomial.aeval (fun i => PowerSeries.map ι (v i)) Q := by
  have h : (PowerSeries.map ι).comp (algebraMap ℚ E⟦X⟧) = algebraMap ℚ L⟦X⟧ := Subsingleton.elim _ _
  induction Q using MvPolynomial.induction_on with
  | C q =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact RingHom.congr_fun h q
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

private theorem map_shifted_pair_eq {E L : Type} [Field E] [Field L] (ι : E →+* L) (j₀ : ℤ) (φ : E⟦X⟧) :
    (fun i => PowerSeries.map ι (![C (j₀ : E) + X, C (j₀ : E) + φ] i)) =
      ![C (j₀ : L) + X, C (j₀ : L) + PowerSeries.map ι φ] := by
  funext i
  fin_cases i <;> simp

private theorem aeval_ne_zero_via_complex_embedding (hCoeffFormula4 : AdaptedLiftCoefficientFormula) (hNotAlgebraic : AdaptedLiftLowDegreeNonvanishing)
    {p : ℕ} (hp : p.Prime) (hFiveLe7 : 5 ≤ p) {j₀ : ℤ} (hj : j₀ = 0 ∨ j₀ = 1728)
    {E : Type} [Field E] [CharZero E] (w : E) (hw : w ≠ 0) (complexEmbedding5 : E →+* ℂ)
    (hSpecial10 : isSpecialJPrimeSlope p j₀ (complexEmbedding5 w))
    {K : Type} [Field K] [CharZero K] (iota2 : E →+* K) {φ : K⟦X⟧} (hAdapted28 : IsNormalizedSchwarzianSolution (j₀ : K) (iota2 w) φ)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hQp : Q.degreeOf 1 ≤ p) :
    MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] Q ≠ 0 := by
  obtain ⟨P, -, hP⟩ := hCoeffFormula4 j₀ hj
  obtain ⟨ψ, hψ⟩ : ∃ ψ : E⟦X⟧, ∀ n, coeff n ψ =
      Polynomial.aeval w (P n) / ((6 * (3 * n + 1).factorial : ℕ) : E) ^ (100 * n) :=
    ⟨PowerSeries.mk _, fun n => coeff_mk _ _⟩
  have hcoe : ∀ (L : Type) [Field L] [CharZero L] (ι : E →+* L) (n : ℕ),
      coeff n (PowerSeries.map ι ψ) =
        Polynomial.aeval (ι w) (P n) / ((6 * (3 * n + 1).factorial : ℕ) : L) ^ (100 * n) := by
    intro L _ _ ι n
    rw [coeff_map, hψ, map_div₀, map_pow, map_natCast]
    congr 1
    exact (Polynomial.aeval_algHom_apply ι.toIntAlgHom w (P n)).symm
  have hNonzero : ∀ (L : Type) [Field L] [CharZero L] (n : ℕ),
      ((6 * (3 * n + 1).factorial : ℕ) : L) ^ (100 * n) ≠ 0 :=
    fun L _ _ n => pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))
  have hMapPsiEqPhi : PowerSeries.map iota2 ψ = φ := by
    have hc := (hP K (iota2 w) φ ((map_ne_zero iota2).mpr hw)).mp hAdapted28
    ext n
    rw [hcoe K iota2 n, div_eq_iff (hNonzero K n), ← hc n, mul_comm]
  have hMappedSeries : IsNormalizedSchwarzianSolution ((j₀ : ℤ) : ℂ) (complexEmbedding5 w) (PowerSeries.map complexEmbedding5 ψ) := by
    refine (hP ℂ (complexEmbedding5 w) _ ((map_ne_zero complexEmbedding5).mpr hw)).mpr fun n => ?_
    rw [hcoe ℂ complexEmbedding5 n, mul_div_cancel₀ _ (hNonzero ℂ n)]
  intro h0
  have hE : MvPolynomial.aeval ![C (j₀ : E) + X, C (j₀ : E) + ψ] Q = 0 := by
    apply PowerSeries.map_injective iota2 iota2.injective
    rw [map_zero, map_aeval_eq_aeval_map2, map_shifted_pair_eq, hMapPsiEqPhi, h0]
  have hC := congrArg (PowerSeries.map complexEmbedding5) hE
  rw [map_aeval_eq_aeval_map2, map_shifted_pair_eq, map_zero] at hC
  have hMapQNeZero : MvPolynomial.map (algebraMap ℚ ℂ) Q ≠ 0 := by
    simpa using (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective).ne hQ
  apply hNotAlgebraic p j₀ (complexEmbedding5 w) (PowerSeries.map complexEmbedding5 ψ) (MvPolynomial.map (algebraMap ℚ ℂ) Q) hp hFiveLe7 hSpecial10
    hMappedSeries hMapQNeZero ((degreeOf_map_le _ Q 1).trans hQp)
  rw [MvPolynomial.aeval_map_algebraMap]
  exact hC

private theorem aeval_shifted_solution_ne_zero (hCoeffFormula4 : AdaptedLiftCoefficientFormula) (hNotAlgebraic : AdaptedLiftLowDegreeNonvanishing)
    {p : ℕ} (hp : p.Prime) (hFiveLe7 : 5 ≤ p) {K : Type} [Field K] [CharZero K] {j₀ : ℤ} {u : K}
    {φ : K⟦X⟧} (hm : isSpecialJPrimeSlope p j₀ u) (hAdapted28 : IsNormalizedSchwarzianSolution (j₀ : K) u φ)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hQp : Q.degreeOf 1 ≤ p) :
    MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] Q ≠ 0 := by
  have hu := ne_zero_of_cm_param hp hm
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨a, b, θ, ⟨rfl, hθ, hab, hua⟩ | ⟨rfl, hθ, hab, hua⟩⟩ := hm
  · have hirr : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ) := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
      · have : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by
          compute_degree!
        rw [this]
        decide
      · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hx
        nlinarith [sq_nonneg x]
    have : Fact (Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) := ⟨hirr⟩
    have : CharZero (AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ _).injective
    let iota2 : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) →+* K :=
      AdjoinRoot.lift (algebraMap ℚ K) θ (by simpa using hθ)
    let complexEmbedding5 : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) →+* ℂ :=
      AdjoinRoot.lift (algebraMap ℚ ℂ) Complex.I (by simp)
    let w : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ) :=
      ((a : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) +
        (b : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) *
          AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) ^ 4 /
        (p : AdjoinRoot (Polynomial.X ^ 2 + 1 : Polynomial ℚ)) ^ 2
    have hEmbedEq6 : iota2 w = u := by
      simp only [w, iota2, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
        AdjoinRoot.lift_root]
      rw [← hua]
      field_simp
    have hw : w ≠ 0 := by
      intro h
      apply hu
      rw [← hEmbedEq6, h, map_zero]
    refine aeval_ne_zero_via_complex_embedding hCoeffFormula4 hNotAlgebraic hp hFiveLe7 (Or.inr rfl) w hw complexEmbedding5 ?_ iota2
      (hEmbedEq6 ▸ hAdapted28) hQ hQp
    refine ⟨a, b, Complex.I, Or.inl ⟨rfl, by simp, hab, ?_⟩⟩
    simp only [w, complexEmbedding5, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
      AdjoinRoot.lift_root]
    field_simp
  · have hirr : Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) := by
      refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
      · have : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ).natDegree = 2 := by
          compute_degree!
        rw [this]
        decide
      · simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one] at hx
        nlinarith [sq_nonneg (2 * x + 1)]
    have : Fact (Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) := ⟨hirr⟩
    have : CharZero (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ _).injective
    obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω ^ 2 + ω + 1 = 0 := by
      have h3 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
      refine ⟨Complex.exp (2 * Real.pi * Complex.I / 3), ?_⟩
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h3
      linear_combination h3
    let iota2 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) →+* K :=
      AdjoinRoot.lift (algebraMap ℚ K) θ (by simpa using hθ)
    let complexEmbedding5 : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) →+* ℂ :=
      AdjoinRoot.lift (algebraMap ℚ ℂ) ω (by simpa using hω)
    let w : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ) :=
      ((a : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) +
        (b : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) *
          AdjoinRoot.root (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) ^ 6 /
        (p : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℚ)) ^ 3
    have hEmbedEq6 : iota2 w = u := by
      simp only [w, iota2, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
        AdjoinRoot.lift_root]
      rw [← hua]
      field_simp
    have hw : w ≠ 0 := by
      intro h
      apply hu
      rw [← hEmbedEq6, h, map_zero]
    refine aeval_ne_zero_via_complex_embedding hCoeffFormula4 hNotAlgebraic hp hFiveLe7 (Or.inl rfl) w hw complexEmbedding5 ?_ iota2
      (hEmbedEq6 ▸ hAdapted28) hQ hQp
    refine ⟨a, b, ω, Or.inr ⟨rfl, hω, hab, ?_⟩⟩
    simp only [w, complexEmbedding5, map_div₀, map_pow, map_add, map_mul, map_intCast, map_natCast,
      AdjoinRoot.lift_root]
    field_simp

private def doubleExpTwo (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem large_bound_le_doubleExp (k : ℕ) (hk : 5 ≤ k) : 2 * 10 ^ 8 ≤ doubleExpTwo k := by
  unfold doubleExpTwo
  have h1 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 5 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 2 * 10 ^ 8 ≤ 2 ^ 2 ^ 5 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

private theorem large_bound_le_of_threshold {p : ℕ} (hp : hugePrimeThreshold ≤ p) : 2 * 10 ^ 8 ≤ p := by
  have h : hugePrimeThreshold = doubleExpTwo 160 := rfl
  rw [h] at hp
  have := large_bound_le_doubleExp 160 (by norm_num)
  omega

theorem exists_coprime_auxiliary_polynomial : CoprimeVanishingPolynomialExists := by
  intro hCoeffFormula4 hNotAlgebraic hMult hNondeg hMapEq p B hp hpc hB hBDegree
  have hPSize := large_bound_le_of_threshold hpc
  obtain ⟨A, -, hA⟩ := hMapEq hCoeffFormula4 hNondeg p (2 * 10 ^ 8) (8 * 10 ^ 15) hp hpc (by norm_num)
    (by norm_num)
  obtain ⟨b, hbNe25, hBKernel⟩ : ∃ b : Fin (2 * 10 ^ 8 + 1) × Fin (2 * 10 ^ 8 + 1) → ℚ,
      b ≠ 0 ∧ Matrix.mulVec (A.map (Int.cast : ℤ → ℚ)) b = 0 := by
    have hKerNeBot := LinearMap.ker_ne_bot_of_finrank_lt
      (f := (A.map (Int.cast : ℤ → ℚ)).mulVecLin) (by
        rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
        simp only [Fintype.card_prod, Fintype.card_fin]
        norm_num)
    obtain ⟨b, hb, hbNe25⟩ := (Submodule.ne_bot_iff _).mp hKerNeBot
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb
    exact ⟨b, hbNe25, hb⟩
  have hF0 := boxPolynomial_ne_zero hbNe25
  have hBCondition := (hA b).mp hBKernel
  obtain ⟨G, H, n, hFactorization8, hCoprimePart, hPowPart⟩ :=
    exists_split_coprime_part B (bivariateOfCoeffs3 (2 * 10 ^ 8) b) hF0
  have hGNeZero : G ≠ 0 := left_ne_zero_of_mul (hFactorization8 ▸ hF0)
  have hGDvd : G ∣ bivariateOfCoeffs3 (2 * 10 ^ 8) b := ⟨H, hFactorization8⟩
  have hHDvd : H ∣ bivariateOfCoeffs3 (2 * 10 ^ 8) b := ⟨G, by rw [hFactorization8, mul_comm]⟩
  obtain ⟨b', hb'⟩ := exists_box_coeffs fun i =>
    (degreeOf_le_of_dvd hHDvd hF0 i).trans (degreeOf_boxPolynomial_le _ b i)
  refine ⟨b', ?_, hb' ▸ hPowPart⟩
  rw [← hb']
  intro K _ _ j₀ u φ hm hAdapted28
  have hEvalFactorization := hBCondition K j₀ u φ hm hAdapted28
  rw [hFactorization8, map_mul] at hEvalFactorization
  have hDegreeGOneLeP : G.degreeOf 1 ≤ p :=
    ((degreeOf_le_of_dvd hGDvd hF0 1).trans (degreeOf_boxPolynomial_le _ b 1)).trans hPSize
  have hGK := aeval_shifted_solution_ne_zero hCoeffFormula4 hNotAlgebraic hp (by omega) hm hAdapted28 hGNeZero hDegreeGOneLeP
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, ⟨h, -⟩ | ⟨h, -⟩⟩ := hm
    · exact Or.inr h
    · exact Or.inl h
  have hu := ne_zero_of_cm_param hp hm
  have hB' : MvPolynomial.map (algebraMap ℚ K) B ≠ 0 := by
    simpa using (MvPolynomial.map_injective _ (algebraMap ℚ K).injective).ne hB
  have hAevalShifted : MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ]
      (MvPolynomial.map (algebraMap ℚ K) G) ≠ 0 := by
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hGK
  have hMultiplicityBound := order_aeval_le_of_dvd_pow (fun A δ hA hδ => hMult K j₀ u φ A δ hj hu hAdapted28 hA hδ) hB'
    (δ₀ := 10 ^ 5) (fun i => ((degreeOf_map_le _ B i).trans (hBDegree i).le)) n
    (MvPolynomial.map (algebraMap ℚ K) G)
    (by rw [← map_pow]; exact map_dvd _ hCoprimePart) hAevalShifted
  rw [MvPolynomial.aeval_map_algebraMap] at hMultiplicityBound
  have hMapGTotalDegree : (MvPolynomial.map (algebraMap ℚ K) G).totalDegree ≤ 2 * (2 * 10 ^ 8) :=
    ((totalDegree_map_le _ G).trans (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hGDvd hF0)).trans
      (totalDegree_boxPolynomial_le _ b)
  refine X_pow_dvd_of_mul_dvd hEvalFactorization hGK (hMultiplicityBound.trans (Nat.cast_le.mpr
    (Nat.mul_le_mul_left _ hMapGTotalDegree))) ?_
  norm_num

end ArithmeticResults
