/- Reading edition
Relates the valuation of an integer at a finite place to ideal membership, shows a power
of the place ideal divides the different ideal, and bounds a weighted sum of log absolute
norms by log discriminant when the corresponding ideal product divides the different. It
then bounds the Galois-averaged weighted sum over an arbitrary finite set of primes. The
weight is smaller only at places where both the parameter and the parameter minus one are
units. The bound is the logarithmic radical term plus log discriminant over degree.
Name warning: `hNonzero` in the prime uniqueness lemma means the two primes differ, not
that anything is nonzero. Elsewhere the same name does bind a nonvanishing statement.
-/

import P.ExplicitBounds.G.GaloisLocalGlobalStatements

section

noncomputable section
namespace ArithBounds.Construction6
open NumberField IsDedekindDomain
section Lemmas
variable {F : Type} [Field F] [NumberField F]

private theorem valuation_lt_one_iff_mem2 (P : FinitePlace3 F) (r : 𝓞 F) :
    P.valuation F (algebraMap (𝓞 F) F r) < 1 ↔ r ∈ P.asIdeal := by
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]

private theorem eq_of_valuation_lt_one_iff {P P' : FinitePlace3 F}
    (h : ∀ y : F, P.valuation F y < 1 ↔ P'.valuation F y < 1) : P = P' := by
  ext r
  rw [← valuation_lt_one_iff_mem2, ← valuation_lt_one_iff_mem2, h]

private theorem valuation_natCast_eq_exp (P : FinitePlace3 F) {q : ℕ} (hq : q ≠ 0) :
    P.valuation F (q : F) = WithZero.exp (-negLogValuation P (q : F)) := by
  unfold negLogValuation
  rw [neg_neg, WithZero.exp_log]
  exact (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hq)

private theorem ord_natCast_nonneg (P : FinitePlace3 F) {q : ℕ} (hq : q ≠ 0) : 0 ≤ negLogValuation P (q :
    F) := by
  have h : P.valuation F (q : F) ≤ 1 := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_le_one P _
  rw [valuation_natCast_eq_exp P hq, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private theorem one_le_ord_of_mem (P : FinitePlace3 F) {q : ℕ} (hq : q ≠ 0)
    (hmem : (q : 𝓞 F) ∈ P.asIdeal) : 1 ≤ negLogValuation P (q : F) := by
  rw [← valuation_lt_one_iff_mem2, map_natCast, valuation_natCast_eq_exp P hq,
    ← WithZero.exp_zero, WithZero.exp_lt_exp] at hmem
  omega

private theorem pow_ord_dvd_span (P : FinitePlace3 F) {q : ℕ} (hq : q ≠ 0) :
    P.asIdeal ^ (negLogValuation P (q : F)).toNat ∣ Ideal.span {(q : 𝓞 F)} := by
  have hWitness : P.valuation F (q : F) = P.intValuation (q : 𝓞 F) := by
    rw [← map_natCast (algebraMap (𝓞 F) F) q, HeightOneSpectrum.valuation_of_algebraMap]
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_dvd, ← hWitness, valuation_natCast_eq_exp P hq,
    Int.toNat_of_nonneg (ord_natCast_nonneg P hq)]

private theorem pow_ord_sub_one_dvd_different (P : FinitePlace3 F) {q : ℕ} (hq : q.Prime) :
    P.asIdeal ^ ((negLogValuation P (q : F)).toNat - 1) ∣ differentIdeal ℤ (𝓞 F) := by
  have : (Ideal.span {(q : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  refine pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(q : ℤ)}) P.asIdeal _
    (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) ?_
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact pow_ord_dvd_span P hq.ne_zero

private theorem prime_eq_of_mem_ideal {P : FinitePlace3 F} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqMemIdeal : (q : 𝓞 F) ∈ P.asIdeal) (hrMemIdeal : (r : 𝓞 F) ∈ P.asIdeal) : q = r := by
  by_contra hNonzero
  obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.mpr
    ((Nat.coprime_primes hq hr).mpr hNonzero)).map (Int.castRingHom (𝓞 F))
  apply P.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left u hqMemIdeal) (P.asIdeal.mul_mem_left v hrMemIdeal)

private theorem finite_valuation_ne_one {y : F} (hy : y ≠ 0) :
    {v : FinitePlace3 F | v.valuation F y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) y).union
    (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹)).subset fun v hWitness => ?_
  rcases (Ne.lt_or_gt hWitness) with h | h
  · right
    change 1 < v.valuation F y⁻¹
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff _).mpr hy, h⟩
  · exact Or.inl h

private theorem finset_sum_bad_log_le_finsum {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (U : Finset (FinitePlace3 F)) :
    ∑ v ∈ U, (if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then
        Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      ∑ᶠ (v : FinitePlace3 F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
  classical
  have hfin : {v : FinitePlace3 F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    (finite_valuation_ne_one hx0).union (finite_valuation_ne_one (sub_ne_zero.mpr hx1))
  change _ ≤ ∑ᶠ v ∈ {v : FinitePlace3 F | v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}, _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hWitness => ?_)
    fun v _ _ => Real.log_natCast_nonneg _
  simpa using (Finset.mem_filter.mp hWitness).2

theorem isCoprime_pow_of_ne2 {P P' : FinitePlace3 F} (h : P ≠ P') (a b : ℕ) :
    IsCoprime (P.asIdeal ^ a) (P'.asIdeal ^ b) :=
  P.isCoprime_pow_of_ne P' h a b

theorem sum_mul_log_norm_le_log_abs_discr {ι : Type} (T : Finset ι) (Q : ι → FinitePlace3 F) (k : ι → ℕ)
    (hdvd : (∏ a ∈ T, (Q a).asIdeal ^ k a) ∣ differentIdeal ℤ (𝓞 F)) :
    ∑ a ∈ T, (k a : ℝ) * Real.log (Ideal.absNorm (Q a).asIdeal) ≤ Real.log |(discr F : ℝ)| := by
  have hpos : ∀ a, 0 < Ideal.absNorm (Q a).asIdeal := fun a =>
    Nat.pos_of_ne_zero fun h => (Q a).ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hle : ∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a ≤ (discr F).natAbs := by
    have h := map_dvd Ideal.absNorm hdvd
    rw [NumberField.absNorm_differentIdeal F (𝓞 F), map_prod] at h
    simp only [map_pow] at h
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero F)) h
  have hNormProdPos : (0 : ℝ) < ((∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun a _ => pow_pos (hpos a) _)
  calc ∑ a ∈ T, (k a : ℝ) * Real.log (Ideal.absNorm (Q a).asIdeal)
      = Real.log ((∏ a ∈ T, Ideal.absNorm (Q a).asIdeal ^ k a : ℕ) : ℝ) := by
        rw [Nat.cast_prod, Real.log_prod fun a _ => by exact_mod_cast (pow_pos (hpos a) _).ne']
        simp [Real.log_pow]
    _ ≤ Real.log ((discr F).natAbs : ℝ) := Real.log_le_log hNormProdPos (by exact_mod_cast hle)
    _ = Real.log |(discr F : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]

private def ramificationWeight (x : F) (q : ℕ) (P : FinitePlace3 F) : ℝ :=
  if P.valuation F x = 1 ∧ P.valuation F (x - 1) = 1 then 1 - 1 / (negLogValuation P (q : F) : ℝ) else 1

private theorem ramificationWeight_mul_ord (x : F) (q : ℕ) (P : FinitePlace3 F) (he : 1 ≤ negLogValuation
    P (q : F)) :
    ramificationWeight x q P * (negLogValuation P (q : F) : ℝ) =
      (((negLogValuation P (q : F)).toNat - 1 : ℕ) : ℝ) +
        if P.valuation F x ≠ 1 ∨ P.valuation F (x - 1) ≠ 1 then 1 else 0 := by
  have hcast : (((negLogValuation P (q : F)).toNat - 1 : ℕ) : ℝ) = (negLogValuation P (q : F) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have hNonzero : (negLogValuation P (q : F) : ℝ) ≠ 0 :=
      by exact_mod_cast (show negLogValuation P (q : F) ≠ 0 by omega)
  rw [hcast, ramificationWeight]
  split_ifs with h₁ h₂ h₂
  · tauto
  · rw [sub_mul, one_div, inv_mul_cancel₀ hNonzero]
    ring
  · ring
  · tauto

end Lemmas

theorem ramified_prime_sum_bound : RamifiedPrimeSumBound := by
  intro hFiberCountInput L F _ _ _ _ _ σ w x P S hw hx0 hx1 hP
  classical
  have hn : (0 : ℝ) < Module.finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have hN : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := Nat.cast_pos.mpr Nat.card_pos
  have hqMemPlaceIdeal : ∀ (q : Nat.Primes) (g : L ≃ₐ[ℚ] L), ((q : ℕ) : 𝓞 F) ∈ (P q g).asIdeal := by
    intro q g
    rw [← valuation_lt_one_iff_mem2, map_natCast, hP q g, map_natCast σ, map_natCast g,
      ← map_natCast (algebraMap (𝓞 L) L), valuation_lt_one_iff_mem2]
    exact (hw q).2
  set W : Nat.Primes → FinitePlace3 F → ℝ := fun q b =>
    ramificationWeight x (q : ℕ) b * (negLogValuation b ((q : ℕ) : F) : ℝ) * Real.log (Ideal.absNorm
        b.asIdeal)
  have step : ∀ q : Nat.Primes,
      (∑ᶠ g : L ≃ₐ[ℚ] L, ramificationWeight x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) *
          Module.finrank ℚ F =
        Nat.card (L ≃ₐ[ℚ] L) * ∑ b ∈ Finset.univ.image (P q), W q b := by
    intro q
    rw [finsum_eq_sum_of_fintype,
      Finset.sum_comp (fun b => ramificationWeight x (q : ℕ) b * Real.log ((q : ℕ) : ℝ)) (P q),
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.mp hb
    have hcard : (Nat.card {g : L ≃ₐ[ℚ] L //
        ∀ y : F, (P q g₀).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1} : ℝ) =
        ((Finset.univ.filter fun g => P q g = P q g₀).card : ℝ) := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun g => P q g = P q g₀) fun g =>
          ⟨fun h => eq_of_valuation_lt_one_iff fun y => (hP q g y).trans (h y).symm,
            fun h => by rw [← h]; exact hP q g⟩),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [nsmul_eq_mul, ← hcard]
    linear_combination ramificationWeight x (q : ℕ) (P q g₀) *
      hFiberCountInput L F σ (w q) q (P q g₀) (hw q) (hqMemPlaceIdeal q g₀)
  set T := S.sigma fun q => Finset.univ.image (P q)
  have hPrimeMemIdeal : ∀ a ∈ T, ((a.1 : ℕ) : 𝓞 F) ∈ a.2.asIdeal := by
    intro a ha
    obtain ⟨g, -, hg⟩ := Finset.mem_image.mp (Finset.mem_sigma.mp ha).2
    exact hg ▸ hqMemPlaceIdeal a.1 g
  have hinj : Set.InjOn (fun a : (_ : Nat.Primes) × FinitePlace3 F => a.2) T := by
    intro a ha b hb (h : a.2 = b.2)
    exact Sigma.ext (Subtype.ext (prime_eq_of_mem_ideal a.1.2 b.1.2 (hPrimeMemIdeal a ha)
      (h ▸ hPrimeMemIdeal b hb))) (heq_of_eq h)
  have hA := sum_mul_log_norm_le_log_abs_discr T
      (fun a => a.2) (fun a => (negLogValuation a.2 ((a.1 : ℕ) : F)).toNat - 1)
    (Finset.prod_dvd_of_coprime
      (fun a ha b hb hab => isCoprime_pow_of_ne2 (fun h => hab (hinj ha hb h)) _ _)
      fun (a : (_ : Nat.Primes) × FinitePlace3 F) _ => pow_ord_sub_one_dvd_different a.2 a.1.2)
  have hB := (Finset.sum_image (f := fun v : FinitePlace3 F =>
    if v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1 then Real.log (Ideal.absNorm v.asIdeal)
      else 0) hinj).symm.trans_le (finset_sum_bad_log_le_finsum hx0 hx1 _)
  have hsum : ∑ q ∈ S, ∑ b ∈ Finset.univ.image (P q), W q b ≤ Real.log |(discr F : ℝ)| +
      ∑ᶠ (v : FinitePlace3 F) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        Real.log (Ideal.absNorm v.asIdeal) := by
    refine (Finset.sum_sigma S (fun q => Finset.univ.image (P q))
      fun a => W a.1 a.2).symm.trans_le (le_of_eq_of_le (Finset.sum_congr rfl fun a ha => ?_)
      (Finset.sum_add_distrib.trans_le (add_le_add hA hB)))
    simp only [W]
    rw [ramificationWeight_mul_ord x _ _ (one_le_ord_of_mem _ a.1.2.ne_zero (hPrimeMemIdeal a ha))]
    split_ifs <;> ring
  change (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L,
      ramificationWeight x (q : ℕ) (P q g) * Real.log ((q : ℕ) : ℝ)) / (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≤
    StatementData.logarithmicRadical2 x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F
  rw [StatementData.logarithmicRadical2, ← add_div, div_le_div_iff₀ hN hn, Finset.sum_mul,
    Finset.sum_congr rfl fun q _ => step q, ← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hN.le

end ArithBounds.Construction6
