/- Reading edition
Uses prime ideal divisibility, prescribed valuation congruences and logarithmic norm
estimates to construct bounded triples with specified orders at selected finite places.
-/

import P.Arithmetic.S.SlopeOnePeriodConstructionStatements
import P.NumberFields.L.LogHouseProductAndNormBoundsPart2
import P.NumberFields.N.NormalizedLogNormIdentitiesPart2
import P.NumberFields.N.NumberFieldHeightRecursionProperties

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.One
open NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

namespace FinitePlaceTripleReduction

variable {F : Type} [Field F] [NumberField F]

theorem mem_prime_pow_iff_le_valuation (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (k : ℕ) :
    z ∈ v.asIdeal ^ k ↔ k ≤ primeMultiplicity2 v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, primeMultiplicity2]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity

theorem prime_multiplicity_mul3 (v : HeightOneSpectrum (𝓞 F)) {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) :
    primeMultiplicity2 v (x * z) = primeMultiplicity2 v x + primeMultiplicity2 v z := by
  have hxz : x * z ≠ 0 := mul_ne_zero hx hz
  apply le_antisymm
  · by_contra h
    push_neg at h
    have h1 : x * z ∈ v.asIdeal ^ (primeMultiplicity2 v x + primeMultiplicity2 v z + 1) := (mem_prime_pow_iff_le_valuation v hxz _).2 h
    have hx1 : x ∉ v.asIdeal ^ (primeMultiplicity2 v x + 1) := fun hm => by
      have := (mem_prime_pow_iff_le_valuation v hx _).1 hm; omega
    have hZNotMem : z ∉ v.asIdeal ^ (primeMultiplicity2 v z + 1) := fun hm => by
      have := (mem_prime_pow_iff_le_valuation v hz _).1 hm; omega
    have hp := HeightOneSpectrum.prime v
    rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton] at h1
    have hxs : ¬ v.asIdeal ^ (primeMultiplicity2 v x + 1) ∣ Ideal.span {x} := fun hd => hx1 (Ideal.dvd_span_singleton.1 hd)
    have hzs : ¬ v.asIdeal ^ (primeMultiplicity2 v z + 1) ∣ Ideal.span {z} := fun hd => hZNotMem (Ideal.dvd_span_singleton.1 hd)
    have hxd : v.asIdeal ^ primeMultiplicity2 v x ∣ Ideal.span {x} := Ideal.dvd_span_singleton.2 ((mem_prime_pow_iff_le_valuation v hx _).2 le_rfl)
    have hPowDvd : v.asIdeal ^ primeMultiplicity2 v z ∣ Ideal.span {z} := Ideal.dvd_span_singleton.2 ((mem_prime_pow_iff_le_valuation v hz _).2 le_rfl)
    obtain ⟨A, hA⟩ := hxd
    obtain ⟨B, hB⟩ := hPowDvd
    rw [hA, hB, show primeMultiplicity2 v x + primeMultiplicity2 v z + 1 = primeMultiplicity2 v x + primeMultiplicity2 v z + 1 from rfl] at h1
    have hA' : ¬ v.asIdeal ∣ A := fun hd => hxs (by rw [hA, pow_succ]; exact mul_dvd_mul_left _ hd)
    have hB' : ¬ v.asIdeal ∣ B := fun hd => hzs (by rw [hB, pow_succ]; exact mul_dvd_mul_left _ hd)
    have h2 : v.asIdeal ^ (primeMultiplicity2 v x + primeMultiplicity2 v z) * v.asIdeal ∣ v.asIdeal ^ (primeMultiplicity2 v x + primeMultiplicity2 v z) * (A * B) := by
      rw [← pow_succ]; convert h1 using 1; ring
    have hPowNeZero : v.asIdeal ^ (primeMultiplicity2 v x + primeMultiplicity2 v z) ≠ 0 := pow_ne_zero _ (by rw [Ne, Ideal.zero_eq_bot]; exact v.ne_bot)
    have h3 := (mul_dvd_mul_iff_left hPowNeZero).1 h2
    rcases hp.dvd_or_dvd h3 with h4 | h4
    · exact hA' h4
    · exact hB' h4
  · rw [← mem_prime_pow_iff_le_valuation v hxz, pow_add]
    exact Ideal.mul_mem_mul ((mem_prime_pow_iff_le_valuation v hx _).2 le_rfl) ((mem_prime_pow_iff_le_valuation v hz _).2 le_rfl)

theorem prime_multiplicity_pow2 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (k : ℕ) : primeMultiplicity2 v (x ^ k) = k * primeMultiplicity2 v x := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    apply Nat.eq_zero_of_le_zero
    by_contra h
    have := (mem_prime_pow_iff_le_valuation v one_ne_zero 1).2 (by omega)
    rw [pow_one] at this
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  | succ k ih => rw [pow_succ, prime_multiplicity_mul3 v (pow_ne_zero _ hx) hx, ih]; ring

theorem exists_mem_pow_not_mem_succ_pow2 (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) :
    ∃ c : 𝓞 F, c ∈ v.asIdeal ^ k ∧ c ∉ v.asIdeal ^ (k + 1) :=
  SetLike.exists_of_lt (Ideal.pow_right_strictAnti v.asIdeal v.ne_bot v.isPrime.ne_top (Nat.lt_succ_self k))

theorem valuation_eq_of_congruent_mod_succ (v : HeightOneSpectrum (𝓞 F)) {z c : 𝓞 F} {k : ℕ} (hz : z ≠ 0) (hc : c ∈ v.asIdeal ^ k)
    (hc' : c ∉ v.asIdeal ^ (k + 1)) (h : z - c ∈ v.asIdeal ^ (k + 1)) : primeMultiplicity2 v z = k := by
  have hle : v.asIdeal ^ (k + 1) ≤ v.asIdeal ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
  have h1 : z ∈ v.asIdeal ^ k := by
    have := Ideal.add_mem _ (hle h) hc
    rwa [sub_add_cancel] at this
  have h2 : z ∉ v.asIdeal ^ (k + 1) := fun hm => hc' (by
    have := Ideal.sub_mem _ hm h
    rwa [sub_sub_cancel] at this)
  have a1 := (mem_prime_pow_iff_le_valuation v hz _).1 h1
  have a2 : ¬ k + 1 ≤ primeMultiplicity2 v z := fun hh => h2 ((mem_prime_pow_iff_le_valuation v hz _).2 hh)
  omega

theorem prime_pow_valuation_dvd_span (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) :
    v.asIdeal ^ primeMultiplicity2 v z ∣ Ideal.span {z} :=
  Ideal.dvd_span_singleton.2 ((mem_prime_pow_iff_le_valuation v hz _).2 le_rfl)

theorem is_coprime_as_ideal_pow_of_ne {v w : HeightOneSpectrum (𝓞 F)} (h : v ≠ w) (a b : ℕ) :
    IsCoprime (v.asIdeal ^ a) (w.asIdeal ^ b) := by
  apply IsCoprime.pow
  rw [Ideal.isCoprime_iff_sup_eq]
  exact Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => h (HeightOneSpectrum.ext e)

theorem prod_prime_powers_dvd2 (S : Finset (HeightOneSpectrum (𝓞 F))) (k : HeightOneSpectrum (𝓞 F) → ℕ) (J : Ideal (𝓞 F))
    (h : ∀ v ∈ S, v.asIdeal ^ k v ∣ J) : ∏ v ∈ S, v.asIdeal ^ k v ∣ J :=
  Finset.prod_dvd_of_coprime (fun v _ w _ hvw => is_coprime_as_ideal_pow_of_ne hvw _ _) h

theorem dvd_of_valuation_le {x z : 𝓞 F} (hx : x ≠ 0) (hz : z ≠ 0) (h : ∀ v, primeMultiplicity2 v x ≤ primeMultiplicity2 v z) : x ∣ z := by
  rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hs
  by_cases hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) =>
      v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {x})).Finite
  · rw [finprod_eq_prod _ hfin] at hfac
    rw [← hfac]
    exact prod_prime_powers_dvd2 _ (fun v => primeMultiplicity2 v x) _ fun v _ => Ideal.dvd_span_singleton.2 ((mem_prime_pow_iff_le_valuation v hz _).2 (h v))
  · rw [finprod_of_infinite_mulSupport hfin] at hfac
    rw [← hfac]
    exact one_dvd _

theorem infinite_place_nonneg (w : InfinitePlace F) (x : F) : 0 ≤ w x := w.1.nonneg x

theorem sum_order_mass_le_log_absNorm (S : Finset (HeightOneSpectrum (𝓞 F))) {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ v ∈ S, (primeMultiplicity2 v z : ℝ) * mass2 v ≤ Real.log (Ideal.absNorm (Ideal.span {z})) := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hFinite := prod_prime_powers_dvd2 S (fun v => primeMultiplicity2 v z) _ fun v _ => prime_pow_valuation_dvd_span v hz
  have hpos : 0 < Ideal.absNorm (Ideal.span {z}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hN := Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hFinite)
  rw [map_prod] at hN
  simp only [map_pow] at hN
  have hWitness : ∀ v : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm v.asIdeal := fun v => by
    exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
  calc ∑ v ∈ S, (primeMultiplicity2 v z : ℝ) * mass2 v = Real.log (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ primeMultiplicity2 v z) := by
        rw [Real.log_prod (fun v _ => (pow_pos (hWitness v) _).ne')]
        exact Finset.sum_congr rfl fun v _ => by rw [Real.log_pow, mass2]
    _ ≤ _ := Real.log_le_log (Finset.prod_pos fun v _ => pow_pos (hWitness v) _) (by exact_mod_cast hN)

theorem log_abs_norm_span_le_finrank_mul_log_house {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {z})) ≤ finrank ℚ F * logHouse z := by
  obtain ⟨-, h1, -, -, h2⟩ := CoordDual.Data2.log_norm_properties F z z hz hz
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, h2]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

theorem log_house_one : logHouse (1 : 𝓞 F) = 0 := by simp [logHouse, NumberField.house]

theorem log_house_pow_le2 (x : 𝓞 F) (k : ℕ) : logHouse (x ^ k) ≤ k * logHouse x := by
  induction k with
  | zero => simp [log_house_one]
  | succ k ih =>
    rw [pow_succ]
    have := (ArithmeticCore.NumberFields.CoordDual.log_house_product_and_norm_bounds F (x ^ k) x).1
    push_cast
    linarith

theorem infinite_place_le_house8 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x w.embedding

theorem house_le_of_forall_infinite_place_le2 (x : F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  unfold house
  rw [pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem log_house_le_log_of_places_le2 {z : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (z : F) ≤ B) :
    logHouse z ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le hB (house_le_of_forall_infinite_place_le2 _ B (by linarith) h))

theorem posLog_place_le_log_house (w : InfinitePlace F) (z : 𝓞 F) : Real.posLog (w (z : F)) ≤ logHouse z := by
  rw [Real.posLog_eq_log_max_one (infinite_place_nonneg w _)]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (infinite_place_le_house8 w _))

theorem posLog_pow_le (x : ℝ) (k : ℕ) : Real.posLog (x ^ k) ≤ k * Real.posLog x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Real.posLog_mul (x := x ^ k) (y := x)
    push_cast
    linarith

theorem log_abs_norm_eq_sum_log_places {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem sum_posLog_places_le (z : 𝓞 F) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F)) ≤ finrank ℚ F * logHouse z := by
  calc _ ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * logHouse z :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (posLog_place_le_log_house w z) (Nat.cast_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq

theorem sum_posLog_inv_places_le {z : 𝓞 F} (hz : z ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (z : F))⁻¹ ≤ finrank ℚ F * logHouse z := by
  have h1 : ∀ w : InfinitePlace F, Real.posLog (w (z : F))⁻¹ = Real.posLog (w (z : F)) - Real.log (w (z : F)) :=
    fun w => by have := Real.posLog_sub_posLog_inv (x := w (z : F)); linarith
  simp only [h1, mul_sub, Finset.sum_sub_distrib]
  have h2 : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
    rw [← log_abs_norm_eq_sum_log_places hz]
    obtain ⟨h0, -, -, -, h3⟩ := CoordDual.Data2.log_norm_properties F z z hz hz
    rw [h3]
    exact mul_nonneg (Nat.cast_nonneg _) h0
  linarith [sum_posLog_places_le z]

end FinitePlaceTripleReduction

open FinitePlaceTripleReduction in
theorem finite_place_triple_reduction : FinitePlaceTripleReduction := by
  intro hP F _ _ x Δ θ a b r f S y hb hf hS
  have he1 : 1 ≤ f.e := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · exact Nat.le_add_left 1 _
  have hw : f.lossWeight = ![4, 8 * f.e + 9, 12 * f.e + 8] := by
    obtain ⟨j, _ | i⟩ := f
    · simp at hf
    · rfl
  set l : 𝓞 F := joinedRays f.1 a b with hl
  have hlNeZero : l ≠ 0 := hb.eq.2 f.1
  obtain ⟨-, -, hDiscNeZero, hθ⟩ := hb.mem
  have hLogLeTheta : logHouse l ≤ θ := hb.le.2 f.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set L := Real.log (3 * idealApproximationConstant F) with hLDef
  have hμ : 1 ≤ 3 * idealApproximationConstant F := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have h2 : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (log_root_discriminant_nonneg F)
    unfold idealApproximationConstant
    nlinarith
  have hL : 0 ≤ L := Real.log_nonneg hμ
  have hP0 : 0 ≤ logHouse Δ := logHouse_nonneg2 Δ
  have hThetaNonneg : 0 ≤ θ := by linarith
  have hLogNonneg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ mass2 v := fun v => Real.log_natCast_nonneg _
  have hWeightedSumLe4 : ∑ v ∈ S, (y v : ℝ) * mass2 v ≤ finrank ℚ F * θ := by
    calc ∑ v ∈ S, (y v : ℝ) * mass2 v ≤ ∑ v ∈ S, (primeMultiplicity2 v l : ℝ) * mass2 v := by
          refine Finset.sum_le_sum fun v hWitness => mul_le_mul_of_nonneg_right ?_ (hLogNonneg v)
          have h1 := (hS v hWitness).2.2
          have h2 : y v ≤ f.e * y v := Nat.le_mul_of_pos_left _ he1
          exact_mod_cast h2.trans h1
      _ ≤ Real.log (Ideal.absNorm (Ideal.span {l})) := sum_order_mass_le_log_absNorm S hlNeZero
      _ ≤ finrank ℚ F * logHouse l := log_abs_norm_span_le_finrank_mul_log_house hlNeZero
      _ ≤ finrank ℚ F * θ := mul_le_mul_of_nonneg_left hLogLeTheta hd.le
  choose c hc using fun (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) => exists_mem_pow_not_mem_succ_pow2 v k
  have hDeltaNeBot : Ideal.span {Δ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨Y, hYNeZero, hYValuation, hYLocal, hYExtra⟩ := hP F S (fun v => c v (y v)) (fun v => y v + 1) (Ideal.span {Δ}) 0
      (2 * θ + logHouse Δ) hDeltaNeBot (by
        have h1 : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * mass2 v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * mass2 v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v hWitness => ?_
          have : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v hWitness).1
          push_cast
          nlinarith [hLogNonneg v]
        have h2 := log_abs_norm_span_le_finrank_mul_log_house hDiscNeZero
        simp only [map_zero, Real.posLog_zero, mul_zero, Finset.sum_const_zero, add_zero]
        nlinarith)
  have hValEq19 : ∀ v ∈ S, primeMultiplicity2 v Y = y v := fun v hWitness =>
    valuation_eq_of_congruent_mod_succ v hYNeZero (hc v (y v)).1 (hc v (y v)).2 (hYValuation v hWitness)
  have hLogYLe : logHouse Y ≤ L + (2 * θ + logHouse Δ) := by
    have hB : 1 ≤ 3 * idealApproximationConstant F * Real.exp (2 * θ + logHouse Δ) := by
      have := Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * θ + logHouse Δ)
      nlinarith
    have := log_house_le_log_of_places_le2 hB fun w => by
      have h := hYExtra w
      simp only [map_zero, max_eq_left (zero_le_one' ℝ), mul_one] at h
      exact h
    rwa [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at this
  have hDeltaDvdY : Δ ∣ Y := dvd_of_valuation_le hDiscNeZero hYNeZero fun v => by
    by_cases hWitness : v ∈ S
    · rw [hValEq19 v hWitness]; exact (hS v hWitness).2.1
    · exact (mem_prime_pow_iff_le_valuation v hYNeZero _).1 (hYLocal v hWitness _ (prime_pow_valuation_dvd_span v hDiscNeZero))
  have hYPowNe : Y ^ f.e ≠ 0 := pow_ne_zero _ hYNeZero
  have hDeltaYPowNe : Δ * Y ^ f.e ≠ 0 := mul_ne_zero hDiscNeZero hYPowNe
  have hYNeZeroF : (Y : F) ≠ 0 := by exact_mod_cast hYNeZero
  set η : F := (l : F) / (Y : F) ^ f.e with hη
  set ν : ℝ := 3 * θ + logHouse Δ + 2 * f.e * logHouse Y with hν
  have hSpanNeBot : Ideal.span {Δ * Y ^ f.e} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hArchSumLe2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w η) ≤
      finrank ℚ F * logHouse l + f.e * (finrank ℚ F * logHouse Y) := by
    have h1 : ∀ w : InfinitePlace F,
        Real.posLog (w η) ≤ Real.posLog (w (l : F)) + f.e * Real.posLog (w (Y : F))⁻¹ := fun w => by
      rw [hη, map_div₀, map_pow, div_eq_mul_inv, ← inv_pow]
      have := posLog_pow_le (w (Y : F))⁻¹ f.e
      have := Real.posLog_mul (x := w (l : F)) (y := (w (Y : F))⁻¹ ^ f.e)
      linarith
    have hi : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
    calc _ ≤ ∑ w : InfinitePlace F, ((w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ((w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹)) := Finset.sum_le_sum fun w _ => by
            have := mul_le_mul_of_nonneg_left (h1 w) (Nat.cast_nonneg (α := ℝ) w.mult)
            linarith
      _ = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (l : F)) +
          f.e * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (Y : F))⁻¹ := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by
            have := sum_posLog_places_le l
            have := mul_le_mul_of_nonneg_left (sum_posLog_inv_places_le hYNeZero) hi
            linarith
  obtain ⟨n, hnNeZero, hnS, hnVal, hnLast⟩ := hP F S (fun v => c v (primeMultiplicity2 v Δ)) (fun v => primeMultiplicity2 v Δ + 1)
      (Ideal.span {Δ * Y ^ f.e}) η ν hSpanNeBot (by
        have h1 : ∑ v ∈ S, ((primeMultiplicity2 v Δ + 1 : ℕ) : ℝ) * mass2 v ≤ 2 * ∑ v ∈ S, (y v : ℝ) * mass2 v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v hWitness => ?_
          have h1 : (1 : ℝ) ≤ y v := by exact_mod_cast (hS v hWitness).1
          have h2 : (primeMultiplicity2 v Δ : ℝ) ≤ y v := by exact_mod_cast (hS v hWitness).2.1
          push_cast
          nlinarith [hLogNonneg v]
        have h2 := log_abs_norm_span_le_finrank_mul_log_house hDeltaYPowNe
        have h3 : logHouse (Δ * Y ^ f.e) ≤ logHouse Δ + f.e * logHouse Y := by
          have := (ArithmeticCore.NumberFields.CoordDual.log_house_product_and_norm_bounds F Δ (Y ^ f.e)).1
          have := log_house_pow_le2 Y f.e
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hd.le
        have h5 := mul_le_mul_of_nonneg_left hLogLeTheta hd.le
        rw [hν]
        nlinarith)
  have hValOnS : ∀ v ∈ S, primeMultiplicity2 v n = primeMultiplicity2 v Δ := fun v hWitness =>
    valuation_eq_of_congruent_mod_succ v hnNeZero (hc v (primeMultiplicity2 v Δ)).1 (hc v (primeMultiplicity2 v Δ)).2 (hnS v hWitness)
  have hValOffS : ∀ v ∉ S, primeMultiplicity2 v Δ + f.e * primeMultiplicity2 v Y ≤ primeMultiplicity2 v n := fun v hWitness => by
    have := (mem_prime_pow_iff_le_valuation v hnNeZero _).1 (hnVal v hWitness _ (prime_pow_valuation_dvd_span v hDeltaYPowNe))
    rwa [prime_multiplicity_mul3 v hDiscNeZero hYPowNe, prime_multiplicity_pow2 v hYNeZero] at this
  have hYPowDvd : Y ^ f.e ∣ n * l := dvd_of_valuation_le hYPowNe (mul_ne_zero hnNeZero hlNeZero) fun v => by
    rw [prime_multiplicity_pow2 v hYNeZero, prime_multiplicity_mul3 v hnNeZero hlNeZero]
    by_cases hWitness : v ∈ S
    · rw [hValEq19 v hWitness]
      have := (hS v hWitness).2.2
      generalize f.e * y v = P at *
      omega
    · have := hValOffS v hWitness
      generalize f.e * primeMultiplicity2 v Y = P at *
      omega
  obtain ⟨E, hE⟩ := hYPowDvd
  have hENe : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero hnNeZero hlNeZero hE
  have hValSum : ∀ v, primeMultiplicity2 v n + primeMultiplicity2 v l = f.e * primeMultiplicity2 v Y + primeMultiplicity2 v E := fun v => by
    have := congrArg (primeMultiplicity2 v) hE
    rwa [prime_multiplicity_mul3 v hnNeZero hlNeZero, prime_multiplicity_mul3 v hYPowNe hENe, prime_multiplicity_pow2 v hYNeZero] at this
  have hDeltaDvdE : Δ ∣ E := dvd_of_valuation_le hDiscNeZero hENe fun v => by
    have h1 := hValSum v
    by_cases hWitness : v ∈ S
    · rw [hValOnS v hWitness, hValEq19 v hWitness] at h1
      have := (hS v hWitness).2.2
      generalize f.e * y v = P at *
      omega
    · have := hValOffS v hWitness
      generalize f.e * primeMultiplicity2 v Y = P at *
      omega
  have hDeltaDvdN : Δ ∣ n := dvd_of_valuation_le hDiscNeZero hnNeZero fun v => by
    by_cases hWitness : v ∈ S
    · rw [hValOnS v hWitness]
    · have := hValOffS v hWitness
      omega
  have hB : 1 ≤ 3 * idealApproximationConstant F * Real.exp ν := by
    have : 0 ≤ ν := by
      rw [hν]
      have := logHouse_nonneg2 Y
      positivity
    have := Real.one_le_exp this
    nlinarith
  have hLogEq : Real.log (3 * idealApproximationConstant F * Real.exp ν) = L + ν := by
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hnle : logHouse n ≤ L + ν := by
    rw [← hLogEq]
    exact log_house_le_log_of_places_le2 hB fun w =>
      le_trans (le_mul_of_one_le_right (infinite_place_nonneg w _) (le_max_left _ _)) (hnLast w)
  have hEF : (E : F) = (n : F) * η := by
    have h : ((n * l : 𝓞 F) : F) = ((Y ^ f.e * E : 𝓞 F) : F) := by rw [hE]
    push_cast at h
    rw [hη, mul_div_assoc', eq_div_iff (pow_ne_zero _ hYNeZeroF), h]
    ring
  have hLogELe : logHouse E ≤ L + ν := by
    rw [← hLogEq]
    refine log_house_le_log_of_places_le2 hB fun w => le_trans ?_ (hnLast w)
    rw [hEF, map_mul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (infinite_place_nonneg w _)
  have heNonneg : (0 : ℝ) ≤ f.e := Nat.cast_nonneg _
  have hMulLogY : (f.e : ℝ) * logHouse Y ≤ f.e * (L + 2 * θ + logHouse Δ) := mul_le_mul_of_nonneg_left (by linarith) heNonneg
  have hMulLogDelta : (f.e : ℝ) * (L + logHouse Δ) ≤ f.e * (θ / 32) := mul_le_mul_of_nonneg_left (by linarith) heNonneg
  have hEThetaNonneg : 0 ≤ (f.e : ℝ) * θ := mul_nonneg heNonneg hThetaNonneg
  have hν' : L + ν ≤ (8 * f.e + 9) * θ := by rw [hν]; nlinarith
  refine ⟨![Y, E, n], ?_, fun v hWitness => ⟨hValEq19 v hWitness, hValOnS v hWitness⟩⟩
  unfold AdmissibleTriple
  refine ⟨fun k => ?_, ?_⟩
  · rw [hw]
    fin_cases k
    · show Y ≠ 0 ∧ Δ ∣ Y ∧ logHouse Y ≤ ((4 : ℕ) : ℝ) * θ
      refine ⟨hYNeZero, hDeltaDvdY, ?_⟩
      push_cast
      linarith
    · show E ≠ 0 ∧ Δ ∣ E ∧ logHouse E ≤ ((8 * f.e + 9 : ℕ) : ℝ) * θ
      refine ⟨hENe, hDeltaDvdE, ?_⟩
      push_cast
      linarith
    · show n ≠ 0 ∧ Δ ∣ n ∧ logHouse n ≤ ((12 * f.e + 8 : ℕ) : ℝ) * θ
      refine ⟨hnNeZero, hDeltaDvdN, ?_⟩
      push_cast
      nlinarith
  · show n * joinedRays f.1 a b = Y ^ f.e * E
    exact hE

end ArithmeticCore.Flat.One
