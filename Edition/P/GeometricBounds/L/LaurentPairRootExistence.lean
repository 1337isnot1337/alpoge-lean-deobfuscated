/- Reading edition
Rewrites a monic pair relation between Laurent series as a power series fixed point
equation, proving a unique monic root exists and that its coefficients obey triple
exponential growth bounds via a contraction estimate.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces
import P.GeometricBounds.P.PowerSeriesFixedPointConstruction
import P.GeometricBounds.R.RootCorrectionWeightedNormBound

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
open ArithmeticCore.MilnorWood2.Genus2 HahnSeries PowerSeriesFixedPoints WeightedNorm RootCorrectionBounds

variable {R : Type} [CommRing R]

private theorem eq_single_mul_ofPowerSeries (x : R⸨X⸩) (k : ℤ) (hx : ∀ n < k, x.coeff n = 0) :
    x = single k 1 * ofPowerSeries ℤ R (PowerSeries.mk fun n : ℕ => x.coeff (n + k)) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with hm | hm
  · rw [hx _ (by omega), ofPowerSeries_apply, embDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    simp at hj
    omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

private theorem coeff_single_mul_ofPowerSeries (k : ℤ) (Q : PowerSeries R) (n : ℕ) :
    (single k 1 * ofPowerSeries ℤ R Q).coeff ((n : ℤ) + k) = PowerSeries.coeff n Q := by
  rw [coeff_single_mul_add, one_mul, ofPowerSeries_apply_coeff]

private theorem coeff_single_mul_eq_zero_of_lt (k : ℤ) (Q : PowerSeries R) {n : ℤ} (hn : n < k) :
    (single k 1 * ofPowerSeries ℤ R Q).coeff n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul, ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨j, hj⟩
  simp at hj
  omega

private theorem single_one_pow_mul_single (a : ℕ) :
    (single (1 : ℤ) (1 : R)) ^ a * single (-(a : ℤ)) 1 = 1 := by
  rw [single_pow, single_mul_single]
  simp

private theorem ofPowerSeries_reduced_eq {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} {Y Z : PowerSeries R}
    (hyEq11 : y = single (-(a : ℤ)) 1 * ofPowerSeries ℤ R Y) (hzEq7 : z = single (-(b : ℤ)) 1 * ofPowerSeries ℤ R Z)
    (hF : HasWeightedLeadingTerms a b F) :
    ofPowerSeries ℤ R (Z ^ a - Y ^ b + ∑ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support,
      PowerSeries.C ((F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m) *
        PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1) =
      single (1 : ℤ) 1 ^ (a * b) * MvPolynomial.aeval ![y, z] F := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set s := single (1 : ℤ) (1 : R) with hs
  have hY : ofPowerSeries ℤ R Y = s ^ a * y := by
    rw [hyEq11, ← mul_assoc, single_one_pow_mul_single, one_mul]
  have hDataZ : ofPowerSeries ℤ R Z = s ^ b * z := by
    rw [hzEq7, ← mul_assoc, single_one_pow_mul_single, one_mul]
  have hX : ofPowerSeries ℤ R PowerSeries.X = s := ofPowerSeries_X
  have hFH : F = MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b + H := by rw [hH]; ring
  have hAevalEq : MvPolynomial.aeval ![y, z] F =
      z ^ a - y ^ b + ∑ m ∈ H.support, algebraMap R R⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1) := by
    conv_lhs => rw [hFH]
    rw [map_add, map_sub, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_two]
  rw [map_add, map_sub, map_sum, map_pow, map_pow, hY, hDataZ]
  have hCoeffEq : ∀ m ∈ H.support, ofPowerSeries ℤ R (PowerSeries.C (H.coeff m) *
      PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1) =
      s ^ (a * b) * (algebraMap R R⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)) := by
    intro m hm
    have hlt := hF m hm
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hX, hY, hDataZ, ofPowerSeries_C, algebraMap_eq_single_zero,
      HahnSeries.C_apply]
    obtain ⟨d, hd⟩ : ∃ d, a * b = d + (m 0 * a + m 1 * b) := ⟨a * b - (m 0 * a + m 1 * b), by omega⟩
    rw [hd, Nat.add_sub_cancel, _root_.pow_add]
    ring
  rw [Finset.sum_congr rfl hCoeffEq, ← Finset.mul_sum, hAevalEq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm b a]
  ring

private theorem aeval_eq_zero_iff_powerSeries {a b : ℕ} {t : R} (hat : a * t = 1) {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hy : IsMonicPole a y) (hz : IsMonicPole b z) (hF : HasWeightedLeadingTerms a b F) :
    MvPolynomial.aeval ![y, z] F = 0 ↔
      rootCorrectionOperator a b t (PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)))
        (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff
        (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0) (fun m => m 1)
        (PowerSeries.mk (fun n : ℕ => z.coeff (n + -(b : ℤ))) - 1) =
        PowerSeries.mk (fun n : ℕ => z.coeff (n + -(b : ℤ))) - 1 := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set Y := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with hYDef
  set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with hZDef
  have hyEq11 := eq_single_mul_ofPowerSeries y (-(a : ℤ)) hy.2
  have hzEq7 := eq_single_mul_ofPowerSeries z (-(b : ℤ)) hz.2
  have hrel := ofPowerSeries_reduced_eq hyEq11 hzEq7 hF
  set S := ∑ m ∈ H.support, PowerSeries.C (H.coeff m) * PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) *
    Y ^ m 0 * Z ^ m 1 with hS
  have hunit : single (-((a * b : ℕ) : ℤ)) (1 : R) * single (1 : ℤ) 1 ^ (a * b) = 1 := by
    rw [mul_comm, single_one_pow_mul_single]
  have hRootIff : MvPolynomial.aeval ![y, z] F = 0 ↔ Z ^ a - Y ^ b + S = 0 := by
    constructor
    · intro h
      apply ofPowerSeries_injective (Γ := ℤ)
      rw [hrel, h, mul_zero, map_zero]
    · intro h
      rw [h, map_zero] at hrel
      calc MvPolynomial.aeval ![y, z] F
          = single (-((a * b : ℕ) : ℤ)) (1 : R) * (single (1 : ℤ) 1 ^ (a * b) * MvPolynomial.aeval ![y, z] F) := by
            rw [← mul_assoc, hunit, one_mul]
        _ = 0 := by rw [← hrel, mul_zero]
  rw [hRootIff]
  unfold rootCorrectionOperator
  rw [add_sub_cancel]
  set P := Z - 1 with hP
  set T := ∑ j ∈ Finset.range a, (Z ^ j - 1) with hT
  set Q := (Y ^ b - 1) - P * T - S with hQ
  have hFactor : Z ^ a - 1 = P * ((a : PowerSeries R) + T) := by
    rw [hT, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hP,
      add_sub_cancel, mul_comm]
    exact (geom_sum_mul Z a).symm
  have hE : Z ^ a - Y ^ b + S = (a : PowerSeries R) * P - Q := by
    rw [hQ]
    linear_combination hFactor
  have hInvMul : PowerSeries.C t * (a : PowerSeries R) = 1 := by
    rw [← map_natCast PowerSeries.C, ← map_mul, mul_comm, hat, map_one]
  rw [hE]
  constructor
  · intro h
    have hQa : Q = (a : PowerSeries R) * P := (sub_eq_zero.mp h).symm
    rw [hQa, ← mul_assoc, hInvMul, one_mul]
  · intro h
    rw [sub_eq_zero]
    calc (a : PowerSeries R) * P = (a : PowerSeries R) * (PowerSeries.C t * Q) := by rw [h]
      _ = (PowerSeries.C t * (a : PowerSeries R)) * Q := by ring
      _ = Q := by rw [hInvMul, one_mul]

private theorem exists_unique_pair_root {a b : ℕ} {t : R} (hat : a * t = 1) {y : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hy : IsMonicPole a y) (hF : HasWeightedLeadingTerms a b F) :
    ∃! z, IsMonicPole b z ∧ IsMonicPairRelation a b y z F := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set Y := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with hYDef
  have hY : PowerSeries.constantCoeff Y = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hYDef, PowerSeries.coeff_mk]
    simpa using hy.1
  have he : ∀ m ∈ H.support, 1 ≤ a * b - (m 0 * a + m 1 * b) := by
    intro m hm
    have := hF m hm
    omega
  obtain ⟨P, ⟨hP0, hPFix⟩, huniq⟩ := exists_unique_root_correction a b t hY H.support H.coeff
    (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0) (fun m => m 1) he
  have hmonic : ∀ Q : PowerSeries R, PowerSeries.constantCoeff Q = 1 →
      IsMonicPole b (single (-(b : ℤ)) 1 * ofPowerSeries ℤ R Q) := by
    intro Q hQ
    refine ⟨?_, fun n hn => coeff_single_mul_eq_zero_of_lt _ Q hn⟩
    have := coeff_single_mul_ofPowerSeries (-(b : ℤ)) Q 0
    rw [Nat.cast_zero, zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ] at this
    exact this
  have hShiftId : ∀ Q : PowerSeries R,
      PowerSeries.mk (fun n : ℕ => (single (-(b : ℤ)) 1 * ofPowerSeries ℤ R Q).coeff (n + -(b : ℤ))) = Q := by
    intro Q
    ext n
    rw [PowerSeries.coeff_mk, coeff_single_mul_ofPowerSeries]
  have h1P : PowerSeries.constantCoeff (1 + P) = 1 := by simp [hP0]
  refine ⟨single (-(b : ℤ)) 1 * ofPowerSeries ℤ R (1 + P), ⟨hmonic _ h1P, ?_, hF⟩, ?_⟩
  · rw [aeval_eq_zero_iff_powerSeries hat hy (hmonic _ h1P) hF, hShiftId, add_sub_cancel_left]
    exact hPFix
  · rintro z ⟨hz, hrel⟩
    have hzEq7 := eq_single_mul_ofPowerSeries z (-(b : ℤ)) hz.2
    set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with hZDef
    have hCoeffZero44 : PowerSeries.constantCoeff (Z - 1) = 0 := by
      rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hZDef, PowerSeries.coeff_mk]
      simp [hz.1]
    have hfix := (aeval_eq_zero_iff_powerSeries hat hy hz hF).mp hrel.1
    have hZSubOne : Z - 1 = P := huniq _ ⟨hCoeffZero44, hfix⟩
    rw [hzEq7, ← hZSubOne, add_sub_cancel]

private theorem le_ex (n : ℕ) : n ≤ ex n := by
  unfold ex
  calc n ≤ n + 2 := by omega
    _ = (n + 2) ^ 1 := (pow_one _).symm
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem sq_le_ex2 (n : ℕ) : (n + 2) ^ 2 ≤ ex n :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem mul_add_le_ex_three (s : ℕ) : s * (s + 9) + 5 ≤ ex^[3] s := by
  have h1 := sq_le_ex2 s
  have h2 := sq_le_ex2 (ex s)
  have h3 := le_ex (ex (ex s))
  have h4 : ex^[3] s = ex (ex (ex s)) := rfl
  have h5 : s + 4 ≤ ex s := by nlinarith
  have hSqLe : (s + 6) ^ 2 ≤ (ex s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

private theorem support_exponents_lt {a b : ℕ} {F : MvPolynomial (Fin 2) R} (hF : HasWeightedLeadingTerms a b F)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support) : m 0 < b ∧ m 1 < a := by
  have h := hF m hm
  constructor
  · by_contra hc
    have hc := not_lt.mp hc
    nlinarith
  · by_contra hc
    have hc := not_lt.mp hc
    nlinarith

private theorem shifted_coeff_eq {a b : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : HasWeightedLeadingTerms a b F) {m : Fin 2 →₀ ℕ} (hm : m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support) :
    (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m = F.coeff m := by
  have h := hF m hm
  have h1 : Finsupp.single (1 : Fin 2) a ≠ m := by
    rintro rfl
    simp at h
  have h0 : Finsupp.single (0 : Fin 2) b ≠ m := by
    rintro rfl
    simp at h
    nlinarith [mul_comm a b]
  simp [MvPolynomial.coeff_X_pow, h1, h0]

private theorem support_card_le {a b : ℕ} {F : MvPolynomial (Fin 2) R} (hF : HasWeightedLeadingTerms a b F) :
    (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support.card ≤ a * b := by
  calc (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support.card ≤ (Finset.range b ×ˢ Finset.range a).card := by
        refine Finset.card_le_card_of_injOn (fun m => (m 0, m 1)) (fun m hm => ?_) (fun m _ m' _ h => ?_)
        · have := support_exponents_lt hF hm
          simp [this.1, this.2]
        · simp only [Prod.mk.injEq] at h
          ext i
          fin_cases i
          · exact h.1
          · exact h.2
    _ = a * b := by rw [Finset.card_product, Finset.card_range, Finset.card_range, mul_comm]

private theorem contraction_arith_ineq {u k : ℝ} (hu : 1 ≤ u) (hkNonneg6 : 0 ≤ k) (hk : k ≤ u) (n : ℕ) :
    u * (k * u * (1 / (8 * u ^ 7)) + 1 / (2 * u ^ 4) * (k * (k * u * (1 / (2 * u ^ 4)))) +
      k * (u * (1 / (32 * u ^ (n + 9))) * u * u)) ≤ 1 / (2 * u ^ 4) := by
  have hu0 : 0 < u := by linarith
  have hmono : u * (k * u * (1 / (8 * u ^ 7)) + 1 / (2 * u ^ 4) * (k * (k * u * (1 / (2 * u ^ 4)))) +
      k * (u * (1 / (32 * u ^ (n + 9))) * u * u)) ≤ u * (u * u * (1 / (8 * u ^ 7)) +
      1 / (2 * u ^ 4) * (u * (u * u * (1 / (2 * u ^ 4)))) + u * (u * (1 / (32 * u ^ (n + 9))) * u * u)) := by
    gcongr
  have e1 : u * (u * u * (1 / (8 * u ^ 7))) = 1 / (8 * u ^ 4) := by field_simp
  have e2 : u * (1 / (2 * u ^ 4) * (u * (u * u * (1 / (2 * u ^ 4))))) = 1 / (4 * u ^ 4) := by field_simp; norm_num
  have hTermLe : u * (u * (u * (1 / (32 * u ^ (n + 9))) * u * u)) ≤ 1 / (32 * u ^ 4) := by
    rw [show u * (u * (u * (1 / (32 * u ^ (n + 9))) * u * u)) = u ^ 5 / (32 * u ^ (n + 9)) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc u ^ 5 * (32 * u ^ 4) = 32 * u ^ 9 := by ring
      _ ≤ 32 * u ^ (n + 9) := by
        have := pow_le_pow_right₀ hu (show 9 ≤ n + 9 by omega)
        linarith
      _ = 1 * (32 * u ^ (n + 9)) := by ring
  have hSumEq : 1 / (8 * u ^ 4) + 1 / (4 * u ^ 4) + 1 / (32 * u ^ 4) = 13 / 16 * (1 / (2 * u ^ 4)) := by
    field_simp; ring
  have hpos : 0 < 1 / (2 * u ^ 4) := by positivity
  calc _ ≤ _ := hmono
    _ = u * (u * u * (1 / (8 * u ^ 7))) + u * (1 / (2 * u ^ 4) * (u * (u * u * (1 / (2 * u ^ 4))))) +
        u * (u * (u * (1 / (32 * u ^ (n + 9))) * u * u)) := by ring
    _ ≤ 1 / (8 * u ^ 4) + 1 / (4 * u ^ 4) + 1 / (32 * u ^ 4) := by rw [e1, e2]; linarith
    _ ≤ 1 / (2 * u ^ 4) := by rw [hSumEq]; linarith

private theorem weightedNorm_shifted_le {a s : ℕ} {y : R⸨X⸩} {ν : RingSeminorm R} (hy : IsMonicPole a y) (has_transfer : a ≤ s)
    (hBoundE2 : HasBoundedCoeffs ν s y) (W : ℕ) :
    truncatedNorm ν (1 / (32 * ((2 : ℝ) ^ s) ^ (s + 9))) W
      (PowerSeries.mk (fun n : ℕ => y.coeff (n + -(a : ℤ))) - 1) ≤ 1 / (8 * ((2 : ℝ) ^ s) ^ 7) := by
  set u : ℝ := 2 ^ s with hu
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hu0 : 0 < u := by linarith
  set r : ℝ := 1 / (32 * u ^ (s + 9)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hq : u * r = 1 / (32 * u ^ (s + 8)) := by rw [hr]; field_simp; ring
  have hURNonneg : 0 ≤ u * r := by positivity
  have hURLeHalf : u * r ≤ 1 / 2 := by
    rw [hq, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := one_le_pow₀ hu1 (n := s + 8)
    linarith
  have hq3 : u ^ (s + 1) * (u * r) = 1 / (32 * u ^ 7) := by rw [hq]; field_simp; ring
  have key : ∀ k : ℕ, ν (PowerSeries.coeff k (PowerSeries.mk (fun n : ℕ => y.coeff (n + -(a : ℤ))) - 1)) * r ^ k ≤
      1 / (16 * u ^ 7) * (1 / 2) ^ k := by
    intro k
    rcases k with _ | j
    · simp [hy.1]
      positivity
    · have hc : PowerSeries.coeff (j + 1) (PowerSeries.mk (fun n : ℕ => y.coeff (n + -(a : ℤ))) - 1) =
          y.coeff (((j + 1 + s - a : ℕ) : ℤ) - s) := by
        rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, sub_zero]
        congr 1
        push_cast [Nat.cast_sub (show a ≤ j + 1 + s by omega)]
        ring
      have hb := hBoundE2.2 (j + 1 + s - a)
      rw [← hc] at hb
      have hb' : ν (PowerSeries.coeff (j + 1) (PowerSeries.mk (fun n : ℕ => y.coeff (n + -(a : ℤ))) - 1)) ≤
          u ^ (j + s + 2) := by
        refine hb.trans ?_
        rw [hu, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))
      calc _ ≤ u ^ (j + s + 2) * r ^ (j + 1) := by gcongr
        _ = u ^ (s + 1) * (u * r) * (u * r) ^ j := by ring
        _ ≤ 1 / (32 * u ^ 7) * (1 / 2) ^ j := by rw [hq3]; gcongr
        _ = 1 / (16 * u ^ 7) * (1 / 2) ^ (j + 1) := by field_simp; ring
  unfold truncatedNorm
  calc _ ≤ ∑ k ∈ Finset.range (W + 1), 1 / (16 * u ^ 7) * (1 / 2) ^ k := Finset.sum_le_sum fun k _ => key k
    _ = 1 / (16 * u ^ 7) * ∑ k ∈ Finset.range (W + 1), (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ 1 / (16 * u ^ 7) * 2 := by gcongr; exact sum_geometric_two_le _
    _ = 1 / (8 * u ^ 7) := by field_simp; ring

private theorem pair_root_linear_bound {a b : ℕ} {t : R} (ha : 0 < a) (hb : 0 < b) (hat : a * t = 1) {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hy : IsMonicPole a y) (hF : HasWeightedLeadingTerms a b F) (hz : IsMonicPole b z) (hr : IsMonicPairRelation a b y z F)
    (ν : RingSeminorm R) (s : ℕ) (hν : ν 1 ≤ 1) (ht : ν t ≤ 2 ^ s) (hBoundE2 : HasBoundedCoeffs ν s y) (hs : a * b ≤ s)
    (hFs : ∀ m, ν (F.coeff m) ≤ 2 ^ s) : HasBoundedCoeffs ν (ex^[3] s) z := by
  set S := ex^[3] s with hS
  have hSAux := mul_add_le_ex_three s
  have has_transfer : a ≤ s := le_trans (Nat.le_mul_of_pos_right a hb) hs
  have hbs : b ≤ s := le_trans (Nat.le_mul_of_pos_left b ha) hs
  have hsS : s ≤ S := by nlinarith
  have hu1 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hSLePow : (s : ℝ) ≤ 2 ^ s := by exact_mod_cast Nat.lt_two_pow_self.le
  set u : ℝ := 2 ^ s with hu
  have hu0 : 0 < u := by linarith
  set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with hDataZ
  have hfix := (aeval_eq_zero_iff_powerSeries hat hy hz hF).1 hr.1
  have hCoeffZero44 : PowerSeries.coeff 0 Z = 1 := by simp [hDataZ, hz.1]
  have hP0 : PowerSeries.constantCoeff (Z - 1) = 0 := by
    rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hCoeffZero44, map_one, sub_self]
  have hr0 : (0 : ℝ) ≤ 1 / (32 * u ^ (s + 9)) := by positivity
  have hr1 : 1 / (32 * u ^ (s + 9)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := one_le_pow₀ hu1 (n := s + 9)
    linarith
  have hW := root_correction_weighted_norm_le (K := s) (A := u) (x := 1 / (8 * u ^ 7)) (δ := 1 / (2 * u ^ 4)) hν hr0 hr1
    (by positivity) (by rw [div_le_one (by positivity)]; have := one_le_pow₀ hu1 (n := 7); linarith)
    (by positivity) (by rw [div_le_one (by positivity)]; have := one_le_pow₀ hu1 (n := 4); linarith) hu0.le hP0 hfix
    (weightedNorm_shifted_le hy has_transfer hBoundE2) ht
    (fun m hm => by rw [shifted_coeff_eq hF hm]; exact hFs m)
    (fun m hm => by have := hF m hm; omega)
    (fun m hm => by have := support_exponents_lt hF hm; omega)
    (fun m hm => by have := support_exponents_lt hF hm; omega) has_transfer hbs
    ((support_card_le hF).trans hs) (contraction_arith_ineq hu1 (Nat.cast_nonneg s) hSLePow s)
  refine ⟨fun n hn => hz.2 n (by omega), fun w => ?_⟩
  by_cases hn : (w : ℤ) - S < -(b : ℤ)
  · rw [hz.2 _ hn, map_zero]
    positivity
  have hk : (w : ℤ) - S = ((w + b - S : ℕ) : ℤ) + -(b : ℤ) := by
    push_cast [Nat.cast_sub (show S ≤ w + b by omega)]
    ring
  have hSubLe : w + b - S ≤ w := by omega
  set k := w + b - S with hkDef2
  have hCoeffEq2 : z.coeff ((k : ℤ) + -(b : ℤ)) = PowerSeries.coeff k Z := by rw [hDataZ, PowerSeries.coeff_mk]
  rw [hk, hCoeffEq2]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0, hCoeffZero44]
    exact hν.trans (one_le_pow₀ (by norm_num))
  have hcoeff : PowerSeries.coeff k Z = PowerSeries.coeff k (Z - 1) := by
    have hkNonneg6 : k ≠ 0 := hpos.ne'
    simp [PowerSeries.coeff_one, hkNonneg6]
  rw [hcoeff]
  have h1 := (weighted_coeff_le_truncated_norm hr0 (le_refl k) (Z - 1)).trans (hW k)
  have h2 : (32 * u ^ (s + 9)) = (2 : ℝ) ^ (s * (s + 9) + 5) := by
    rw [hu, ← pow_mul, _root_.pow_add]
    norm_num
    ring
  have h3 : (1 / (32 * u ^ (s + 9))) ^ k * (32 * u ^ (s + 9)) ^ k = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ (by positivity), one_pow]
  have h4 : 1 / (2 * u ^ 4) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]
    have := one_le_pow₀ hu1 (n := 4)
    linarith
  calc ν (PowerSeries.coeff k (Z - 1))
      = ν (PowerSeries.coeff k (Z - 1)) * (1 / (32 * u ^ (s + 9))) ^ k * (32 * u ^ (s + 9)) ^ k := by
        rw [mul_assoc, h3, mul_one]
    _ ≤ 1 * (32 * u ^ (s + 9)) ^ k := by gcongr; exact h1.trans h4
    _ = (2 : ℝ) ^ ((s * (s + 9) + 5) * k) := by rw [one_mul, h2, ← pow_mul]
    _ ≤ 2 ^ (S * (w + 1)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hSAux (by omega))


theorem laurent_root_existence_and_bounds : HeightToLaurentRoot := by
  intro _ R _ a b t y F ha hb hat hy hF
  exact ⟨exists_unique_pair_root hat hy hF, fun z ν s hz hr hν ht hBoundE2 hs hFs =>
    pair_root_linear_bound ha hb hat hy hF hz hr ν s hν ht hBoundE2 hs hFs⟩

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
