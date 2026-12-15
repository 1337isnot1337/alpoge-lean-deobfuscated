/- Reading edition
Shows how floors of real coefficients recover initial integer coefficients after
multiplication by a normalized complex power series and applies this to integer linear
combinations.
-/

module
public import P.Consequences.M.ModularTranslateAndPeriodClassBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace IntegralSeriesRelationBound

open PowerSeries

theorem coeff_sub_one_mul_eq_of_agree_below (B x y : PowerSeries ℂ) (j : ℕ) (hB : constantCoeff B = 1)
    (hxy : ∀ k < j, coeff k x = coeff k y) :
    coeff j ((B - 1) * x) = coeff j ((B - 1) * y) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases Nat.eq_zero_or_pos p.1 with h | h
  · have h0 : coeff 0 (B - 1) = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, hB, map_one, sub_self]
    rw [h, h0, zero_mul, zero_mul]
  · rw [hxy p.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]

theorem coeff_eq_of_floor_re_mul_eq (B : PowerSeries ℂ) (hB : constantCoeff B = 1)
    (x y : PowerSeries ℤ) (e : ℕ)
    (h : ∀ j < e, ⌊(coeff j (B * x.map (Int.castRingHom ℂ))).re⌋ =
      ⌊(coeff j (B * y.map (Int.castRingHom ℂ))).re⌋) :
    ∀ j < e, coeff j x = coeff j y := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hLow4 : ∀ k < j, coeff k (x.map (Int.castRingHom ℂ)) =
        coeff k (y.map (Int.castRingHom ℂ)) := by
      intro k hk
      rw [coeff_map, coeff_map, ih k hk (hk.trans hj)]
    have key : ∀ z : PowerSeries ℤ, coeff j (B * z.map (Int.castRingHom ℂ)) =
        ((coeff j z : ℤ) : ℂ) + coeff j ((B - 1) * z.map (Int.castRingHom ℂ)) := by
      intro z
      rw [sub_mul, one_mul, map_sub, coeff_map, eq_intCast]
      ring
    have hj' := h j hj
    rw [key x, key y, coeff_sub_one_mul_eq_of_agree_below B _ _ j hB hLow4] at hj'
    simp only [Complex.add_re, Complex.intCast_re, Int.floor_intCast_add] at hj'
    exact add_right_cancel hj'

theorem coeff_mul_map_sum_zsmul {ι : Type} [Fintype ι] (B : PowerSeries ℂ) (a : ι → PowerSeries ℤ)
    (c : ι → ℤ) (j : ℕ) :
    coeff j (B * (∑ i, c i • a i).map (Int.castRingHom ℂ)) =
      ∑ i, (c i : ℂ) * coeff j (B * (a i).map (Int.castRingHom ℂ)) := by
  rw [map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, mul_smul_comm, map_zsmul, zsmul_eq_mul]

end IntegralSeriesRelationBound

open PowerSeries IntegralSeriesRelationBound in
theorem integral_series_relation_bound : IntegralSeriesRelationBound := by
  intro ι _ e S a B he hcard hS hB hBounded3
  classical
  set n := Fintype.card ι with hn
  set H : ℕ := ⌊3 * (n : ℝ) * S⌋₊ with hH
  set K : ℕ := ⌈(n : ℝ) * H * S⌉₊ with hK
  set A : (ι → ℕ) → PowerSeries ℤ := fun c => ∑ i, (c i : ℤ) • a i with hA
  set F : (ι → ℕ) → Fin e → ℤ := fun c j =>
    ⌊(coeff (j : ℕ) (B * (A c).map (Int.castRingHom ℂ))).re⌋ with hF
  set s : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (H + 1) with hs
  set t : Finset (Fin e → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) K with ht
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hProductNonneg15 : (0 : ℝ) ≤ n * H * S := by positivity
  have hnorm : ∀ c ∈ s, ∀ j < e,
      ‖coeff j (B * (A c).map (Int.castRingHom ℂ))‖ ≤ n * H * S := by
    intro c hc j hj
    rw [hA, coeff_mul_map_sum_zsmul]
    calc ‖∑ i, (((c i : ℤ)) : ℂ) * coeff j (B * (a i).map (Int.castRingHom ℂ))‖
        ≤ ∑ i, ‖(((c i : ℤ)) : ℂ) * coeff j (B * (a i).map (Int.castRingHom ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : ι, (H : ℝ) * S := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hci : c i ≤ H :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hc i))
        rw [norm_mul, show ‖(((c i : ℤ)) : ℂ)‖ = (c i : ℝ) by simp]
        exact mul_le_mul (by exact_mod_cast hci) (hBounded3 i j hj) (norm_nonneg _) (Nat.cast_nonneg _)
      _ = n * H * S := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
        ring
  have hmaps : Set.MapsTo F s t := by
    intro c hc
    rw [Finset.mem_coe] at hc ⊢
    rw [ht, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hz := hnorm c hc j j.2
    have hTailBound := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
    have hRankBound8 : (n : ℝ) * H * S ≤ K := Nat.le_ceil _
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith [hTailBound.1])
    · exact Int.floor_le_iff.mpr (by push_cast; linarith [hTailBound.2])
  have hcs : s.card = (H + 1) ^ n := by
    rw [hs, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Finset.card_range]
  have hct : t.card = (2 * K + 1) ^ e := by
    rw [ht, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc]
    congr 1
    omega
  have h3 : 3 * (n : ℝ) * S < H + 1 := Nat.lt_floor_add_one _
  have hK' : (K : ℝ) < n * H * S + 1 := Nat.ceil_lt_add_one hProductNonneg15
  have hAux : 2 * K + 1 < (H + 1) ^ 2 := by
    have hHNonneg : (0 : ℝ) ≤ H := Nat.cast_nonneg _
    have hnS : (1 : ℝ) ≤ n * S := by nlinarith
    have hNormProd : (2 * K + 1 : ℝ) < ((H : ℝ) + 1) ^ 2 := by
      nlinarith [mul_lt_mul_of_pos_right h3 (by linarith : (0 : ℝ) < H + 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ n * S) hHNonneg]
    exact_mod_cast hNormProd
  have hlt : t.card < s.card := by
    rw [hcs, hct]
    calc (2 * K + 1) ^ e < ((H + 1) ^ 2) ^ e := Nat.pow_lt_pow_left hAux (by omega)
      _ = (H + 1) ^ (2 * e) := by rw [← pow_mul]
      _ ≤ (H + 1) ^ n := Nat.pow_le_pow_right (by omega) hcard
  obtain ⟨c, hc, c', hc', hNonzero, hFc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hCoeffBound := coeff_eq_of_floor_re_mul_eq B hB (A c) (A c') e fun j hj => congrFun hFc ⟨j, hj⟩
  refine ⟨fun i => (c i : ℤ) - c' i, ?_, ?_, ?_⟩
  · intro h0
    apply hNonzero
    funext i
    have := congrFun h0 i
    simp only [Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at this
    exact this
  · intro i
    have h1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hc i)
    have h2 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hc' i)
    have habs : |(c i : ℤ) - c' i| ≤ (H : ℤ) := by
      rw [abs_le]
      constructor <;> omega
    have hSumBound3 : (H : ℝ) ≤ 3 * n * S := Nat.floor_le (by positivity)
    show |(((c i : ℤ) - c' i : ℤ) : ℝ)| ≤ 3 * n * S
    rw [← Int.cast_abs]
    exact (Int.cast_le.mpr habs).trans (by exact_mod_cast hSumBound3)
  · intro j hj
    have hsum : (∑ i, ((c i : ℤ) - c' i) • a i) = A c - A c' := by
      simp only [hA, sub_smul, Finset.sum_sub_distrib]
    show coeff j (∑ i, ((c i : ℤ) - c' i) • a i) = 0
    rw [hsum, map_sub, hCoeffBound j hj, sub_self]

end ArithmeticResults
