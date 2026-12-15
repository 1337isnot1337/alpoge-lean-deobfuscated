/- Reading edition
P.M10523 · How many elements of an ideal fit in a box?

Let I be a nonzero ideal with norm N, and let ρ_w ≥ 0 be a bound for each infinite place w.
Put P = ∏ ρ_w^(m_w), where m_w is 1 for a real and 2 for a complex place, so Σ m_w = d. The
number of s in I with |s|_w ≤ ρ_w for all w is at most (1 + 4(P/N)^(1/d))^d.

If some ρ_w is 0, only s = 0 is possible (source lines 68–83). Otherwise use one real
coordinate at each real place and two, the real and the imaginary part, at each complex
place. This makes d coordinates. Put μ = (N/P)^(1/d) and cut the range [−ρ_w, ρ_w] of each
coordinate into cells of length (μ/2)·ρ_w (lines 89–96).

Suppose two elements of I lie in the same cell for every coordinate. Their difference x has
coordinates below (μ/2)·ρ_w, and |z| ≤ |Re z| + |Im z| gives |x|_w < μ·ρ_w (lines 116–128).
Then |N(x)| = ∏ |x|_w^(m_w) < μ^d·P = N. But a nonzero element of I has |N(x)| ≥ N
(lines 38–49), so x = 0. Hence the cells separate the elements of I (lines 111–139).

There are at most K + 1 cells per coordinate, with K the integer part of 4/μ (line 94), so
at most (K + 1)^d elements (lines 140–146), and 1/μ = (P/N)^(1/d). For F = ℚ and I = (m) the
bound is 1 + 4ρ/m, while the exact number is 1 + 2⌊ρ/m⌋.
-/

import P.NumberFields.T.TraceApproximationCountingAssemblyPart2

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module InfinitePlace

private def placeCoordinate {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x : F) : ℝ :=
  if (j : ℕ) = 0 then (w.embedding x).re else (w.embedding x).im

private lemma place_coordinate_sub {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x y : F) : placeCoordinate w j (x - y) = placeCoordinate w j x - placeCoordinate w j y := by
  unfold placeCoordinate
  split_ifs <;> simp [map_sub]

private lemma abs_place_coordinate_le {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x : F) : |placeCoordinate w j x| ≤ w x := by
  rw [← norm_embedding_eq]
  unfold placeCoordinate
  split_ifs
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

private lemma place_lt_twice_of_coordinates_lt {F : Type} [Field F]
    (w : InfinitePlace F) (x : F) (r : ℝ) (hr : 0 < r) (h : ∀ j, |placeCoordinate w j x| < r) :
    w x < 2 * r := by
  have hAbsReLt : |(w.embedding x).re| < r := by
    simpa [placeCoordinate] using h ⟨0, mult_pos⟩
  have hAbsImLt : |(w.embedding x).im| < r := by
    by_cases hw : w.IsReal
    · rw [← embedding_of_isReal_apply hw, Complex.ofReal_im, abs_zero]
      exact hr
    · have h1 : 1 < w.mult := by simp [mult, hw]
      simpa [placeCoordinate] using h ⟨1, h1⟩
  rw [← norm_embedding_eq]
  linarith [Complex.norm_le_abs_re_add_abs_im (w.embedding x)]

private lemma ideal_norm_le_prod_places {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    {x : 𝓞 F} (hx : x ∈ I) (h0 : x ≠ 0) :
    (Ideal.absNorm I : ℝ) ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have hle : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 hx
  have hNonzero : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact h0
  have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hNonzero) (Ideal.absNorm_dvd_absNorm_of_le hle)
  rw [Ideal.absNorm_span_singleton] at hle'
  rw [prod_eq_abs_norm, ← Algebra.coe_norm_int]
  calc (Ideal.absNorm I : ℝ) ≤ ((Algebra.norm ℤ x).natAbs : ℝ) := by exact_mod_cast hle'
    _ = _ := by rw [Nat.cast_natAbs]; push_cast; rfl

private lemma abs_sub_lt_one_of_nat_floor_eq3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| < 1 := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one b
  rw [h] at h1 h2
  rw [abs_lt]
  constructor <;> linarith

theorem ideal_box_count_by_coordinates : idealBoxCardUpperBound := by
  intro F _ _ I ρ hI hρ
  classical
  set S := {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w} with hS
  set P := ∏ w, ρ w ^ w.mult with hPEq
  set N : ℝ := (Ideal.absNorm I : ℝ) with hNSpec
  have hd : 0 < finrank ℚ F := finrank_pos
  by_cases h0 : ∃ w, ρ w = 0
  · obtain ⟨zeroPlace, hw0⟩ := h0
    have hsub : S ⊆ {0} := by
      intro s hs
      have h1 := hs.2 zeroPlace
      rw [hw0] at h1
      by_contra hNonzero
      have hne' : (s : F) ≠ 0 := by exact_mod_cast hNonzero
      exact absurd (pos_iff.2 hne') (not_lt.2 h1)
    have h1 : S.ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (Set.ncard_singleton 0).le
    calc (S.ncard : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ _ := by
        have hP0 : 0 ≤ P := Finset.prod_nonneg fun w _ => pow_nonneg (hρ w) _
        exact one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (div_nonneg hP0 (Nat.cast_nonneg _)) _)))
  push Not at h0
  have hRhoPos : ∀ w, 0 < ρ w := fun w => lt_of_le_of_ne (hρ w) (h0 w).symm
  have hP : 0 < P := Finset.prod_pos fun w _ => pow_pos (hRhoPos w) _
  have hN : 0 < N :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
  set μ := (N / P) ^ ((finrank ℚ F : ℝ)⁻¹) with hMuDef
  have hμ : 0 < μ := Real.rpow_pos_of_pos (div_pos hN hP) _
  have hMuPow : μ ^ finrank ℚ F = N / P := Real.rpow_inv_natCast_pow (div_pos hN hP).le hd.ne'
  set t := μ / 2 with htDef2
  have ht : 0 < t := by positivity
  set K := ⌊2 / t⌋₊ with hKEq
  let idx : 𝓞 F → (w : InfinitePlace F) → Fin w.mult → Fin (K + 1) := fun s w j =>
    ⟨min ⌊(placeCoordinate w j (s : F) + ρ w) / (t * ρ w)⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hnn : ∀ s ∈ S, ∀ w j, 0 ≤ (placeCoordinate w j (s : F) + ρ w) / (t * ρ w) := by
    intro s hs w j
    have h1 := (abs_place_coordinate_le w j (s : F)).trans (hs.2 w)
    have h2 := neg_abs_le (placeCoordinate w j (s : F))
    have := mul_pos ht (hRhoPos w)
    apply div_nonneg _ this.le
    linarith
  have hidx : ∀ s ∈ S, ∀ w j, ⌊(placeCoordinate w j (s : F) + ρ w) / (t * ρ w)⌋₊ ≤ K := by
    intro s hs w j
    apply Nat.floor_le_floor
    have h1 := (le_abs_self _).trans ((abs_place_coordinate_le w j (s : F)).trans (hs.2 w))
    have h2 := hRhoPos w
    rw [div_le_div_iff₀ (mul_pos ht h2) ht]
    nlinarith
  have hinj : Set.InjOn idx S := by
    intro s₁ hs₁ s₂ hs₂ heq
    by_contra hNonzero
    have hx : s₁ - s₂ ≠ 0 := sub_ne_zero.2 hNonzero
    have hmem : s₁ - s₂ ∈ I := I.sub_mem hs₁.1 hs₂.1
    have hDiffPlaceLt : ∀ w, w ((s₁ - s₂ : 𝓞 F) : F) < μ * ρ w := by
      intro w
      have hr : 0 < t * ρ w := mul_pos ht (hRhoPos w)
      have := place_lt_twice_of_coordinates_lt w ((s₁ - s₂ : 𝓞 F) : F) (t * ρ w) hr (fun j => by
        have hj := congrArg Fin.val (congrFun (congrFun heq w) j)
        simp only [idx, min_eq_left (hidx s₁ hs₁ w j), min_eq_left (hidx s₂ hs₂ w j)] at hj
        have h1 := abs_sub_lt_one_of_nat_floor_eq3 (hnn s₁ hs₁ w j) (hnn s₂ hs₂ w j) hj
        rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hr,
          div_lt_one hr] at h1
        push_cast
        rwa [place_coordinate_sub])
      have h2 : 2 * (t * ρ w) = μ * ρ w := by rw [htDef2]; ring
      linarith
    have hlt : ∏ w : InfinitePlace F, w ((s₁ - s₂ : 𝓞 F) : F) ^ w.mult <
        ∏ w : InfinitePlace F, (μ * ρ w) ^ w.mult :=
      Finset.prod_lt_prod_of_nonempty₀
        (fun w _ => pow_pos (pos_iff.2 (by exact_mod_cast hx)) _)
        (fun w _ => pow_lt_pow_left₀ (hDiffPlaceLt w) (apply_nonneg _ _) mult_ne_zero)
        Finset.univ_nonempty
    have hScaledProdEqN : ∏ w : InfinitePlace F, (μ * ρ w) ^ w.mult = N := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq, hMuPow, ← hPEq]
      field_simp
    linarith [ideal_norm_le_prod_places hmem hx]
  have hcard : S.ncard ≤ (K + 1) ^ finrank ℚ F := by
    calc S.ncard ≤ (Set.univ : Set ((w : InfinitePlace F) → Fin w.mult → Fin (K + 1))).ncard :=
          Set.ncard_le_ncard_of_injOn idx (fun _ _ => Set.mem_univ _) hinj Set.finite_univ
      _ = (K + 1) ^ finrank ℚ F := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi]
          simp only [Fintype.card_fun, Fintype.card_fin]
          rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  have hK : (K : ℝ) ≤ 4 * (P / N) ^ ((finrank ℚ F : ℝ)⁻¹) := by
    have h1 : (K : ℝ) ≤ 2 / t := Nat.floor_le (by positivity)
    have h2 : (P / N) ^ ((finrank ℚ F : ℝ)⁻¹) = μ⁻¹ := by
      rw [← inv_div, Real.inv_rpow (div_pos hN hP).le]
    rw [h2]
    calc (K : ℝ) ≤ 2 / t := h1
      _ = 4 * μ⁻¹ := by rw [htDef2]; field_simp; ring
  calc (S.ncard : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ finrank ℚ F := by exact_mod_cast hcard
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith

theorem ideal_box_count_upper_bound : idealBoxCardUpperBound := ideal_box_count_by_coordinates

end ArithmeticCore.NumberFields
