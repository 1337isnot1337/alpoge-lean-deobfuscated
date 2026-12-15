/- Reading edition
Builds the complement of a step profile on a doubled interval, proves bounds, step
structure and an integral lower bound, then splits it into disjoint blocks of length about
log 2 whose sum recovers it.
-/

module

public import P.Zeta.C.ChebotarevStylePrimeSums
public import Mathlib.Analysis.Complex.ExponentialBounds
public import P.Zeta.F.FloorGridStepFunctionsAndIntegrals

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ZetaTheory

open CellStep

variable {G : Type*} [Group G] [Fintype G]

def gridWindowComplement (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) : G → ℝ → ℝ := fun τ u =>
  if L ≤ ⌊u / η'⌋ * η' ∧ (⌊u / η'⌋ + 1) * η' ≤ 2 * L then
    n - max (F τ (⌊u / η'⌋ * η' - L)) (F τ ((⌊u / η'⌋ + 1) * η' - L))
  else 0

def blockLength (η' : ℝ) : ℕ := ⌊Real.log 2 / η'⌋₊

def blockCount2 (η' L : ℝ) : ℕ := ⌈L / (η' * blockLength η')⌉₊ + 1

def complementBlock (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ) : G → ℝ → ℝ := fun τ u =>
  if ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (blockLength η' : ℤ) = i then gridWindowComplement η' L n F τ u else 0

private theorem complement_at_grid {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ} (hη : 0 < η') (τ : G) (k : ℤ) :
    gridWindowComplement η' L n F τ ((k : ℝ) * η') = if L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L then
      (n : ℝ) - max (F τ ((k : ℝ) * η' - L)) (F τ (((k : ℝ) + 1) * η' - L)) else 0 := by
  simp only [gridWindowComplement, floor_int_mul_div_self hη]

section Block

variable {η' l L : ℝ} {n J : ℕ} {F : G → ℝ → ℝ}

theorem complement_nonneg (hFn : ∀ τ u, F τ u ≤ n) (τ : G) (u : ℝ) : 0 ≤ gridWindowComplement η' L n F τ u := by
  simp only [gridWindowComplement]
  split_ifs
  · exact sub_nonneg.2 (max_le (hFn τ _) (hFn τ _))
  · exact le_rfl

theorem complement_le (hF0 : ∀ τ u, 0 ≤ F τ u) (τ : G) (u : ℝ) : gridWindowComplement η' L n F τ u ≤ n := by
  simp only [gridWindowComplement]
  split_ifs
  · exact sub_le_self _ ((hF0 τ _).trans (le_max_left _ _))
  · exact Nat.cast_nonneg n

theorem complement_eq_zero_outside (hη : 0 < η') (τ : G) {u : ℝ} (hu : u < L ∨ 2 * L ≤ u) : gridWindowComplement η' L n F τ u = 0 := by
  simp only [gridWindowComplement]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  obtain ⟨c1, c2⟩ := floor_div_mul_bounds hη u
  rcases hu with hu | hu <;> linarith

theorem complement_isStep (hη : 0 < η') (τ : G) : IsStepConstant η' (gridWindowComplement η' L n F τ) := by
  intro u
  simp only [gridWindowComplement, floor_mul_floor_div_self hη]

theorem complement_nat_valued (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n) (hNatValued2 : ∀ τ u, ∃ m : ℕ, F τ u = m)
    (τ : G) (u : ℝ) : ∃ m : ℕ, gridWindowComplement η' L n F τ u = m := by
  simp only [gridWindowComplement]
  split_ifs
  · obtain ⟨m1, hm1⟩ := hNatValued2 τ (⌊u / η'⌋ * η' - L)
    obtain ⟨hFAtEndpointLower, hFAtEndpointUpper⟩ := hNatValued2 τ ((⌊u / η'⌋ + 1) * η' - L)
    have h1 : (m1 : ℝ) ≤ n := by rw [← hm1]; exact hFn τ _
    have h2 : (hFAtEndpointLower : ℝ) ≤ n := by rw [← hFAtEndpointUpper]; exact hFn τ _
    have hmax : max m1 hFAtEndpointLower ≤ n := max_le (by exact_mod_cast h1) (by exact_mod_cast h2)
    refine ⟨n - max m1 hFAtEndpointLower, ?_⟩
    rw [hm1, hFAtEndpointUpper, Nat.cast_sub hmax, Nat.cast_max]
  · exact ⟨0, by simp⟩

theorem add_complement_shift_le (hη : 0 < η') (hFn : ∀ τ u, F τ u ≤ n) (hRegular8 : ∀ τ, IsStepConstant η' (F τ)) (τ : G) (u : ℝ) :
    F τ u + gridWindowComplement η' L n F τ (u + L) ≤ n := by
  simp only [gridWindowComplement]
  split_ifs with h
  · obtain ⟨c1, c2⟩ := floor_div_mul_bounds hη (u + L)
    have hs := cell_const_eq_left_or_right hη (hRegular8 τ) (a := (⌊(u + L) / η'⌋ : ℝ) * η' - L) (u := u)
      (by linarith) (by linarith)
    have e : (⌊(u + L) / η'⌋ : ℝ) * η' - L + η' = ((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L := by ring
    rw [e] at hs
    rcases hs with hs | hs
    · rw [hs]
      linarith [le_max_left (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
    · rw [hs]
      linarith [le_max_right (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
  · rw [add_zero]
    exact hFn τ u

private theorem integral_complement_ge (hη : 0 < η') (hl : 0 ≤ l) (hLLe : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (hRegular8 : ∀ τ, IsStepConstant η' (F τ))
    (hIndexJ : ∀ τ, jumpCount η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    (n : ℝ) * L - (∫ u in (0 : ℝ)..l, F τ u) - n * η' * (J + 4) ≤ ∫ u in L..2 * L, gridWindowComplement η' L n F τ u := by
  have hStep49 := hIndexJ τ
  unfold jumpCount at hStep49
  obtain ⟨points4, hSetDef5⟩ : ∃ points4 : Finset ℤ, points4 = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← hSetDef5] at hStep49
  obtain ⟨B, hBDef⟩ : ∃ B : Finset ℤ,
      B = insert ⌊L / η'⌋ (insert ⌊2 * L / η'⌋ (points4.image (· - ⌊-L / η'⌋))) := ⟨_, rfl⟩
  have hBc : (B.card : ℝ) ≤ J + 4 := by
    have h1 : B.card ≤ points4.card + 2 := by
      rw [hBDef]
      exact card_insert_insert_image_sub_le _ _ _ _
    have h2 : B.card ≤ J + 4 := by omega
    exact_mod_cast h2
  have hFTauMeasurable : Measurable (F τ) := measurable_of_cell_const (hRegular8 τ)
  have hIntervalInt2 : IntervalIntegrable (fun u => F τ (u - L)) MeasureTheory.volume L (2 * L) :=
    intervalIntegrable_of_abs_le (hFTauMeasurable.comp (measurable_id.sub_const L)) n
      (fun u => by show |F τ (u - L)| ≤ n; rw [abs_of_nonneg (hF0 τ _)]; exact hFn τ _) _ _
  have ib : IntervalIntegrable (fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      MeasureTheory.volume L (2 * L) :=
    intervalIntegrable_of_abs_le (measurable_of_cell_const (η' := η') (f := fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      (fun u => by simp only [floor_mul_floor_div_self hη])) 1 (fun u => by split_ifs <;> norm_num) _ _
  have hStepIntervalIntegrable : IntervalIntegrable (gridWindowComplement η' L n F τ) MeasureTheory.volume L (2 * L) :=
    intervalIntegrable_of_abs_le (measurable_of_cell_const (complement_isStep hη τ)) n
      (fun u => by rw [abs_of_nonneg (complement_nonneg hFn τ u)]; exact complement_le hF0 τ u) _ _
  have hStepLowerBound : ∀ u ∈ Set.Icc L (2 * L),
      ((n : ℝ) - F τ (u - L)) - n * (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ gridWindowComplement η' L n F τ u := by
    intro u hu
    by_cases hk : ⌊u / η'⌋ ∈ B
    · rw [if_pos hk, mul_one]
      linarith [hF0 τ (u - L), complement_nonneg (η' := η') (L := L) hFn τ u]
    · rw [if_neg hk, mul_zero, sub_zero]
      rw [hBDef] at hk
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hk
      obtain ⟨hKLower, hKUpper, hThreeLeK⟩ := hk
      obtain ⟨c1, c2⟩ := floor_div_mul_bounds hη u
      have lo : ⌊L / η'⌋ ≤ ⌊u / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.1 hη.le)
      have hi : ⌊u / η'⌋ ≤ ⌊2 * L / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.2 hη.le)
      have lo' : ⌊L / η'⌋ + 1 ≤ ⌊u / η'⌋ := by omega
      have hi' : ⌊u / η'⌋ + 1 ≤ ⌊2 * L / η'⌋ := by omega
      obtain ⟨hGridLower, hGridUpper⟩ := cell_subset_Icc_of_floor_bounds hη lo' hi'
      have hnj : F τ ((⌊u / η'⌋ : ℝ) * η' - L) = F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L) := by
        by_contra hNonzero
        refine hThreeLeK (⌊u / η'⌋ + ⌊-L / η'⌋) ?_ (by ring)
        rw [hSetDef5]
        exact jump_index_mem_filter_Ico hη hFs τ (cell_const_jump_of_shifted_jump hη (hRegular8 τ) L _ hNonzero)
      simp only [gridWindowComplement]
      rw [if_pos ⟨hGridLower, hGridUpper⟩]
      rcases cell_const_eq_left_or_right hη (hRegular8 τ) (a := (⌊u / η'⌋ : ℝ) * η' - L) (u := u - L)
        (by linarith) (by linarith) with h | h
      · have hMaxEq6 : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, ← hnj, max_self]
        linarith
      · have e : (⌊u / η'⌋ : ℝ) * η' - L + η' = ((⌊u / η'⌋ : ℝ) + 1) * η' - L := by ring
        rw [e] at h
        have hMaxEq6 : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, hnj, max_self]
        linarith
  have hmono := intervalIntegral.integral_mono_on (by linarith : L ≤ 2 * L)
    ((intervalIntegrable_const.sub hIntervalInt2).sub (ib.const_mul (n : ℝ))) hStepIntervalIntegrable hStepLowerBound
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub hIntervalInt2) (ib.const_mul (n : ℝ)),
    intervalIntegral.integral_sub intervalIntegrable_const hIntervalInt2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hshift : ∫ u in L..2 * L, F τ (u - L) = ∫ u in (0 : ℝ)..l, F τ u :=
    integral_shift_eq_integral_zero (hRegular8 τ) (M := n) (fun u => by rw [abs_of_nonneg (hF0 τ u)]; exact hFn τ u)
      (fun u hu => hFs τ u (Or.inr hu)) hLLe
  have hGridEstimate := integral_floor_mem_indicator_le hη (by linarith : L ≤ 2 * L) B
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlast : (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤
      n * η' * (J + 4) := by
    calc (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ n * (η' * B.card) :=
          mul_le_mul_of_nonneg_left hGridEstimate hn
      _ ≤ n * (η' * (J + 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBc hη.le) hn
      _ = n * η' * (J + 4) := by ring
  rw [hshift] at hmono
  linarith

theorem sum_integral_complement_ge (hη : 0 < η') (hl : 0 ≤ l) (hLLe : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (hRegular8 : ∀ τ, IsStepConstant η' (F τ))
    (hIndexJ : ∀ τ, jumpCount η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) :
    (Fintype.card G : ℝ) * n * L - mass2 l F - Fintype.card G * n * η' * (J + 4) ≤
      ∑ τ : G, ∫ u in L..2 * L, gridWindowComplement η' L n F τ u := by
  have hs := Finset.sum_le_sum (fun τ (_ : τ ∈ Finset.univ) =>
    integral_complement_ge hη hl hLLe hF0 hFn hFs hRegular8 hIndexJ τ)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold mass2
  linarith

theorem complement_jumps_le (hη : 0 < η') (hl : 0 ≤ l) (hLLe : l ≤ L) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0)
    (hRegular8 : ∀ τ, IsStepConstant η' (F τ)) (hIndexJ : ∀ τ, jumpCount η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    jumpCount η' (gridWindowComplement η' L n F τ) (⌊L / η'⌋ - 1) (⌈2 * L / η'⌉ + 1) ≤ 2 * J + 4 := by
  have hStep49 := hIndexJ τ
  unfold jumpCount at hStep49 ⊢
  obtain ⟨points4, hSetDef5⟩ : ∃ points4 : Finset ℤ, points4 = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← hSetDef5] at hStep49
  refine (Finset.card_le_card (t := points4.image (· - ⌊-L / η'⌋) ∪ points4.image (· - ⌊-L / η'⌋ - 1) ∪
    {⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1}) ?_).trans ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨-, hk⟩ := hk
    have e := complement_at_grid (L := L) (n := n) (F := F) hη τ (k + 1)
    push_cast at e
    rw [complement_at_grid hη τ k, e] at hk
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hk with h1 h2 h2
    · by_cases hAB : F τ ((k : ℝ) * η' - L) = F τ (((k : ℝ) + 1) * η' - L)
      · have hBC : F τ (((k : ℝ) + 1) * η' - L) ≠ F τ (((k : ℝ) + 1 + 1) * η' - L) := by
          intro hBC
          apply hk
          rw [hAB, hBC]
        have hj := cell_const_jump_of_shifted_jump hη (hRegular8 τ) L (k + 1) (by push_cast; exact hBC)
        exact Or.inl (Or.inr ⟨k + 1 + ⌊-L / η'⌋, by rw [hSetDef5]; exact jump_index_mem_filter_Ico hη hFs τ hj, by ring⟩)
      · exact Or.inl (Or.inl ⟨k + ⌊-L / η'⌋, by
          rw [hSetDef5]; exact jump_index_mem_filter_Ico hη hFs τ (cell_const_jump_of_shifted_jump hη (hRegular8 τ) L k hAB), by ring⟩)
    · have := floor_two_mul_div_eq_succ hη h1 h2
      right; right; omega
    · have := ceil_div_eq_succ_of_cell_enter hη h1 h2
      right; left; omega
    · exact absurd rfl hk
  · have h1 := Finset.card_union_le (points4.image (· - ⌊-L / η'⌋) ∪ points4.image (· - ⌊-L / η'⌋ - 1))
      ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ)
    have h2 := Finset.card_union_le (points4.image (· - ⌊-L / η'⌋)) (points4.image (· - ⌊-L / η'⌋ - 1))
    have h3 := Finset.card_image_le (s := points4) (f := (· - ⌊-L / η'⌋))
    have h4 := Finset.card_image_le (s := points4) (f := (· - ⌊-L / η'⌋ - 1))
    have h5 : ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    omega

end Block

theorem blockLength_pos_and_le {η' : ℝ} (hη : 0 < η') (hEtaLe : η' ≤ 1 / 10) :
    0 < blockLength η' ∧ η' * blockLength η' ≤ Real.log 2 := by
  have hLogBound28 : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h1 : 1 ≤ Real.log 2 / η' := by rw [le_div_iff₀ hη]; linarith
  refine ⟨Nat.floor_pos.2 h1, ?_⟩
  have h2 : (blockLength η' : ℝ) ≤ Real.log 2 / η' := Nat.floor_le (le_trans zero_le_one h1)
  calc η' * (blockLength η' : ℝ) ≤ η' * (Real.log 2 / η') := mul_le_mul_of_nonneg_left h2 hη.le
    _ = Real.log 2 := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hη.ne']

theorem blockCount_le {η' L : ℝ} (hη : 0 < η') (hEtaLe : η' ≤ 1 / 10) (hL : 2 ≤ L) :
    (blockCount2 η' L : ℝ) ≤ 3 * L := by
  obtain ⟨hW, -⟩ := blockLength_pos_and_le hη hEtaLe
  have hLogBound28 : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hWl : Real.log 2 / η' < (blockLength η' : ℝ) + 1 := Nat.lt_floor_add_one _
  have hEtaWidthLower : (59 : ℝ) / 100 ≤ η' * blockLength η' := by
    have := (div_lt_iff₀ hη).1 hWl
    nlinarith
  have hc := Nat.ceil_lt_add_one
    (div_nonneg (by linarith : (0 : ℝ) ≤ L) (by linarith : (0 : ℝ) ≤ η' * blockLength η'))
  have hq : L / (η' * blockLength η') ≤ L / (59 / 100) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hEtaWidthLower
  unfold blockCount2
  push_cast
  have : L / (59 / 100) = 100 / 59 * L := by ring
  linarith

section StepFunctions

variable {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ}

theorem sum_blocks_eq (hη : 0 < η') (hEtaLe : η' ≤ 1 / 10) (hL : 0 ≤ L) (τ : G) (u : ℝ) :
    ∑ i ∈ Finset.range (blockCount2 η' L), complementBlock η' L n F i τ u = gridWindowComplement η' L n F τ u := by
  by_cases hp : gridWindowComplement η' L n F τ u = 0
  · rw [hp]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    unfold complementBlock
    split_ifs
    · exact hp
    · rfl
  · obtain ⟨hW, -⟩ := blockLength_pos_and_le hη hEtaLe
    have hGridCellBounds : L ≤ (⌊u / η'⌋ : ℝ) * η' ∧ ((⌊u / η'⌋ : ℝ) + 1) * η' ≤ 2 * L := by
      by_contra hc
      exact hp (by simp only [gridWindowComplement]; rw [if_neg hc])
    have hWidthPos4 : (0 : ℤ) < (blockLength η' : ℤ) := by exact_mod_cast hW
    have hWr : (0 : ℝ) < (blockLength η' : ℝ) := by exact_mod_cast hW
    have hCeilLeFloor : ⌈L / η'⌉ ≤ ⌊u / η'⌋ := Int.ceil_le.2 ((div_le_iff₀ hη).2 hGridCellBounds.1)
    have hBlockIndexNonneg : 0 ≤ (⌊u / η'⌋ - ⌈L / η'⌉) / (blockLength η' : ℤ) := Int.ediv_nonneg (by omega) hWidthPos4.le
    have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (blockLength η' : ℤ)
    have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) hWidthPos4.ne'
    have hqW : (blockLength η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (blockLength η' : ℤ) : ℤ) : ℝ) ≤ L / η' := by
      have h1 : (blockLength η' : ℤ) * ((⌊u / η'⌋ - ⌈L / η'⌉) / (blockLength η' : ℤ)) ≤ ⌊u / η'⌋ - ⌈L / η'⌉ := by
        linarith
      have hWidthMulIndexLe : (blockLength η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (blockLength η' : ℤ) : ℤ) : ℝ) ≤
          (⌊u / η'⌋ : ℝ) - ⌈L / η'⌉ := by exact_mod_cast h1
      have h2 : L / η' ≤ (⌈L / η'⌉ : ℝ) := Int.le_ceil _
      have h3 : (⌊u / η'⌋ : ℝ) + 1 ≤ 2 * L / η' := (le_div_iff₀ hη).2 hGridCellBounds.2
      have h4 : 2 * L / η' = 2 * (L / η') := by ring
      linarith
    have hBlockIndexLe : (((⌊u / η'⌋ - ⌈L / η'⌉) / (blockLength η' : ℤ) : ℤ) : ℝ) ≤ L / (η' * blockLength η') := by
      rw [← div_div, le_div_iff₀ hWr, mul_comm]
      exact hqW
    have hmem : ((⌊u / η'⌋ - ⌈L / η'⌉) / (blockLength η' : ℤ)).toNat ∈ Finset.range (blockCount2 η' L) := by
      rw [Finset.mem_range]
      unfold blockCount2
      have h5 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (blockLength η' : ℤ)).toNat : ℝ) ≤ ⌈L / (η' * blockLength η')⌉₊ := by
        have hBlockIndexCastEq : (((⌊u / η'⌋ - ⌈L / η'⌉) / (blockLength η' : ℤ)).toNat : ℝ) =
            (((⌊u / η'⌋ - ⌈L / η'⌉) / (blockLength η' : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hBlockIndexNonneg
        rw [hBlockIndexCastEq]
        exact hBlockIndexLe.trans (Nat.le_ceil _)
      have h7 : ((⌊u / η'⌋ - ⌈L / η'⌉) / (blockLength η' : ℤ)).toNat ≤ ⌈L / (η' * blockLength η')⌉₊ := by
        exact_mod_cast h5
      omega
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · unfold complementBlock
      rw [if_pos ⟨hCeilLeFloor, (Int.toNat_of_nonneg hBlockIndexNonneg).symm⟩]
    · intro i _ hi
      unfold complementBlock
      rw [if_neg]
      rintro ⟨-, h⟩
      apply hi
      rw [h]
      simp

theorem block_isStep (hη : 0 < η') (i : ℕ) (τ : G) : IsStepConstant η' (complementBlock η' L n F i τ) := by
  intro u
  simp only [complementBlock, gridWindowComplement, floor_mul_floor_div_self hη]

theorem block_eq_zero_outside (hη : 0 < η') (hEtaLe : η' ≤ 1 / 10) (i : ℕ) (τ : G) {u : ℝ}
    (hu : u < (⌈L / η'⌉ + i * blockLength η') * η' ∨ (⌈L / η'⌉ + (i + 1) * blockLength η') * η' ≤ u) :
    complementBlock η' L n F i τ u = 0 := by
  obtain ⟨hW, -⟩ := blockLength_pos_and_le hη hEtaLe
  unfold complementBlock
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have hWidthPos4 : (0 : ℤ) < (blockLength η' : ℤ) := by exact_mod_cast hW
  have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (blockLength η' : ℤ)
  have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) hWidthPos4.ne'
  have hRemainderLtWidth := Int.emod_lt_of_pos (⌊u / η'⌋ - ⌈L / η'⌉) hWidthPos4
  rw [h2] at e1
  have hm : (blockLength η' : ℤ) * (i : ℤ) = (i : ℤ) * (blockLength η' : ℤ) := mul_comm _ _
  have lo : ⌈L / η'⌉ + (i : ℤ) * (blockLength η' : ℤ) ≤ ⌊u / η'⌋ := by linarith
  have hi : ⌊u / η'⌋ + 1 ≤ ⌈L / η'⌉ + ((i : ℤ) + 1) * (blockLength η' : ℤ) := by linarith
  have lo' : ((⌈L / η'⌉ : ℝ) + (i : ℝ) * (blockLength η' : ℝ)) ≤ ⌊u / η'⌋ := by exact_mod_cast lo
  have hi' : (⌊u / η'⌋ : ℝ) + 1 ≤ (⌈L / η'⌉ : ℝ) + ((i : ℝ) + 1) * (blockLength η' : ℝ) := by
    exact_mod_cast hi
  obtain ⟨c1, c2⟩ := floor_div_mul_bounds hη u
  rcases hu with hu | hu
  · have := mul_le_mul_of_nonneg_right lo' hη.le
    linarith
  · have := mul_le_mul_of_nonneg_right hi' hη.le
    linarith

theorem blocks_disjoint {i i' : ℕ} (hi : i ≠ i') (τ : G) (u : ℝ) :
    complementBlock η' L n F i τ u = 0 ∨ complementBlock η' L n F i' τ u = 0 := by
  unfold complementBlock
  by_cases h : ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (blockLength η' : ℤ) = i
  · right
    rw [if_neg]
    rintro ⟨-, h'⟩
    exact hi (by exact_mod_cast h.2.symm.trans h')
  · left
    rw [if_neg h]

end StepFunctions

end ZetaTheory
