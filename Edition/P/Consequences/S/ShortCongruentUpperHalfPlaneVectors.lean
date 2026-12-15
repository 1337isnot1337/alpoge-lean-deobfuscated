/- Reading edition
Constructs at least 2M nonzero integer pairs in prescribed residue classes modulo M
satisfying ‖cτ + d‖² ≤ 8M³ Im τ for the specified height range.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma exists_congruent_int_in_interval (M : ℕ) (hM : 0 < M) (r : ℤ) (a : ℝ) :
    ∃ n : ℤ, n ≡ r [ZMOD M] ∧ a ≤ n ∧ (n : ℝ) < a + M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have ht : (M : ℝ) * ((a - r) / M) = a - r := by field_simp
  refine ⟨r + M * ⌈(a - r) / M⌉, ?_, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-⌈(a - r) / M⌉, by ring⟩
  · have h := mul_le_mul_of_nonneg_left (Int.le_ceil ((a - r) / M)) hM'.le
    push_cast
    linarith
  · have h := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((a - r) / M)) hM'
    push_cast
    linarith

theorem exists_many_short_congruent_vectors : ShortLatticeVectorsInResidueClass := by
  intro M τ c₀ d₀ hM hy1 hy2
  set x := τ.re with hx
  set y := τ.im with hy
  have hMPos : 0 < M := hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hy0 : 0 < y := by linarith
  choose base hbase using exists_congruent_int_in_interval M hMPos
  set u := Real.sqrt (16 * M / y) with hu
  set v := Real.sqrt (16 * M * y) with hWitness
  set P := ⌊u⌋₊ with hP
  set Q := ⌊v⌋₊ with hQ
  have hu0 : 0 ≤ 16 * (M : ℝ) / y := by positivity
  have hNz2 : 0 ≤ 16 * (M : ℝ) * y := by positivity
  have huu2 : u ^ 2 = 16 * M / y := Real.sq_sqrt hu0
  have hVEq : v ^ 2 = 16 * M * y := Real.sq_sqrt hNz2
  have hu2 : 2 ≤ u := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hy0]; nlinarith)
  have hVSpec3 : 2 ≤ v := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have huv : u * v = 16 * M := by
    have h : (u * v) ^ 2 = (16 * M) ^ 2 := by
      rw [mul_pow, huu2, hVEq]
      field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h
  have hPEq2 : (P : ℝ) ≤ u := Nat.floor_le (Real.sqrt_nonneg _)
  have hQAux2 : (Q : ℝ) ≤ v := Nat.floor_le (Real.sqrt_nonneg _)
  have hPAux10 : (2 : ℝ) ≤ P := by exact_mod_cast Nat.le_floor (by exact_mod_cast hu2)
  have hQAux27 : (2 : ℝ) ≤ Q := by exact_mod_cast Nat.le_floor (by exact_mod_cast hVSpec3)
  have hPApprox2 : u < P + 1 := Nat.lt_floor_add_one u
  have hQApprox2 : v < Q + 1 := Nat.lt_floor_add_one v
  have hPBound11 : (P : ℝ) ^ 2 * y ≤ 16 * M := by
    have h : (P : ℝ) ^ 2 ≤ 16 * M / y := by rw [← huu2]; gcongr
    rwa [le_div_iff₀ hy0] at h
  have hQSquare : (Q : ℝ) ^ 2 ≤ 16 * M * y := by rw [← hVEq]; gcongr
  have hPQ : 2 * M + 1 ≤ P * Q := by
    have huBound6 : 2 * u ≤ 3 * P := by linarith
    have hvAux11 : 2 * v ≤ 3 * Q := by linarith
    have hGrowth : (2 * u) * (2 * v) ≤ (3 * P) * (3 * Q) :=
      mul_le_mul huBound6 hvAux11 (by linarith) (by positivity)
    have : (2 * M + 1 : ℝ) ≤ P * Q := by nlinarith
    exact_mod_cast this
  set c : ℕ → ℤ := fun j => base c₀ (-((M : ℝ) * P) / 2) + M * j with hc
  set g : ℕ × ℕ → ℤ × ℤ := fun p =>
    (c p.1, base d₀ (-((c p.1 : ℝ) * x) - M * Q / 2) + M * p.2) with hg
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hMPos.ne'
  have hginj : Function.Injective g := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    simp only [hg, hc, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hj : (j : ℤ) = j' := mul_left_cancel₀ hMz (by linarith)
    have hj' : j = j' := by exact_mod_cast hj
    subst hj'
    have hk : (k : ℤ) = k' := mul_left_cancel₀ hMz (by linarith)
    have hk' : k = k' := by exact_mod_cast hk
    rw [hk']
  refine ⟨((Finset.range P ×ˢ Finset.range Q).image g).erase 0, ?_, ?_⟩
  · have h1 := Finset.pred_card_le_card_erase (s := (Finset.range P ×ˢ Finset.range Q).image g) (a := 0)
    rw [Finset.card_image_of_injective _ hginj, Finset.card_product, Finset.card_range,
      Finset.card_range] at h1
    omega
  intro w hw
  rw [Finset.mem_erase, Finset.mem_image] at hw
  obtain ⟨hw0, ⟨j, k⟩, hjk, rfl⟩ := hw
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjk
  obtain ⟨hj, hk⟩ := hjk
  refine ⟨hw0, Int.add_modulus_mul_modEq_iff.mpr (hbase _ _).1, Int.add_modulus_mul_modEq_iff.mpr (hbase _ _).1, ?_⟩
  obtain ⟨-, hc1, hcBound3⟩ := hbase c₀ (-((M : ℝ) * P) / 2)
  obtain ⟨-, hBasicBound, hDistLe5⟩ := hbase d₀ (-((c j : ℝ) * x) - M * Q / 2)
  have hj1 : (j : ℝ) + 1 ≤ P := by exact_mod_cast Nat.succ_le_of_lt hj
  have hkBound5 : (k : ℝ) + 1 ≤ Q := by exact_mod_cast Nat.succ_le_of_lt hk
  have hMAux13 := mul_le_mul_of_nonneg_left hj1 (Nat.cast_nonneg M)
  have hMk := mul_le_mul_of_nonneg_left hkBound5 (Nat.cast_nonneg M)
  have hMjNonneg : (0 : ℝ) ≤ M * j := by positivity
  have hMkPos : (0 : ℝ) ≤ M * k := by positivity
  have hcj : ((c j : ℤ) : ℝ) = base c₀ (-((M : ℝ) * P) / 2) + M * j := by simp [hc]
  set hInvol : ℤ := base d₀ (-((c j : ℝ) * x) - M * Q / 2) + M * k with hDegreeLe
  have hdkCast : (hInvol : ℝ) = base d₀ (-((c j : ℝ) * x) - M * Q / 2) + M * k := by simp [hDegreeLe]
  have hComp24 : ((c j : ℝ)) ^ 2 ≤ ((M : ℝ) * P / 2) ^ 2 := by
    apply sq_le_sq' <;> linarith
  have hDistSq : ((c j : ℝ) * x + hInvol) ^ 2 ≤ ((M : ℝ) * Q / 2) ^ 2 := by
    apply sq_le_sq' <;> linarith
  have hnorm : ‖((c j : ℤ) : ℂ) * (τ : ℂ) + ((hInvol : ℤ) : ℂ)‖ ^ 2 =
      ((c j : ℝ) * y) ^ 2 + ((c j : ℝ) * x + hInvol) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [hx, hy]
    ring
  show ‖((c j : ℤ) : ℂ) * (τ : ℂ) + ((hInvol : ℤ) : ℂ)‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * y
  rw [hnorm]
  have h1 : ((c j : ℝ) * y) ^ 2 ≤ 4 * (M : ℝ) ^ 3 * y :=
    calc ((c j : ℝ) * y) ^ 2 = (c j : ℝ) ^ 2 * y ^ 2 := by ring
      _ ≤ ((M : ℝ) * P / 2) ^ 2 * y ^ 2 := by gcongr
      _ = (M : ℝ) ^ 2 / 4 * ((P : ℝ) ^ 2 * y) * y := by ring
      _ ≤ (M : ℝ) ^ 2 / 4 * (16 * M) * y := by gcongr
      _ = 4 * (M : ℝ) ^ 3 * y := by ring
  have h2 : ((c j : ℝ) * x + hInvol) ^ 2 ≤ 4 * (M : ℝ) ^ 3 * y :=
    calc ((c j : ℝ) * x + hInvol) ^ 2 ≤ ((M : ℝ) * Q / 2) ^ 2 := hDistSq
      _ = (M : ℝ) ^ 2 / 4 * (Q : ℝ) ^ 2 := by ring
      _ ≤ (M : ℝ) ^ 2 / 4 * (16 * M * y) := by gcongr
      _ = 4 * (M : ℝ) ^ 3 * y := by ring
  linarith

end ArithmeticResults
