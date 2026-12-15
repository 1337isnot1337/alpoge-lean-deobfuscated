/- Reading edition
Shows that a negative-discriminant integer matrix is non-scalar mod p and constructs an
integer matrix relating fixed points that is a nonzero multiple of ψ mod p with bounded
determinant.
-/

module

public import P.AdditionalResults.M.ModularReductionWitnessPredicate
public import P.AdditionalResults.L.LatticePointsOnLinesModPrime
public import P.AdditionalResults.C.CentralizerOfNonScalar2x2Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped UpperHalfPlane

namespace ModularAction

private theorem map_ne_scalar_of_neg_disc {p : ℕ} (hp : p.Prime) {l : ℕ} (hl : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = l) (hdisc : A.trace ^ 2 < 4 * l) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro h
  have e : ∀ i j, ((A i j : ℤ) : ZMod p) = (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) i j :=
    fun i j => by rw [← h, Matrix.map_apply]
  have hEntry00 := e 0 0
  have hEntry01 := e 0 1
  have hLowerLeft := e 1 0
  have hLowerRight := e 1 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero] at hEntry00 hEntry01 hLowerLeft hLowerRight
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hEntry01
  obtain ⟨u', hu'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hLowerLeft
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).mp
    (by push_cast; rw [hEntry00, hLowerRight, sub_self])
  rw [Matrix.det_fin_two] at hA
  rw [Matrix.trace_fin_two] at hdisc
  have hDiscrFactorization : 4 * (l : ℤ) - (A 0 0 + A 1 1) ^ 2 = (p : ℤ) ^ 2 * (-(w ^ 2) - 4 * u * u') := by
    rw [← hA]
    linear_combination (-(A 0 0 - A 1 1) - p * w) * hw - 4 * A 1 0 * hu - 4 * p * u * hu'
  have hl' : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hl
  have hpos : 0 < (p : ℤ) ^ 2 * (-(w ^ 2) - 4 * u * u') := by rw [← hDiscrFactorization]; linarith
  have hp2 : 0 < (p : ℤ) ^ 2 := by have := hp.pos; positivity
  have hm : 1 ≤ -(w ^ 2) - 4 * u * u' := by
    have := pos_of_mul_pos_right hpos hp2.le
    omega
  nlinarith [sq_nonneg (A 0 0 + A 1 1)]

theorem exists_witness_proportional_mod_p {p : ℕ} (hp : p.Prime) {l : ℕ}
    (hlSmall2 : 16 * l ^ 2 < 3 * p) {A₁ A₂ Y : Matrix (Fin 2) (Fin 2) ℤ} (hA₁ : A₁.det = l)
    (hdisc : A₁.trace ^ 2 < 4 * l) {τ₁ τ₂ : ℍ} (hτ : IsMobiusTransform A₁ τ₁ τ₁) (hY : IsMobiusTransform Y τ₁ τ₂)
    (hDetLe6 : 3 * Y.det ≤ 4 * l)
    (hIntertwine9 : Y * A₁ = A₂ * Y) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (hPsi9 : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, IsMobiusTransform X₀ τ₁ τ₂ ∧
      (∃ c : ZMod p, c ≠ 0 ∧ X₀.map ((↑) : ℤ → ZMod p) = c • ψ) ∧
      3 * X₀.det ≤ 16 * l ^ 2 * p := by
  classical
  have := Fact.mk hp
  have hl : (1 : ℤ) ≤ l := by
    have : (0 : ℤ) < 4 * l := lt_of_le_of_lt (sq_nonneg _) hdisc
    omega
  have hSixteenLSqLt : (16 * (l : ℤ) ^ 2) < 3 * p := by exact_mod_cast hlSmall2
  have hDetYPos : 0 < Y.det := hY.1
  have hDetYLtP : Y.det < p := by nlinarith
  have hmul : ∀ M N : Matrix (Fin 2) (Fin 2) ℤ,
      (M * N).map ((↑) : ℤ → ZMod p) = M.map (↑) * N.map (↑) := fun M N => by
    simpa using Matrix.map_mul (L := M) (M := N) (f := Int.castRingHom (ZMod p))
  have hDetMapCast : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
      (M.map ((↑) : ℤ → ZMod p)).det = ((M.det : ℤ) : ZMod p) := fun M => by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp
  have hFourLLtPSq : 4 * l < p ^ 2 := by
    have h1 : 1 ≤ l := by exact_mod_cast hl
    have hSixLeP : 6 ≤ p := by nlinarith
    nlinarith
  have hs : ∀ s : ZMod p, A₁.map ((↑) : ℤ → ZMod p) ≠ s • 1 :=
    map_ne_scalar_of_neg_disc hp hFourLLtPSq hA₁ hdisc
  set yModP := Y.map ((↑) : ℤ → ZMod p) with hDetEq35
  set MultiplicityBound := A₁.map ((↑) : ℤ → ZMod p) with hAOneModDef
  set SimultaneousGrowth := A₂.map ((↑) : ℤ → ZMod p) with hALePowTwo
  have hDetYModUnit : IsUnit yModP.det := by
    rw [isUnit_iff_ne_zero, hDetEq35, hDetMapCast]
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    have := Int.le_of_dvd hDetYPos hd
    omega
  have hYIntertwines : yModP * MultiplicityBound = SimultaneousGrowth * yModP := by rw [hDetEq35, hAOneModDef, hALePowTwo, ← hmul, ← hmul, hIntertwine9]
  obtain ⟨N, hN⟩ : ∃ N, N = yModP⁻¹ * ψ := ⟨_, rfl⟩
  have hYModMulN : yModP * N = ψ := by
    rw [hN, ← mul_assoc, Matrix.mul_nonsing_inv _ hDetYModUnit, one_mul]
  have hcomm : Commute N MultiplicityBound := by
    have e : yModP * (N * MultiplicityBound) = yModP * (MultiplicityBound * N) := by
      calc yModP * (N * MultiplicityBound) = (yModP * N) * MultiplicityBound := (mul_assoc _ _ _).symm
        _ = SimultaneousGrowth * (yModP * N) := by rw [hYModMulN, hPsi9]
        _ = (SimultaneousGrowth * yModP) * N := (mul_assoc _ _ _).symm
        _ = (yModP * MultiplicityBound) * N := by rw [hYIntertwines]
        _ = yModP * (MultiplicityBound * N) := mul_assoc _ _ _
    have e' := congrArg (yModP⁻¹ * ·) e
    simp only [← mul_assoc, Matrix.nonsing_inv_mul _ hDetYModUnit, one_mul] at e'
    exact e'
  obtain ⟨a₀, b₀, hab⟩ := Matrix.eq_add_smul_of_commute_not_scalar hs hcomm
  have hPairNotBothZero : ¬(a₀ = 0 ∧ b₀ = 0) := by
    rintro ⟨h0, h1⟩
    apply hψ
    rw [← hYModMulN, hab, h0, h1]
    simp
  set v : Fin 2 → ℤ := ![(a₀.val : ℤ), (b₀.val : ℤ)] with hvDef2
  have hcast : ∀ c : ZMod p, (((c.val : ℤ)) : ZMod p) = c := fun c => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hNotBothDivisible : ¬((p : ℤ) ∣ v 0 ∧ (p : ℤ) ∣ v 1) := by
    rintro ⟨h0, h1⟩
    apply hPairNotBothZero
    have e0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h0
    have e1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h1
    simp only [hvDef2, Matrix.cons_val_zero, Matrix.cons_val_one, hcast] at e0 e1
    exact ⟨e0, e1⟩
  set s := Nat.sqrt p with hsDef2
  have hPLtSuccSq : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have hSSqLeP : s * s ≤ p := Nat.sqrt_le p
  have hslt : s < p := Nat.sqrt_lt_self hp.one_lt
  have hSmallVectorBound := Int.box_card_le_mul_card_cross_ne_zero hp v (fun _ => s)
  obtain ⟨x, hx⟩ : (Finset.filter (fun x : Fin 2 → ℤ => x ≠ 0 ∧ (p : ℤ) ∣ x 0 * v 1 - x 1 * v 0)
      (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(s : ℤ)) s)).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    simp only [h0, zero_add, mul_one] at hSmallVectorBound
    omega
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
  obtain ⟨hXMem, hx0, hxv⟩ := hx
  obtain ⟨k, hk⟩ := (Int.exists_multiple_iff_dvd_cross hp hNotBothDivisible x).mpr hxv
  have hXCastEqMulV : ∀ i, (x i : ZMod p) = (k : ZMod p) * ((v i : ℤ) : ZMod p) := fun i => by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hk i)
    push_cast at this
    exact sub_eq_zero.mp this
  have hXZeroCast : (x 0 : ZMod p) = (k : ZMod p) * a₀ := by
    rw [hXCastEqMulV 0]; simp [hvDef2]
  have hXOneCast : (x 1 : ZMod p) = (k : ZMod p) * b₀ := by
    rw [hXCastEqMulV 1]; simp [hvDef2]
  have habs : ∀ i, |x i| ≤ s := fun i => abs_le.mpr (Finset.mem_Icc.mp (hXMem i))
  have hKCastNe : (k : ZMod p) ≠ 0 := by
    intro h0
    apply hx0
    ext i
    have hi : (x i : ZMod p) = 0 := by rw [hXCastEqMulV i, h0, zero_mul]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi
    exact Int.eq_zero_of_abs_lt_dvd hd (lt_of_le_of_lt (habs i) (by exact_mod_cast hslt))
  set a := x 0 with haDef
  set b := x 1 with hbDef2
  have hsq : ∀ i, x i ^ 2 ≤ p := fun i => by
    have h1 := abs_le.mp (habs i)
    have h2 : ((s * s : ℕ) : ℤ) ≤ p := by exact_mod_cast hSSqLeP
    push_cast at h2
    nlinarith [h1.1, h1.2]
  have hASqLeP : a ^ 2 ≤ p := hsq 0
  have hb2 : b ^ 2 ≤ p := hsq 1
  have hANeOrBNe : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hx0
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  set M : Matrix (Fin 2) (Fin 2) ℤ := a • 1 + b • A₁ with hM
  set t := A₁.trace with ht
  have hMEntry : ∀ i j, M i j = (if i = j then a else 0) + b * A₁ i j := fun i j => by
    rw [hM, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      smul_eq_mul]
    split_ifs <;> ring
  have hMTopLeft : M 0 0 = a + b * A₁ 0 0 := by rw [hMEntry]; simp
  have hMTopRight : M 0 1 = b * A₁ 0 1 := by rw [hMEntry]; simp
  have hMBottomLeft : M 1 0 = b * A₁ 1 0 := by rw [hMEntry]; simp
  have hMBottomRight : M 1 1 = a + b * A₁ 1 1 := by rw [hMEntry]; simp
  have hDetMFormula : M.det = a ^ 2 + a * b * t + b ^ 2 * l := by
    rw [← hA₁, ht, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two, hMTopLeft, hMTopRight,
      hMBottomLeft, hMBottomRight]
    ring
  have hCompleteSquare : 4 * (a ^ 2 + a * b * t + b ^ 2 * l) =
      (2 * a + b * t) ^ 2 + b ^ 2 * (4 * l - t ^ 2) := by
    ring
  have hDetMPos : 0 < M.det := by
    rw [hDetMFormula]
    by_cases hbZero14 : b = 0
    · have ha0 : a ≠ 0 := hANeOrBNe.resolve_right (not_not.mpr hbZero14)
      rw [hbZero14]
      have : 0 < a ^ 2 := by positivity
      linarith
    · have h1 : 0 < b ^ 2 * (4 * l - t ^ 2) := mul_pos (by positivity) (sub_pos.mpr hdisc)
      have h2 : 0 ≤ (2 * a + b * t) ^ 2 := sq_nonneg _
      linarith
  have hDetMLe : M.det ≤ 4 * l * p := by
    rw [hDetMFormula]
    have h0 : 4 * (a * b * t) ≤ 4 * a ^ 2 + b ^ 2 * t ^ 2 := by
      have e : (2 * a - b * t) ^ 2 = 4 * a ^ 2 - 4 * (a * b * t) + b ^ 2 * t ^ 2 := by ring
      linarith [sq_nonneg (2 * a - b * t)]
    have h1 : b ^ 2 * t ^ 2 ≤ b ^ 2 * (4 * l) := mul_le_mul_of_nonneg_left hdisc.le (sq_nonneg b)
    have h2 : b ^ 2 * (l : ℤ) ≤ p * l := mul_le_mul_of_nonneg_right hb2 (by positivity)
    have h3 : (p : ℤ) ≤ p * l := le_mul_of_one_le_right (by positivity) hl
    linarith
  refine ⟨Y * M, ⟨?_, ?_⟩, ⟨(k : ZMod p), hKCastNe, ?_⟩, ?_⟩
  · rw [Matrix.det_mul]
    exact mul_pos hDetYPos hDetMPos
  · obtain ⟨-, hYBound⟩ := hY
    obtain ⟨-, hτ2⟩ := hτ
    have hX : ∀ i j, (Y * M) i j = Y i 0 * M 0 j + Y i 1 * M 1 j := fun i j => by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hX, hX, hX, hX, hMTopLeft, hMTopRight, hMBottomLeft, hMBottomRight]
    push_cast
    linear_combination ((b : ℂ) * A₁ 1 0 * τ₁ + (a + b * A₁ 1 1)) * hYBound +
      (b : ℂ) * (Y 0 0 - Y 1 0 * τ₂) * hτ2
  · have hMb : M.map ((↑) : ℤ → ZMod p) = (k : ZMod p) • N := by
      rw [hab]
      ext i j
      rw [Matrix.map_apply, hMEntry, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.one_apply, hAOneModDef, Matrix.map_apply]
      push_cast
      rw [hXZeroCast, hXOneCast]
      split_ifs <;> simp only [smul_eq_mul] <;> ring
    rw [hmul, hMb, Matrix.mul_smul, hYModMulN]
  · rw [Matrix.det_mul]
    calc 3 * (Y.det * M.det) = 3 * Y.det * M.det := by ring
      _ ≤ 4 * l * M.det := mul_le_mul_of_nonneg_right hDetLe6 hDetMPos.le
      _ ≤ 4 * l * (4 * l * p) := mul_le_mul_of_nonneg_left hDetMLe (by positivity)
      _ = 16 * l ^ 2 * p := by ring

end ModularAction
