/- Reading edition
Computes the ℓ-adic relative index of polynomial multiplication matrices on X-stable
lattices, showing additivity under products and equality with valuation of the constant
coefficient times dimension.
-/

module

public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.Zeta.M.MultiplicationMatrixAlgebra
public import P.Zeta.T.TruncatedPolynomialFactorLemmas
public import P.Auxiliary.D.DeterminantPadicValuationOfMatrixMaps
public import P.Auxiliary.S.SaturatedSubmoduleGrowthRates

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.Loc.LocalIndex2

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial
open scoped ENNReal

variable {A : ArithmeticModel}

theorem padic_val_int_pow2 (ℓ : Nat.Primes) (c : ℤ) (n : ℕ) :
    padicValInt ℓ (c ^ n) = n * padicValInt ℓ c := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  simp only [padicValInt, Int.natAbs_pow]
  exact padicValNat.pow _ n

open SubmoduleModel SubmoduleModel.Sub MatrixFamily Poly in
theorem map_mult_matrix_le (ℓ : Nat.Primes) {b : ℕ} {L : (A.pl ℓ).T.Sub (Fin b)}
    (hX : L.map (multMatrix (Polynomial.X : ℤ[X]) b b) ≤ L) (p : ℤ[X]) : L.map (multMatrix p b b) ≤ L := by
  letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
  have hX' := Sub.map_le_iff_le_comap2.1 hX
  rw [Sub.map_le_iff_le_comap2]
  have hC : ∀ c : ℤ, L ≤ L.comap2 (multMatrix (C c) b b) := fun c => Sub.map_le_iff_le_comap2.1 (by
    rw [mult_matrix_C]
    exact (Sub.map_smul_matrix_le c 1 L).trans (Sub.map_one2 L).le)
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq =>
    have e : multMatrix (p + q) b b = multMatrix p b b + multMatrix q b b := by
      ext r i
      simp [multMatrix, add_mul]
    rw [e, Sub.le_iff_pointwise]
    intro x hx
    rw [Sub.mem_comap2, arithmeticAction_add_apply]
    exact add_mem (Sub.mem_comap2.1 (Sub.le_iff_pointwise.1 hp hx)) (Sub.mem_comap2.1 (Sub.le_iff_pointwise.1 hq hx))
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, mult_matrix_mul, Sub.le_iff_pointwise]
    intro x hx
    rw [Sub.mem_comap2, arithmeticAction_mul_apply]
    exact Sub.mem_comap2.1 (Sub.le_iff_pointwise.1 h (Sub.mem_comap2.1 (Sub.le_iff_pointwise.1 hX' hx)))

open SubmoduleModel SubmoduleModel.Sub MatrixFamily in
theorem rel_map_mul_poly (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (hIndexJ : (J.map (intMatrixCast ℚ (multMatrix (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {p : ℤ[X]}
    (hp : p.coeff 0 ≠ 0) (q : ℤ[X]) :
    (A.pl ℓ).T.rel (A.placeImage ℓ J) ((A.placeImage ℓ J).map (multMatrix (p * q) b b)) =
      (A.pl ℓ).T.rel (A.placeImage ℓ J) ((A.placeImage ℓ J).map (multMatrix p b b)) +
        (A.pl ℓ).T.rel (A.placeImage ℓ J) ((A.placeImage ℓ J).map (multMatrix q b b)) := by
  have hX : (A.placeImage ℓ J).map (multMatrix (Polynomial.X : ℤ[X]) b b) ≤ A.placeImage ℓ J :=
    (A.map_frobenius_lift2 ℓ _ J).trans ((A.placeImage ℓ).mono hIndexJ)
  have hMemC : A.placeImage ℓ J ∈ (A.pl ℓ).T.C (Fin b) := (A.pure2 ℓ J).1.1
  have hinj : Function.Injective (multMatrix p b b).mulVec :=
    AuxiliaryTheory.SubmoduleGrowthTheory.mulVec_injective_of_det_ne_zero2 (by rw [mult_matrix_det]; exact pow_ne_zero _ hp)
  rw [mult_matrix_mul, ← Sub.map_map2,
    (A.pl ℓ).T.rel_add (Sub.map_mono2 _ (map_mult_matrix_le ℓ hX q)) (map_mult_matrix_le ℓ hX p),
    AuxiliaryTheory.SubmoduleGrowthTheory.rel_map_of_mulVec_injective A ℓ hinj hMemC ((A.pl ℓ).T.mapMem _ _ hMemC)]

open MatrixFamily in
theorem rel_map_const_poly (ℓ : Nat.Primes) {b : ℕ} (J : A.M.Sub (Fin b)) {c : ℤ} (hc : c ≠ 0) :
    (A.pl ℓ).T.rel (A.placeImage ℓ J) ((A.placeImage ℓ J).map (multMatrix (C c) b b)) =
      ENNReal.ofReal (padicValInt ℓ c * FiniteRankModel.size2 J) := by
  obtain ⟨hpure, hrk⟩ := A.pure2 ℓ J
  rw [mult_matrix_C, A.shiftOverlap ℓ _ hpure.1 c hc, hpure.rel_tensor_self (Nat.cast_nonneg _), hrk]

theorem rel_map_poly_eq_const_coeff (ℓ : Nat.Primes) {b : ℕ} {J : A.M.Sub (Fin b)}
    (hIndexJ : (J.map (intMatrixCast ℚ (multMatrix (Polynomial.X : ℤ[X]) b b)) : A.M.Sub (Fin b)) ≤ J) {f : ℤ[X]}
    (hf : f.coeff 0 ≠ 0) :
    (A.pl ℓ).T.rel (A.placeImage ℓ J) ((A.placeImage ℓ J).map (multMatrix f b b)) =
      ENNReal.ofReal (padicValInt ℓ (f.coeff 0) * FiniteRankModel.size2 J) := by
  set τ : ℤ[X] → ℝ≥0∞ := fun p => (A.pl ℓ).T.rel (A.placeImage ℓ J) ((A.placeImage ℓ J).map (multMatrix p b b))
    with hTau4
  set v : ℕ := padicValInt ℓ (f.coeff 0) with hvDef2
  set a : ℝ≥0∞ := ENNReal.ofReal (v * FiniteRankModel.size2 J) with haDef
  have ha : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hTauConst : ∀ (c : ℤ) (n : ℕ), c ≠ 0 → padicValInt ℓ c = n * v → τ (C c) = n * a := by
    intro c n hc hValC
    simp only [hTau4]
    rw [rel_map_const_poly ℓ J hc, hValC, haDef, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have hTauEqOfCoeffEq : ∀ p q : ℤ[X], (∀ i < b, p.coeff i = q.coeff i) → τ p = τ q := by
    intro p q h
    simp only [hTau4, MatrixFamily.mult_matrix_congr_trunc h]
  have hmul : ∀ p q : ℤ[X], p.coeff 0 ≠ 0 → τ (p * q) = τ p + τ q := fun p q hp =>
    rel_map_mul_poly ℓ hIndexJ hp q
  have hTauOfConstVal : ∀ (p : ℤ[X]) (n : ℕ), p.coeff 0 ≠ 0 → padicValInt ℓ (p.coeff 0) = n * v →
      τ p ≤ (b * n : ℕ) * a := by
    intro p n hp hConstVal
    obtain ⟨r, hr⟩ := Poly.exists_mul_truncated_monomial p b
    have h1 : τ (p * r) = τ (C (p.coeff 0 ^ b)) := hTauEqOfCoeffEq _ _ fun i hi => by
      rw [hr i hi, coeff_C]
    rw [hmul p r hp, hTauConst _ (b * n) (pow_ne_zero _ hp) (by rw [padic_val_int_pow2 ℓ _, hConstVal]; push_cast; ring)]
      at h1
    rw [← h1]
    exact le_self_add
  have hPowConstNeZero : ∀ k : ℕ, (f ^ k).coeff 0 ≠ 0 := fun k => by
    rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
    exact pow_ne_zero _ hf
  have hTauPow : ∀ k : ℕ, τ (f ^ k) = k * τ f := by
    intro k
    induction k with
    | zero =>
      have h0 : τ (f ^ 0) = τ (C 1) := hTauEqOfCoeffEq _ _ fun i _ => by simp
      rw [h0, hTauConst 1 0 one_ne_zero (by simp)]
      simp
    | succ k ih =>
      rw [pow_succ, hmul _ _ (hPowConstNeZero k), ih]
      push_cast
      ring
  have hbounds : ∀ k : ℕ, b ≤ k → 1 ≤ k →
      ((k + 1 - b : ℕ) : ℝ≥0∞) * a ≤ k * τ f ∧ (k : ℝ≥0∞) * τ f ≤ ((k + 1 - b + b * (b - 1) : ℕ) : ℝ≥0∞) * a := by
    intro k hKBound _
    obtain ⟨q, hQConstEq, hq⟩ := Poly.exists_pow_trunc_factor f hKBound
    have hc : f.coeff 0 ^ (k + 1 - b) ≠ 0 := pow_ne_zero _ hf
    have hQConstNeZero : q.coeff 0 ≠ 0 := by rw [hQConstEq]; exact pow_ne_zero _ hf
    have h1 : τ (f ^ k) = τ (C (f.coeff 0 ^ (k + 1 - b)) * q) := hTauEqOfCoeffEq _ _ hq
    rw [hTauPow, hmul _ _ (by rw [coeff_C_zero]; exact hc),
      hTauConst _ (k + 1 - b) hc (by rw [padic_val_int_pow2 ℓ _])] at h1
    have h2 := hTauOfConstVal q (b - 1) hQConstNeZero (by rw [hQConstEq, padic_val_int_pow2 ℓ _])
    rw [h1]
    refine ⟨le_self_add, ?_⟩
    rw [Nat.cast_add, add_mul]
    exact add_le_add le_rfl h2
  set K : ℕ := b + 1
  have hfin : τ f ≠ ⊤ := by
    obtain ⟨-, h⟩ := hbounds K (by omega) (by omega)
    intro htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast (show K ≠ 0 by omega))] at h
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha) (top_le_iff.1 h)
  change τ f = a
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal ha]
  congr 1
  set t := (τ f).toReal
  set α := a.toReal
  have hKTimesTBounds : ∀ k : ℕ, K ≤ k → ((k : ℝ) + 1 - b) * α ≤ k * t ∧ k * t ≤ ((k : ℝ) + 1 - b + b * (b - 1)) * α := by
    intro k hk
    obtain ⟨h1, h2⟩ := hbounds k (by omega) (by omega)
    have e1 : (((k + 1 - b : ℕ) : ℝ≥0∞) * a).toReal = ((k : ℝ) + 1 - b) * α := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_sub (by omega)]
      push_cast
      ring
    have e2 : (((k + 1 - b + b * (b - 1) : ℕ) : ℝ≥0∞) * a).toReal = ((k : ℝ) + 1 - b + b * (b - 1)) * α := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        rw [Nat.mul_zero, Nat.add_zero, Nat.cast_sub (by omega)]
        push_cast
        ring
      · rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hb]
        push_cast
        ring
    have hMulTauToReal : ((k : ℝ≥0∞) * τ f).toReal = k * t := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    constructor
    · rw [← e1, ← hMulTauToReal]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin) h1
    · rw [← e2, ← hMulTauToReal]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ha) h2
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  set errorBound : ℝ := (b : ℝ) * (b - 1) * α + (b + 1) * α + 1
  have hErrorBoundPos : 0 < errorBound := by
    have : 0 ≤ (b : ℝ) * (b - 1) * α + (b + 1) * α := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb
        norm_num [hα0]
      · have : (1 : ℝ) ≤ b := by exact_mod_cast hb
        positivity
    linarith
  have hScaledErrorLe : ∀ k : ℕ, K ≤ k → k * |t - α| ≤ errorBound := by
    intro k hk
    obtain ⟨h1, h2⟩ := hKTimesTBounds k hk
    rcases le_total α t with h | h
    · rw [abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_nonpos (by linarith)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
  by_contra hNonzero
  have hpos : 0 < |t - α| := abs_pos.2 (sub_ne_zero.2 hNonzero)
  obtain ⟨k, hk⟩ := exists_nat_gt (errorBound / |t - α| + K)
  have hThresholdLeK : K ≤ k := by
    have : (K : ℝ) < k := by
      have : 0 ≤ errorBound / |t - α| := div_nonneg hErrorBoundPos.le hpos.le
      linarith
    exact_mod_cast this.le
  have h := hScaledErrorLe k hThresholdLeK
  have : errorBound < k * |t - α| := by
    have h3 : errorBound / |t - α| < k := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    rw [div_lt_iff₀ hpos] at h3
    linarith
  linarith

end ZetaTheory.Probabilistic.Loc.LocalIndex2
