/- Reading edition
Shows theta constants and their first derivatives transform under the partial inversion of
the first coordinate by a root-of-unity factor and a square-root factor, with
characteristics permuted compatibly with parity and half-level residues.
-/

module
public import P.AbelianHeights.T.ThetaPartialInversionFormulaPart2
public import P.AbelianHeights.W.WeightedThetaSeriesDerivatives
public import P.AbelianHeights.D.DerivedThetaCharacteristicShifts
public import P.AbelianHeights.W.WeightedThetaSumsAndSiegelReduction
public import P.AbelianHeights.T.ThetaChartAlgebraAndReductionActions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def partialInversionCharPerm (M : ℕ) [NeZero M] : Equiv.Perm (ThetaCharacteristic (g + 1) M) where
  toFun c := (Function.update c.1 0 (-c.2 0), Function.update c.2 0 (c.1 0))
  invFun c := (Function.update c.1 0 (c.2 0), Function.update c.2 0 (-c.1 0))
  left_inv c := by simp
  right_inv c := by simp

private lemma neg_fin_cast_modEq {M : ℕ} [NeZero M] (x : Fin M) :
    (((-x : Fin M) : ℕ) : ℤ) ≡ -((x : ℕ) : ℤ) [ZMOD M] := by
  rw [Fin.val_neg', Int.natCast_mod]
  have hx : (x : ℕ) ≤ M := x.isLt.le
  refine (Int.mod_modEq _ _).trans ((Int.modEq_iff_dvd).2 ⟨-1, ?_⟩)
  push_cast [hx]
  ring

private lemma fin_eq_of_modEq {M : ℕ} {x y : Fin M} (h : ((x : ℕ) : ℤ) ≡ ((y : ℕ) : ℤ) [ZMOD M]) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Int.ModEq at h
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact Fin.ext (by exact_mod_cast h)

private lemma neg_fin_two (x : Fin 2) : -x = x := by
  fin_cases x <;> rfl

private lemma halfResidue_of_neg_modEq {M x y s : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) (hs : s < 2)
    (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) (hy : y % (M / 2) = s * (M / 4)) : x % (M / 2) = s * (M / 4) := by
  obtain ⟨m, rfl⟩ := h4
  have h2 : 4 * m / 2 = 2 * m := by omega
  have hDivFour : 4 * m / 4 = m := by omega
  rw [h2, hDivFour] at hy ⊢
  have hm : 0 < m := by omega
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD (2 * m : ℕ)] :=
    Int.ModEq.of_dvd ⟨2, by push_cast; ring⟩ hxy
  have hy2 : (y : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := by
    rw [← hy]
    exact (Int.mod_modEq _ _).symm.trans (by rw [Int.natCast_mod])
  have hneg : -((s * m : ℕ) : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] :=
    (Int.modEq_iff_dvd).2 ⟨s, by push_cast; ring⟩
  have hx : (x : ℤ) ≡ ((s * m : ℕ) : ℤ) [ZMOD (2 * m : ℕ)] := hx2.trans (hy2.neg.trans hneg)
  have hlt : s * m < 2 * m := by nlinarith
  have := hx
  unfold Int.ModEq at this
  rw [Int.emod_eq_of_lt (a := ((s * m : ℕ) : ℤ)) (by positivity) (by exact_mod_cast hlt),
    ← Int.natCast_mod] at this
  exact_mod_cast this

private lemma mod_two_eq_of_neg_modEq {M x y : ℕ} (h2 : 2 ∣ M) (hxy : (x : ℤ) ≡ -(y : ℤ) [ZMOD M]) :
    x % 2 = y % 2 := by
  have hx2 : (x : ℤ) ≡ -(y : ℤ) [ZMOD 2] := Int.ModEq.of_dvd (by exact_mod_cast h2) hxy
  have hneg : -(y : ℤ) ≡ (y : ℤ) [ZMOD 2] := (Int.modEq_iff_dvd).2 ⟨y, by ring⟩
  have := hx2.trans hneg
  unfold Int.ModEq at this
  omega

theorem matchesHalfLevel_partialInversion {M : ℕ} [NeZero M] (h4 : 4 ∣ M) {c : ThetaCharacteristic (g + 1) M}
    {s : ThetaCharacteristic (g + 1) 2} (h : MatchesHalfLevelResidue c s) : MatchesHalfLevelResidue (partialInversionCharPerm M c) (partialInversionCharPerm 2 s) := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [partialInversionCharPerm, Equiv.coe_fn_mk, Function.update_self, neg_fin_two]
      exact halfResidue_of_neg_modEq (NeZero.pos M) h4 (s.2 0).isLt (neg_fin_cast_modEq _) (h 0).2
    · simpa [partialInversionCharPerm] using (h 0).1
  · simpa [partialInversionCharPerm, Function.update_of_ne hj] using h j

theorem sameParity_partialInversion {M : ℕ} [NeZero M] (h2 : 2 ∣ M) {c c' : ThetaCharacteristic (g + 1) M}
    (h : sameCharacteristicParity c c') : sameCharacteristicParity (partialInversionCharPerm M c) (partialInversionCharPerm M c') := by
  intro j
  by_cases hj : j = 0
  · subst hj
    refine ⟨?_, ?_⟩
    · simp only [partialInversionCharPerm, Equiv.coe_fn_mk, Function.update_self]
      rw [mod_two_eq_of_neg_modEq h2 (neg_fin_cast_modEq _), mod_two_eq_of_neg_modEq h2 (neg_fin_cast_modEq _)]
      exact (h 0).2
    · simpa [partialInversionCharPerm] using (h 0).1
  · simpa [partialInversionCharPerm, Function.update_of_ne hj] using h j

private lemma twistRoot_pow_eq (M a b k : ℕ) [NeZero M] :
    thetaRootOfUnity M ^ (8 * a * b + 8 * M * k) =
      cexp (2 * Real.pi * I * (((a : ℝ) / M : ℝ) : ℂ) * (((b : ℝ) / M : ℝ) : ℂ)) * cexp (2 * Real.pi * I / M) ^ k := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [thetaRootOfUnity, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private lemma partialInversionVector_smul (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (t : ℂ) (v : Fin (g + 1) → ℂ) :
    partialInversionVector τ (t • v) = t • partialInversionVector τ v := by
  funext i
  simp only [partialInversionVector, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private def invertedFirstChar {M : ℕ} (c : ThetaCharacteristic (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.1 j : ℕ) : ℤ)) 0 (-((c.2 0 : ℕ) : ℤ))

private def invertedSecondChar {M : ℕ} (c : ThetaCharacteristic (g + 1) M) : Fin (g + 1) → ℤ :=
  Function.update (fun j => ((c.2 j : ℕ) : ℤ)) 0 ((c.1 0 : ℕ) : ℤ)

private lemma shiftedTheta_partialInversion {M : ℕ} [NeZero M]
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : sourceSiegel τ) (c : ThetaCharacteristic (g + 1) M)
    (ζ : Fin (g + 1) → ℂ) :
    weightedShiftedThetaSum 0 τ (fun j => ((c.1 j : ℕ) : ℝ) / M) (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) =
      partialInversionFactor τ * cexp (-Real.pi * I * ζ 0 ^ 2 / τ 0 0) *
        cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
        weightedShiftedThetaSum 0 (partialInversionMatrix τ) (fun j => (invertedFirstChar c j : ℝ) / M)
          (fun j => partialInversionVector τ ζ j + (invertedSecondChar c j : ℂ) / M) := by
  have h := theta_partial_inversion hτ (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => ((c.2 j : ℕ) : ℝ) / M) ζ
  have e1 : (fun j => ζ j + ((c.2 j : ℕ) : ℂ) / M) = fun j => ζ j + ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    funext j
    push_cast
    ring
  have e2 : Function.update (fun j => ((c.1 j : ℕ) : ℝ) / M) 0 (-(((c.2 0 : ℕ) : ℝ) / M)) =
      fun j => (invertedFirstChar c j : ℝ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [invertedFirstChar, neg_div]
    · simp [invertedFirstChar, Function.update_of_ne hj]
  have hFunEq : (fun j => partialInversionVector τ ζ j +
      ((Function.update (fun j => ((c.2 j : ℕ) : ℝ) / M) 0 (((c.1 0 : ℕ) : ℝ) / M) j : ℝ) : ℂ)) =
      fun j => partialInversionVector τ ζ j + (invertedSecondChar c j : ℂ) / M := by
    funext j
    by_cases hj : j = 0
    · subst hj
      simp [invertedSecondChar]
    · simp [invertedSecondChar, Function.update_of_ne hj]
  rw [e1, h, e2, hFunEq]

private lemma eq_partialInversionChar_of_modEq {M : ℕ} [NeZero M] (c : ThetaCharacteristic (g + 1) M)
    (c' : ThetaCharacteristic (g + 1) M)
    (h : ∀ j, ((c'.1 j : ℕ) : ℤ) ≡ invertedFirstChar c j [ZMOD M] ∧ ((c'.2 j : ℕ) : ℤ) ≡ invertedSecondChar c j [ZMOD M]) :
    c' = partialInversionCharPerm M c := by
  refine Prod.ext (funext fun j => fin_eq_of_modEq ?_) (funext fun j => fin_eq_of_modEq ?_)
  · refine (h j).1.trans ?_
    by_cases hj : j = 0
    · subst hj
      simpa [invertedFirstChar, partialInversionCharPerm] using (neg_fin_cast_modEq (c.2 0)).symm
    · simp [invertedFirstChar, partialInversionCharPerm, Function.update_of_ne hj]
  · refine (h j).2.trans ?_
    by_cases hj : j = 0
    · subst hj
      simp [invertedSecondChar, partialInversionCharPerm]
    · simp [invertedSecondChar, partialInversionCharPerm, Function.update_of_ne hj]

private lemma partialInversion_mem {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : sourceSiegel τ) :
    sourceSiegel (partialInversionMatrix τ) := by
  have hTauNe : τ 0 0 ≠ 0 := by
    intro h0
    have := hτ.2.diag_pos (i := 0)
    simp [h0] at this
  rw [← mobius_partialInversion hTauNe]
  exact symplecticMobius_mem_siegel partialInversionSymplectic_mem hτ

private lemma hasDerivAt_gaussian_factor_zero (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (v : Fin (g + 1) → ℂ) :
    HasDerivAt (fun t : ℂ => cexp (-Real.pi * I * (t • v) 0 ^ 2 / τ 0 0)) 0 0 := by
  have h := ((((hasDerivAt_id (0 : ℂ)).mul_const (v 0)).pow 2).const_mul (-Real.pi * I)).div_const (τ 0 0) |>.cexp
  convert h using 1
  · funext t
    simp [mul_assoc]
  · simp

theorem thetaConstant_partialInversion {M : ℕ} [NeZero M] :
    ∃ e : ThetaCharacteristic (g + 1) M → ℕ, ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, sourceSiegel τ → ∀ c,
      weightedThetaSeries2 0 M τ 0 c =
        thetaRootOfUnity M ^ e c * partialInversionFactor τ * weightedThetaSeries2 0 M (partialInversionMatrix τ) 0 (partialInversionCharPerm M c) ∧
      ∀ j, weightedThetaSeries2 {j} M τ 0 c = thetaRootOfUnity M ^ e c * partialInversionFactor τ *
        ∑ k, partialInversionVector τ (Pi.single j 1) k * weightedThetaSeries2 {k} M (partialInversionMatrix τ) 0 (partialInversionCharPerm M c) := by
  have hx := fun c : ThetaCharacteristic (g + 1) M =>
    exists_level_char_representative (NeZero.pos M) (invertedFirstChar c) (invertedSecondChar c)
  choose c' k hcong heq using hx
  have hc' : ∀ c, c' c = partialInversionCharPerm M c := fun c => eq_partialInversionChar_of_modEq c (c' c) (hcong c)
  refine ⟨fun c => 8 * (c.1 0 : ℕ) * (c.2 0 : ℕ) + 8 * M * k c, fun τ hτ c => ⟨?_, fun j => ?_⟩⟩
  · have h := shiftedTheta_partialInversion hτ c 0
    have hZeroVal : partialInversionVector τ 0 = 0 := by
      funext i
      simp [partialInversionVector]
    rw [hZeroVal, heq c 0 (partialInversionMatrix τ) 0, hc'] at h
    rw [weightedThetaSeries2, h, twistRoot_pow_eq, weightedThetaSeries2]
    simp
    ring
  · have hτ' := partialInversion_mem hτ
    have hf := hasDerivAt_weightedTheta_z 0 hτ (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    have hH := hasDerivAt_weightedTheta_z 0 hτ' (fun i => (invertedFirstChar c i : ℝ) / M)
      (fun i => (invertedSecondChar c i : ℂ) / M) (partialInversionVector τ (Pi.single j 1)) 0
    have hh := ((hasDerivAt_gaussian_factor_zero τ (Pi.single j 1)).mul hH).const_mul (partialInversionFactor τ *
      cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)))
    have hLineFun : (fun t : ℂ => weightedShiftedThetaSum 0 τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        ((fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1)) = fun t => partialInversionFactor τ *
          cexp (2 * Real.pi * I * ((((c.1 0 : ℕ) : ℝ) / M : ℝ) : ℂ) * ((((c.2 0 : ℕ) : ℝ) / M : ℝ) : ℂ)) *
          (cexp (-Real.pi * I * (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) 0 ^ 2 / τ 0 0) *
            weightedShiftedThetaSum 0 (partialInversionMatrix τ) (fun i => (invertedFirstChar c i : ℝ) / M)
              ((fun i => (invertedSecondChar c i : ℂ) / M) + t • partialInversionVector τ (Pi.single j 1))) := by
      funext t
      have h := shiftedTheta_partialInversion hτ c (t • Pi.single j 1)
      have e1 : (fun i => ((c.2 i : ℕ) : ℂ) / M) + t • Pi.single j 1 =
          fun i => (t • (Pi.single j 1 : Fin (g + 1) → ℂ)) i + ((c.2 i : ℕ) : ℂ) / M := by
        funext i
        simp only [Pi.add_apply]
        ring
      have e2 : (fun i => (invertedSecondChar c i : ℂ) / M) + t • partialInversionVector τ (Pi.single j 1) =
          fun i => partialInversionVector τ (t • Pi.single j 1) i + (invertedSecondChar c i : ℂ) / M := by
        funext i
        rw [partialInversionVector_smul]
        simp only [Pi.add_apply]
        ring
      rw [e1, e2, h]
      ring
    rw [hLineFun] at hf
    have hd := hf.unique hh
    simp only [smul_eq_mul, zero_mul, Pi.smul_apply, zero_smul, add_zero, Multiset.cons_zero, Pi.single_apply,
      ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, zero_pow two_ne_zero, neg_mul, zero_div,
      mul_zero, Complex.exp_zero] at hd
    have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hs : ∀ (a : ℂ) (u v : Fin (g + 1) → ℂ), ∑ x, u x * (a * v x) = a * ∑ x, u x * v x := fun a u v => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hk : ∀ x, weightedShiftedThetaSum {x} (partialInversionMatrix τ) (fun i => (invertedFirstChar c i : ℝ) / M)
        (fun i => (invertedSecondChar c i : ℂ) / M) =
          cexp (2 * Real.pi * I / M) ^ k c * weightedThetaSeries2 {x} M (partialInversionMatrix τ) 0 (partialInversionCharPerm M c) :=
      fun x => by
        rw [← hc', ← heq]
        simp
    have hl : weightedThetaSeries2 {j} M τ 0 c = weightedShiftedThetaSum {j} τ (fun i => ((c.1 i : ℕ) : ℝ) / M)
        (fun i => ((c.2 i : ℕ) : ℂ) / M) := by
      simp [weightedThetaSeries2]
    rw [zero_add, mul_left_comm] at hd
    rw [hl, mul_left_cancel₀ h2 hd]
    simp only [hk, hs]
    rw [twistRoot_pow_eq]
    push_cast
    ring

end ArithmeticCore.AbelianHeights2
