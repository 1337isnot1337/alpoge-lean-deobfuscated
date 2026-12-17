/- Reading edition
Proves `card_d_le_z`: `(Fintype.card E.w.D : ℝ) ≤ E.Z`. Proves `card_specTuple_le_exp_T`: if `k <
F.r` and `E.Z ^ 10 ≤ E.sc.T`, then `Fintype.card (SpecTuple F k) ≤ Real.exp E.sc.T`.
-/

module

public import P.Zeta.A.AdjacentStepIndexDecomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_d_le_z (E : ZeroDensityData2 L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have h1 : (1 : ℝ) + Fintype.card E.w.D * 1 ≤ (1 + 1) ^ Fintype.card E.w.D :=
    one_add_mul_le_pow (by norm_num) _
  have hP : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast le_trans (by norm_num) E.primeBound
  have h2 : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) hP _
  have h3 := E.pow_le
  norm_num at h1
  linarith

theorem card_specTuple_le_exp_T {E : ZeroDensityData2 L} (F : E.DescentStepData) {k : ℕ} (hk : k < F.r) (hZTenthBound : E.Z ^ 10 ≤ E.sc.T) :
    (Fintype.card (SpecTuple F k) : ℝ) ≤ Real.exp E.sc.T := by
  have hr := F.r_eq
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hd := card_d_le_z E
  have hRLeZ : (F.S.r : ℝ) ≤ E.Z := by rw [hr]; exact (Nat.cast_le.2 F.r_le).trans F.hMPrimeLeZ
  have hFiveLeP : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.primeBound
  have hCardExp : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (ResidueVector E.w.D q) : ℝ) = Real.exp ((Fintype.card E.w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [ResidueVector, Fintype.card_pi, ZMod.card]
  have hCardPow : ∀ (q : ℕ) [NeZero q], (Fintype.card (ResidueVector E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [hCardExp, ← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have hNLeTop : ∀ j, j ≤ F.r → (F.S.N j : ℝ) ≤ E.top := by
    intro j hj
    rcases (F.side j hj).2.2 with h | h
    · have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      exact_mod_cast (Nat.le_mul_of_pos_right _ hOneLeUpsilon).trans h
    · exact_mod_cast h.le
  set t : ℝ := (E.top : ℝ) ^ Fintype.card E.w.D with ht
  have hOneLeTop : (1 : ℝ) ≤ E.top := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.top)
  have hOneLeT : 1 ≤ t := one_le_pow₀ hOneLeTop
  have hCardLeTPow : (Fintype.card ((i : Fin k) → ResidueVector E.w.D (F.S.N i)) : ℝ) ≤ t ^ k := by
    rw [Fintype.card_pi]; push_cast
    calc (∏ i : Fin k, (Fintype.card (ResidueVector E.w.D (F.S.N i)) : ℝ)) ≤ ∏ _i : Fin k, t :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by
            rw [hCardPow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hNLeTop i (by have := i.isLt; omega)) _)
      _ = t ^ k := by simp
  have hBc : (Fintype.card ((i : Fin (F.S.r - k - 1)) → ResidueVector E.w.D (F.S.N (k + (i + 2)))) : ℝ) ≤
      t ^ (F.S.r - k - 1) := by
    rw [Fintype.card_pi]; push_cast
    calc (∏ i : Fin (F.S.r - k - 1), (Fintype.card (ResidueVector E.w.D (F.S.N (k + (i + 2)))) : ℝ)) ≤
          ∏ _i : Fin (F.S.r - k - 1), t :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => by
            rw [hCardPow]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hNLeTop _ (by have := i.isLt; omega)) _)
      _ = t ^ (F.S.r - k - 1) := by simp
  have hsum : t ^ k * t ^ (F.S.r - k - 1) ≤ t ^ F.S.r := by
    rw [← pow_add]; exact pow_le_pow_right₀ hOneLeT (by omega)
  have hCardLeTPowR : (Fintype.card (SpecTuple F k) : ℝ) ≤ t ^ F.S.r := by
    simp only [SpecTuple, Fintype.card_prod, Nat.cast_mul]
    exact (mul_le_mul hCardLeTPow hBc (Nat.cast_nonneg _) (by positivity)).trans hsum
  have hLogPNonneg : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hCardLogLe : (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) E.pow_le
  have hLogZLe : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 5)
    have h1 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ hOneLeZ
    linarith
  have hTopEq : ((E.top : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    simp [ZeroDensityData2.top]
  have hRLogTLe : (F.S.r : ℝ) * Real.log t ≤ E.sc.T := by
    rw [ht, Real.log_pow, hTopEq, Real.log_pow]
    have h0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) hLogPNonneg
    have e1 : (F.S.r : ℝ) * ((Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ))) =
        (F.S.r : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ))) := by ring
    rw [e1]
    have hZPowLe : 2 * E.Z ^ 7 ≤ E.Z ^ 10 := by
      have h7 : 0 < E.Z ^ 7 := pow_pos (by linarith) 7
      have h23 : (2 : ℝ) ≤ E.Z ^ 3 := by linarith [le_self_pow₀ hOneLeZ (by norm_num : (3 : ℕ) ≠ 0)]
      calc 2 * E.Z ^ 7 ≤ E.Z ^ 3 * E.Z ^ 7 := mul_le_mul_of_nonneg_right h23 h7.le
        _ = E.Z ^ 10 := by ring
    calc (F.S.r : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)))
        ≤ E.Z * (2 * E.Z ^ 5 * E.Z) := by
          apply mul_le_mul hRLeZ _ (by positivity) (by linarith)
          exact mul_le_mul hceil (hCardLogLe.trans hLogZLe) h0 (by positivity)
      _ = 2 * E.Z ^ 7 := by ring
      _ ≤ E.sc.T := hZPowLe.trans hZTenthBound
  calc (Fintype.card (SpecTuple F k) : ℝ) ≤ t ^ F.S.r := hCardLeTPowR
    _ = Real.exp (F.S.r * Real.log t) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    _ ≤ Real.exp E.sc.T := Real.exp_le_exp.2 hRLogTLe

end ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep

end
