/- Reading edition
Derives integral q-expansions for Δ and the Eisenstein series, then expands level-one
forms of weight 12m in Δ and E4 while preserving coefficient subrings and initial
vanishing.
-/

import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

noncomputable section

namespace ArithmeticResults

open ModularForm ModularFormClass EisensteinSeries PowerSeries UpperHalfPlane ArithmeticFunction
open scoped MatrixGroups ArithmeticFunction.sigma

private lemma twelve_dvd_weighted_sigma_sum (n : ℕ) : (12 : ℤ) ∣ 5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ) := by
  simp only [sigma_apply, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d _ => ?_
  have hres : ∀ x : ZMod 12, 5 * x ^ 3 + 7 * x ^ 5 = 0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; exact hres d)

private def sigmaSeries3 (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => (σ k n : ℤ)

private def weightedSigmaQuotient : PowerSeries ℤ :=
  PowerSeries.mk fun n => (5 * (σ 3 n : ℤ) + 7 * (σ 5 n : ℤ)) / 12

private def integralDiscriminantSeries : PowerSeries ℤ :=
  weightedSigmaQuotient + 100 * sigmaSeries3 3 ^ 2 + 8000 * sigmaSeries3 3 ^ 3 - 147 * sigmaSeries3 5 ^ 2

private lemma twelve_mul_weightedSigmaQuotient :
    12 * weightedSigmaQuotient = 5 * sigmaSeries3 3 + 7 * sigmaSeries3 5 := by
  ext n
  simp only [PowerSeries.coeff_ofNat_mul, map_add, weightedSigmaQuotient, sigmaSeries3, PowerSeries.coeff_mk]
  exact Int.mul_ediv_cancel' (twelve_dvd_weighted_sigma_sum n)

private lemma integral_eisenstein_discriminant_eq :
    (1 + 240 * sigmaSeries3 3) ^ 3 - (1 - 504 * sigmaSeries3 5) ^ 2 = 1728 * integralDiscriminantSeries := by
  unfold integralDiscriminantSeries
  linear_combination -144 * twelve_mul_weightedSigmaQuotient

private lemma qExpansion_E4_eq_map_int :
    qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) (1 + 240 * sigmaSeries3 3) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sigmaSeries3, map_ofNat, -PowerSeries.coeff_zero_eq_constantCoeff]
  · have hb : bernoulli 4 = -1 / 30 := by decide +kernel
    simp [sigmaSeries3, hn.ne', hb, map_ofNat]
    norm_num

private lemma qExpansion_E6_eq_map_int :
    qExpansion 1 E₆ = PowerSeries.map (Int.castRingHom ℂ) (1 - 504 * sigmaSeries3 5) := by
  ext n
  rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sigmaSeries3, map_ofNat, -PowerSeries.coeff_zero_eq_constantCoeff]
  · have hb : bernoulli 6 = 1 / 42 := by decide +kernel
    simp [sigmaSeries3, hn.ne', hb, map_ofNat]
    norm_num

private def unnormalizedDiscriminant : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)

private lemma qExpansion_discriminant_eq_map_int :
    qExpansion 1 ModularForm.discriminant =
      PowerSeries.map (Int.castRingHom ℂ) integralDiscriminantSeries := by
  have hDiscEq : (ModularForm.discriminant : ℍ → ℂ) = (1 / 1728 : ℂ) • ⇑unnormalizedDiscriminant := by
    ext z
    rw [Pi.smul_apply, smul_eq_mul, discriminant_eq_E₄_cube_sub_E₆_sq]
    simp only [unnormalizedDiscriminant, sub_apply, coe_mcast, ModularForm.coe_pow, Pi.pow_apply]
    ring
  have hCombQExp : qExpansion 1 unnormalizedDiscriminant = qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2 := by
    simp only [unnormalizedDiscriminant, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hint := congrArg (PowerSeries.map (Int.castRingHom ℂ)) integral_eisenstein_discriminant_eq
  simp only [map_sub, map_pow, map_mul, map_ofNat] at hint
  rw [hDiscEq, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, hCombQExp, qExpansion_E4_eq_map_int,
    qExpansion_E6_eq_map_int]
  simp only [map_sub, map_mul, map_ofNat, map_add, map_one] at hint ⊢
  rw [hint, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_ofNat (PowerSeries.C (R := ℂ)) 1728,
    ← map_mul]
  norm_num

private def seriesOverSubring (A : Subring ℂ) : Subring (PowerSeries ℂ) :=
  (PowerSeries.map A.subtype).range

private lemma mem_seriesOverSubring_iff {A : Subring ℂ} {p : PowerSeries ℂ} :
    p ∈ seriesOverSubring A ↔ ∀ i, p.coeff i ∈ A := by
  constructor
  · rintro ⟨q, rfl⟩ i
    simp
  · intro hp
    refine ⟨PowerSeries.mk fun i => ⟨p.coeff i, hp i⟩, ?_⟩
    ext i
    simp

private lemma map_int_mem_seriesOverSubring (A : Subring ℂ) (s : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom ℂ) s ∈ seriesOverSubring A :=
  mem_seriesOverSubring_iff.2 fun i => by simp [intCast_mem]

private def discriminantSeriesDivX : PowerSeries ℂ :=
  PowerSeries.mk fun n => (qExpansion 1 ModularForm.discriminant).coeff (n + 1)

private lemma X_mul_discriminantSeriesDivX :
    PowerSeries.X * discriminantSeriesDivX = qExpansion 1 ModularForm.discriminant := by
  ext n
  rcases n with _ | n
  · simpa [discriminantSeriesDivX] using (PowerSeries.coeff_of_lt_order 0
      (by rw [discriminant_qExpansion_order]; exact zero_lt_one)).symm
  · simp [discriminantSeriesDivX, PowerSeries.coeff_succ_X_mul]

private lemma exists_discriminantSeriesDivX_inv (A : Subring ℂ) :
    ∃ V ∈ seriesOverSubring A, V * discriminantSeriesDivX = 1 := by
  have hmem : discriminantSeriesDivX ∈ seriesOverSubring A := by
    refine mem_seriesOverSubring_iff.2 fun i => ?_
    rw [discriminantSeriesDivX, PowerSeries.coeff_mk]
    exact mem_seriesOverSubring_iff.1 (qExpansion_discriminant_eq_map_int ▸ map_int_mem_seriesOverSubring A _) (i + 1)
  obtain ⟨U, hU⟩ := hmem
  have hconst : PowerSeries.constantCoeff U = ((1 : Aˣ) : A) := by
    apply Subtype.ext
    have := congrArg (PowerSeries.coeff 0) hU
    simp only [PowerSeries.coeff_map, discriminantSeriesDivX, PowerSeries.coeff_mk, zero_add,
      discriminant_qExpansion_coeff_one] at this
    simpa using this
  refine ⟨PowerSeries.map A.subtype (PowerSeries.invOfUnit U 1), ⟨_, rfl⟩, ?_⟩
  rw [← hU, ← map_mul, mul_comm, PowerSeries.mul_invOfUnit U 1 hconst, map_one]

private lemma coeff_mul_of_constantCoeff_eq_one {V S : PowerSeries ℂ} {a : ℕ} (hV : PowerSeries.constantCoeff V = 1)
    (hS : ∀ j < a, S.coeff j = 0) :
    (∀ j < a, (V * S).coeff j = 0) ∧ (V * S).coeff a = S.coeff a := by
  obtain ⟨T, rfl⟩ := (PowerSeries.X_pow_dvd_iff (n := a)).2 hS
  rw [mul_left_comm]
  refine ⟨fun j hj => ?_, ?_⟩
  · simp [PowerSeries.coeff_X_pow_mul', show ¬ a ≤ j by omega]
  · simp [PowerSeries.coeff_X_pow_mul', hV]

private lemma split_constant_and_discriminant {A : Subring ℂ} {k : ℕ}
    (g : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ)) (hg : qExpansion 1 g ∈ seriesOverSubring A) :
    ∃ h : ModularForm 𝒮ℒ (((12 * k : ℕ) : ℤ) - 12), qExpansion 1 h ∈ seriesOverSubring A ∧
      qExpansion 1 g - (qExpansion 1 g).coeff 0 • qExpansion 1 E₄ ^ (3 * k) =
        PowerSeries.X * (discriminantSeriesDivX * qExpansion 1 h) ∧
      ∀ τ, g τ = (qExpansion 1 g).coeff 0 * E₄ τ ^ (3 * k) +
        ModularForm.discriminant τ * h τ := by
  set c := (qExpansion 1 g).coeff 0 with hc
  set E : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ) := ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * k))
  set f : ModularForm 𝒮ℒ ((12 * k : ℕ) : ℤ) := g - c • E with hf
  have hfq : qExpansion 1 f = qExpansion 1 g - c • qExpansion 1 E₄ ^ (3 * k) := by
    rw [hf, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL]
    simp only [E, coe_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hE4Coeff0 : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have hfCoeff0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [hfq, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hE4Coeff0, one_pow, smul_eq_mul, mul_one, hc, sub_self]
  set h := CuspForm.discriminantEquiv (toCuspForm f hfCoeff0)
  have hfFactor : qExpansion 1 f = PowerSeries.X * (discriminantSeriesDivX * qExpansion 1 h) := by
    rw [qExpansion_eq_qExpansion_discriminant_mul f hfCoeff0, ← mul_assoc, X_mul_discriminantSeriesDivX]
  have hfA : qExpansion 1 f ∈ seriesOverSubring A := by
    refine mem_seriesOverSubring_iff.2 fun i => ?_
    rw [hfq, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
    refine sub_mem (mem_seriesOverSubring_iff.1 hg i) (mul_mem (mem_seriesOverSubring_iff.1 hg 0) ?_)
    exact mem_seriesOverSubring_iff.1 (pow_mem (qExpansion_E4_eq_map_int ▸ map_int_mem_seriesOverSubring A _) _) i
  have hSA : discriminantSeriesDivX * qExpansion 1 h ∈ seriesOverSubring A := by
    refine mem_seriesOverSubring_iff.2 fun i => ?_
    have := mem_seriesOverSubring_iff.1 hfA (i + 1)
    rwa [hfFactor, PowerSeries.coeff_succ_X_mul] at this
  obtain ⟨V, hVSpec, hV⟩ := exists_discriminantSeriesDivX_inv A
  refine ⟨h, ?_, hfq ▸ hfFactor, fun τ => ?_⟩
  · have hh : qExpansion 1 h = V * (discriminantSeriesDivX * qExpansion 1 h) := by
      rw [← mul_assoc, hV, one_mul]
    rw [hh]
    exact mul_mem hVSpec hSA
  · have hτ : ModularForm.discriminant τ * h τ = f τ :=
      discriminant_mul_discriminantEquiv_apply (toCuspForm f hfCoeff0) τ
    have hfτ : f τ = g τ - c * E₄ τ ^ (3 * k) := by
      simp only [hf, E, sub_apply, _root_.smul_apply, coe_mcast, ModularForm.coe_pow,
        Pi.pow_apply, smul_eq_mul]
    linear_combination -hfτ - hτ

private lemma constantCoeff_discriminantSeriesDivX :
    PowerSeries.constantCoeff discriminantSeriesDivX = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, discriminantSeriesDivX, PowerSeries.coeff_mk,
    zero_add, discriminant_qExpansion_coeff_one]

private lemma modularForm_eq_sum_discriminant_pow (A : Subring ℂ) (m : ℕ) :
    ∀ (g : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)) (a : ℕ), qExpansion 1 g ∈ seriesOverSubring A →
      (∀ i < a, (qExpansion 1 g).coeff i = 0) → ∃ c : ℕ → ℂ, (∀ i, c i ∈ A) ∧
        (∀ i < a, c i = 0) ∧ c a = (qExpansion 1 g).coeff a ∧ (∀ i, m < i → c i = 0) ∧
        ∀ τ, g τ = ∑ i ∈ Finset.range (m + 1),
          c i * ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m - i)) := by
  induction m with
  | zero =>
    intro g a hg ha
    obtain ⟨h, -, hq, hτ⟩ := split_constant_and_discriminant g hg
    have hhZero : ⇑h = 0 := levelOne_neg_weight_eq_zero (by norm_num) h
    have hgCoeffZero : ∀ i, i ≠ 0 → (qExpansion 1 g).coeff i = 0 := by
      intro i hi
      have := congrArg (PowerSeries.coeff i) hq
      simpa [hhZero, qExpansion_zero, PowerSeries.coeff_one, hi] using this
    refine ⟨fun i => if i = 0 then (qExpansion 1 g).coeff 0 else 0, fun i => ?_, fun i hi => ?_, ?_,
      fun i hi => ?_, fun τ => ?_⟩
    · dsimp only
      split_ifs
      exacts [mem_seriesOverSubring_iff.1 hg 0, zero_mem _]
    · dsimp only
      split_ifs with h0
      · subst h0
        exact ha 0 hi
      · rfl
    · dsimp only
      split_ifs with h0
      · rw [h0]
      · exact (hgCoeffZero a h0).symm
    · simp [show i ≠ 0 by omega]
    · simp [hτ, hhZero]
  | succ m ih =>
    intro g a hg ha
    obtain ⟨h, hhSpec, hq, hτ⟩ := split_constant_and_discriminant g hg
    have hlead : (∀ i < a - 1, (qExpansion 1 h).coeff i = 0) ∧
        (0 < a → (qExpansion 1 h).coeff (a - 1) = (qExpansion 1 g).coeff a) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun h0 => absurd h0 (lt_irrefl 0)⟩
      obtain ⟨V, -, hV⟩ := exists_discriminantSeriesDivX_inv A
      have hV0 : PowerSeries.constantCoeff V = 1 := by
        have := congrArg PowerSeries.constantCoeff hV
        rwa [map_mul, constantCoeff_discriminantSeriesDivX, mul_one, map_one] at this
      have hshift : ∀ j, (discriminantSeriesDivX * qExpansion 1 h).coeff j =
          (qExpansion 1 g).coeff (j + 1) := by
        intro j
        have := congrArg (PowerSeries.coeff (j + 1)) hq
        rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_smul, ha 0 ha0, zero_smul,
          sub_zero] at this
        exact this.symm
      have hShifted := coeff_mul_of_constantCoeff_eq_one hV0 (a := a - 1) fun j hj => by
        rw [hshift]
        exact ha (j + 1) (by omega)
      rw [← mul_assoc, hV, one_mul] at hShifted
      refine ⟨hShifted.1, fun _ => ?_⟩
      rw [hShifted.2, hshift, Nat.sub_add_cancel ha0]
    obtain ⟨c', hMemA, hc0, hca, hExpFactor, hTauSpec⟩ :=
      ih (ModularForm.mcast (by push_cast; ring) h) (a - 1) hhSpec hlead.1
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun i => if i = 0 then (qExpansion 1 g).coeff 0 else c' (i - 1) :=
      ⟨_, rfl⟩
    have hcZero2 : c 0 = (qExpansion 1 g).coeff 0 := by simp [hc]
    have hcShift : ∀ i, c (i + 1) = c' i := by simp [hc]
    refine ⟨c, fun i => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun τ => ?_⟩
    · rcases i with _ | i
      · rw [hcZero2]
        exact mem_seriesOverSubring_iff.1 hg 0
      · rw [hcShift]
        exact hMemA i
    · rcases i with _ | i
      · rw [hcZero2]
        exact ha 0 hi
      · rw [hcShift]
        exact hc0 i (by omega)
    · rcases a with _ | a
      · exact hcZero2
      · have hlast := hlead.2 (Nat.succ_pos a)
        simp only [Nat.add_sub_cancel] at hca hlast
        rw [hcShift, hca]
        exact hlast
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hcShift]
      exact hExpFactor i (by omega)
    · have hh : h τ = _ := hTauSpec τ
      rw [hτ, hh, Finset.mul_sum,
        Finset.sum_range_succ' (fun i => c i * ModularForm.discriminant τ ^ i * E₄ τ ^ (3 * (m + 1 - i)))]
      simp only [hcShift, hcZero2, Nat.add_sub_add_right, Nat.sub_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

theorem level_one_discriminant_expansion : LevelOneDiscriminantExpansion := fun A m a g hA ha =>
  modularForm_eq_sum_discriminant_pow A m g a (mem_seriesOverSubring_iff.2 hA) ha

end ArithmeticResults
