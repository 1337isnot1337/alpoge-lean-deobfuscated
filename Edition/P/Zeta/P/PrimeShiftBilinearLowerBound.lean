/- Reading edition
Proves measurability for step constant functions, interval integrability bounds, and
finite sum reordering identities. From an assumed prime power sum approximation, it
establishes a lower bound for the prime shift bilinear correlation. The names
hShiftLift2, hDataZ, hRegular8, hIndexJ and hPairingEq state a shift lift, data,
regularity, an index, and a pairing equality. They hold nonnegativity of the shift
weights, an exponential bound, step constancy of F, a jump count bound, and step
constancy of P. The name measurable_of_is_lift_step2 states a lift step. Its hypothesis
is step constancy. The name hENonneg holds the definition of errorBound, not its
nonnegativity.
-/

module

public import P.Zeta.C.ComplementProfileBlocks
public import P.Zeta.G.GridStepJumpIntegrals
public import P.Zeta.P.PrimePowerThresholdRegrouping
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ZetaTheory.PrimeShiftBilinear

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

namespace LowerBoundHelpers

theorem measurable_of_is_lift_step2 {η' : ℝ} {f : ℝ → ℝ} (hst : IsStepConstant η' f) : Measurable f := by
  have h : f = fun u => (fun k : ℤ => f (η' * k)) ⌊u / η'⌋ := funext hst
  have hm : Measurable fun u : ℝ => ⌊u / η'⌋ := Int.measurable_floor.comp (measurable_id.div_const η')
  have h2 := (measurable_of_countable (fun k : ℤ => f (η' * k))).comp hm
  rw [h]
  exact h2

theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) MeasureTheory.volume a b := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  funext u
  simp [Finset.sum_apply]

theorem intervalIntegrable_of_le_continuous {g h : ℝ → ℝ} (hg : Measurable g) (hh : Continuous h) (hb : ∀ u, |g u| ≤ h u) (a b : ℝ) :
    IntervalIntegrable g MeasureTheory.volume a b :=
  IntervalIntegrable.mono_fun' (hh.intervalIntegrable a b) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hb u)

theorem sum_comm_sigma {α δ ε : Type*} (X : Finset α) (T : Finset δ) (K : δ → Finset ε) (f : α → δ → ε → ℝ) :
    ∑ x ∈ X, ∑ τ ∈ T, ∑ t ∈ K τ, f x τ t = ∑ τ ∈ T, ∑ t ∈ K τ, ∑ x ∈ X, f x τ t := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm

theorem sum_triple_comm_sigma {α β γ δ ε : Type*} (A : Finset α) (B : α → Finset β) (C : Finset γ) (T : Finset δ)
    (K : δ → Finset ε) (f : α → β → γ → δ → ε → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C, ∑ τ ∈ T, ∑ t ∈ K τ, f a b c τ t =
      ∑ τ ∈ T, ∑ t ∈ K τ, ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C, f a b c τ t := by
  calc _ = ∑ a ∈ A, ∑ b ∈ B a, ∑ τ ∈ T, ∑ t ∈ K τ, ∑ c ∈ C, f a b c τ t :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => sum_comm_sigma C T K _
    _ = ∑ a ∈ A, ∑ τ ∈ T, ∑ t ∈ K τ, ∑ b ∈ B a, ∑ c ∈ C, f a b c τ t :=
        Finset.sum_congr rfl fun a _ => sum_comm_sigma (B a) T K _
    _ = _ := sum_comm_sigma A T K _

end LowerBoundHelpers

theorem primeShiftBilinear_lower_bound (sh : G → ℕ → ℝ) (hShiftLift2 : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (C : ℝ)
    (hC : ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ → |primePowerSum sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ))
    {η' l L Z : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) (hLLe : l < L) (hDataZ : Real.exp (2 * L) ≤ Z)
    (F P : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (hRegular8 : ∀ τ, IsStepConstant η' (F τ))
    (hIndexJ : ∀ τ, jumpCount η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J)
    (hP0 : ∀ τ u, 0 ≤ P τ u) (hPLeN : ∀ τ u, P τ u ≤ n) (hPs : ∀ τ u, u < L ∨ 2 * L ≤ u → P τ u = 0)
    (hPairingEq : ∀ τ, IsStepConstant η' (P τ)) :
    dampedMass l F * (∑ τ : G, ∫ u in L..2 * L, P τ u) / Fintype.card G -
        2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L * Real.exp (-(L - l) / 10) ≤
      primeCorrelation sh K₀ Z (2 * L) F P := by
  classical
  choose K Δ hKc hK hDecomposition using fun τ =>
    StepJumps.exists_jump_sum_of_grid_step hη hl (hF0 τ) (hFn τ) (hFs τ) (hRegular8 τ) (hIndexJ τ)
  have hCardGPos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hLPos : 0 < L := by linarith
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hAbsCNonneg : 0 ≤ |C| := abs_nonneg C
  have hSumDeltaZero : ∀ τ, ∑ t ∈ K τ, Δ τ t = 0 := by
    intro τ
    have h := (hDecomposition τ l).symm
    rw [hFs τ l (Or.inr le_rfl)] at h
    rw [← h]
    exact Finset.sum_congr rfl fun t ht => (if_pos (hK τ t ht).2.1).symm
  have hWeightedDeltaSumEq : dampedMass l F = ∑ τ, ∑ t ∈ K τ, Δ τ t * Real.exp (-t) := by
    unfold dampedMass
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← StepJumps.integral_jump_sum_mul_exp_neg hl (fun t ht => ⟨(hK τ t ht).1, (hK τ t ht).2.1⟩) (hSumDeltaZero τ)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hDecomposition τ x]
  have hValueNonneg : 0 ≤ dampedMass l F := by
    unfold dampedMass
    exact Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg hl fun u _ => mul_nonneg (hF0 τ u) (Real.exp_pos _).le
  have hFMeasurable : ∀ τ, Measurable (F τ) := fun τ => LowerBoundHelpers.measurable_of_is_lift_step2 (hRegular8 τ)
  have hPMeasurable : ∀ τ, Measurable (P τ) := fun τ => LowerBoundHelpers.measurable_of_is_lift_step2 (hPairingEq τ)
  have hAbsFLeN : ∀ τ u, |F τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hF0 τ u], hFn τ u⟩
  have hAbsPLe : ∀ τ u, |P τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hP0 τ u], hPLeN τ u⟩
  have hg : ∀ (s : ℝ) (τ σ : G),
      IntervalIntegrable (fun u => F τ (u - s) * P σ u * Real.exp (-u)) MeasureTheory.volume 0 (2 * L) := by
    intro s τ σ
    have h1 := hFMeasurable τ
    have h2 := hPMeasurable σ
    refine LowerBoundHelpers.intervalIntegrable_of_le_continuous (h := fun u => (n : ℝ) * n * Real.exp (-u)) (by fun_prop) (by fun_prop) ?_ _ _
    intro u
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hAbsFLeN τ _) (hAbsPLe σ u) (abs_nonneg _) hnNonneg) (Real.exp_pos _).le
  have hPi : ∀ τ, IntervalIntegrable (P τ) MeasureTheory.volume 0 (2 * L) := fun τ =>
    LowerBoundHelpers.intervalIntegrable_of_le_continuous (h := fun _ => (n : ℝ)) (hPMeasurable τ) continuous_const (hAbsPLe τ) _ _
  have hPIntervalIntegrable : ∀ τ (a b : ℝ), IntervalIntegrable (P τ) MeasureTheory.volume a b := fun τ a b =>
    LowerBoundHelpers.intervalIntegrable_of_le_continuous (h := fun _ => (n : ℝ)) (hPMeasurable τ) continuous_const (hAbsPLe τ) _ _
  have hA : primeCorrelation sh K₀ Z (2 * L) F P = ∫ u in (0 : ℝ)..2 * L,
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u) := by
    unfold primeCorrelation
    rw [intervalIntegral.integral_finsetSum fun p _ => LowerBoundHelpers.intervalIntegrable_finset_sum _ fun j _ =>
      (LowerBoundHelpers.intervalIntegrable_finset_sum _ fun c _ => (LowerBoundHelpers.intervalIntegrable_finset_sum _ fun τ _ => hg _ τ _).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (LowerBoundHelpers.intervalIntegrable_finset_sum _ fun c _ => (LowerBoundHelpers.intervalIntegrable_finset_sum _ fun τ _ => hg _ τ _).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun c _ =>
      (LowerBoundHelpers.intervalIntegrable_finset_sum _ fun τ _ => hg _ τ _).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun τ _ => hg _ τ _]
  have hB : ∀ u ∈ Set.Icc (0 : ℝ) (2 * L),
      (∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u)) =
        ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * primePowerSum sh K₀ σ (Real.exp (u - t)) := by
    intro u hu
    have key : ∀ (x : ℝ) (σ : G), ∑ τ, F τ x * P (σ * τ) u * Real.exp (-u) =
        ∑ τ, ∑ t ∈ K τ, if t ≤ x then Δ τ t * (P (σ * τ) u * Real.exp (-u)) else 0 := by
      intro x σ
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hDecomposition τ x, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    have hPrimePowerSum : ∀ τ, ∀ t ∈ K τ,
        (∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
          Real.log p * ∑ c : G, sh c p *
            (if t ≤ u - j * Real.log p then Δ τ t * (P (c ^ j * τ) u * Real.exp (-u)) else 0)) =
          ∑ σ : G, Δ τ t * (P (σ * τ) u * Real.exp (-u)) * primePowerSum sh K₀ σ (Real.exp (u - t)) := by
      intro τ t ht
      have hExpSubLeZ : Real.exp (u - t) ≤ Z :=
        (Real.exp_le_exp.2 (by linarith [hu.2, (hK τ t ht).1])).trans hDataZ
      exact PrimePowerRegrouping.prime_power_step_sum_eq_group_sum sh K₀ hExpSubLeZ fun σ => Δ τ t * (P (σ * τ) u * Real.exp (-u))
    simp_rw [key]
    rw [← Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl (hPrimePowerSum τ)]
    simp only [Finset.mul_sum]
    exact LowerBoundHelpers.sum_triple_comm_sigma _ _ _ _ _ _
  set errorBound : ℝ := |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * J * Real.exp (-(L - l) / 10) with hENonneg
  have hErrorBoundNonneg : 0 ≤ errorBound := by positivity
  have hCB : ∀ u ∈ Set.Icc (0 : ℝ) (2 * L),
      dampedMass l F * (∑ τ, P τ u) / Fintype.card G - errorBound ≤
        ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * primePowerSum sh K₀ σ (Real.exp (u - t)) := by
    intro u hu
    have hProductSumExpansion : dampedMass l F * (∑ τ, P τ u) / Fintype.card G = ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
        Δ τ t * (P (σ * τ) u * Real.exp (-u)) * (Real.exp (u - t) / Fintype.card G) := by
      have hP : ∀ τ, ∑ σ : G, P (σ * τ) u = ∑ σ, P σ u := fun τ =>
        Equiv.sum_comp (Equiv.mulRight τ) (fun σ => P σ u)
      rw [hWeightedDeltaSumEq, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      have he : Real.exp (-u) * Real.exp (u - t) = Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hP τ, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← he]
      ring
    have hAbsSummandLe : ∀ τ, ∀ t ∈ K τ, ∀ σ : G,
        |Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (primePowerSum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| ≤
          n * (n * (|C| * Real.exp (-(L - l) / 10))) := by
      intro τ t ht σ
      obtain ⟨htLower, htUpper, hΔ⟩ := hK τ t ht
      have hR : 0 ≤ (n : ℝ) * (n * (|C| * Real.exp (-(L - l) / 10))) := by positivity
      rcases lt_or_ge u L with hul | hul
      · rw [hPs (σ * τ) u (Or.inl hul)]
        simpa using hR
      have hξ : 1 ≤ Real.exp (u - t) := Real.one_le_exp (by linarith)
      have hch := hC σ _ hξ
      have hExpRpowEq : Real.exp (u - t) ^ (9 / 10 : ℝ) = Real.exp ((u - t) * (9 / 10)) := by
        rw [← Real.exp_mul]
      rw [hExpRpowEq] at hch
      have hExpProductLe : Real.exp (-u) * Real.exp ((u - t) * (9 / 10)) ≤ Real.exp (-(L - l) / 10) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have hX : Real.exp (-u) * |primePowerSum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G| ≤
          |C| * Real.exp (-(L - l) / 10) := by
        calc _ ≤ Real.exp (-u) * (C * Real.exp ((u - t) * (9 / 10))) :=
              mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le
          _ ≤ Real.exp (-u) * (|C| * Real.exp ((u - t) * (9 / 10))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = |C| * (Real.exp (-u) * Real.exp ((u - t) * (9 / 10))) := by ring
          _ ≤ |C| * Real.exp (-(L - l) / 10) := mul_le_mul_of_nonneg_left hExpProductLe hAbsCNonneg
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-u)), abs_of_nonneg (hP0 _ _)]
      have hPBoundAtMul := hPLeN (σ * τ) u
      have hPNonnegAtMul := hP0 (σ * τ) u
      calc |Δ τ t| * (P (σ * τ) u * Real.exp (-u)) *
            |primePowerSum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G|
          = |Δ τ t| * (P (σ * τ) u * (Real.exp (-u) *
            |primePowerSum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G|)) := by ring
        _ ≤ n * (n * (|C| * Real.exp (-(L - l) / 10))) := by
          gcongr
    have hdiff : (∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * primePowerSum sh K₀ σ (Real.exp (u - t))) -
        dampedMass l F * (∑ τ, P τ u) / Fintype.card G = ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (primePowerSum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G) := by
      rw [hProductSumExpansion]
      simp only [mul_sub, Finset.sum_sub_distrib]
    have habs : |∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (primePowerSum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| ≤ errorBound := by
      calc _ ≤ ∑ τ, ∑ t ∈ K τ, ∑ σ : G, |Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (primePowerSum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ =>
                Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ τ : G, ∑ t ∈ K τ, ∑ _σ : G, (n : ℝ) * (n * (|C| * Real.exp (-(L - l) / 10))) :=
            Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun t ht =>
              Finset.sum_le_sum fun σ _ => hAbsSummandLe τ t ht σ
        _ ≤ ∑ groupIndex : G, (J : ℝ) * ((Fintype.card G : ℝ) * (n * (n * (|C| * Real.exp (-(L - l) / 10))))) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : ((K τ).card : ℝ) ≤ J := by exact_mod_cast hKc τ
            gcongr
        _ = errorBound := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hENonneg]
            ring
    have := neg_abs_le (∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (primePowerSum sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G))
    linarith
  have hPrimeSumIntegrable : IntervalIntegrable (fun u =>
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u)) MeasureTheory.volume 0 (2 * L) :=
    LowerBoundHelpers.intervalIntegrable_finset_sum _ fun p _ => LowerBoundHelpers.intervalIntegrable_finset_sum _ fun j _ =>
      (LowerBoundHelpers.intervalIntegrable_finset_sum _ fun c _ => (LowerBoundHelpers.intervalIntegrable_finset_sum _ fun τ _ => hg _ τ _).const_mul _).const_mul _
  have hDifferenceIntegrable : IntervalIntegrable (fun u => dampedMass l F * (∑ τ, P τ u) / Fintype.card G - errorBound)
      MeasureTheory.volume 0 (2 * L) :=
    ((((LowerBoundHelpers.intervalIntegrable_finset_sum _ fun τ _ => hPi τ).const_mul (dampedMass l F)).div_const _).sub
      intervalIntegrable_const)
  have hIntegralDifferenceLe : ∫ u in (0 : ℝ)..2 * L, (dampedMass l F * (∑ τ, P τ u) / Fintype.card G - errorBound) ≤
      primeCorrelation sh K₀ Z (2 * L) F P := by
    rw [hA]
    refine intervalIntegral.integral_mono_on (by linarith) hDifferenceIntegrable hPrimeSumIntegrable fun u hu => ?_
    rw [hB u hu]
    exact hCB u hu
  have hIntegralDifferenceEq : ∫ u in (0 : ℝ)..2 * L, (dampedMass l F * (∑ τ, P τ u) / Fintype.card G - errorBound) =
      dampedMass l F * (∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u) / Fintype.card G - 2 * L * errorBound := by
    rw [intervalIntegral.integral_sub (((LowerBoundHelpers.intervalIntegrable_finset_sum _ fun τ _ => hPi τ).const_mul _).div_const _)
      intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun τ _ => hPi τ, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hsplit : ∑ τ, ∫ u in L..2 * L, P τ u ≤ ∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u := by
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (hPIntervalIntegrable τ 0 L) (hPIntervalIntegrable τ L (2 * L))]
    have : 0 ≤ ∫ u in (0 : ℝ)..L, P τ u := intervalIntegral.integral_nonneg hLPos.le fun u _ => hP0 τ u
    linarith
  have hJ1 : (J : ℝ) ≤ J + 1 := by linarith
  have hTwoLMulErrorLe : 2 * L * errorBound ≤ 2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L *
      Real.exp (-(L - l) / 10) := by
    rw [hENonneg]
    have h0 : 0 ≤ 2 * L * (|C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.exp (-(L - l) / 10)) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ1 h0]
  have hmono : dampedMass l F * (∑ τ, ∫ u in L..2 * L, P τ u) / Fintype.card G ≤
      dampedMass l F * (∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u) / Fintype.card G := by
    gcongr
  linarith

end ZetaTheory.PrimeShiftBilinear
