/- Reading edition
Derives quantitative lower bounds for stage moduli and extends rectangle representations
to a larger grid while preserving their bounded steps and comparison relations.
-/

module
public import P.AuxiliaryBounds.P.PrimeStageContextStructure
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace StageModulusEstimates
theorem mul_pow_add_pow_le_mul_pow {B u : ℝ} (hB : 2 ≤ B) (hu : 1 ≤ u) {a b e : ℕ} (ha : a < e) (hb : b < e) :
    u * B ^ a + B ^ b ≤ u * B ^ e := by
  have hB1 : 1 ≤ B := by linarith
  have h1 : B ^ a ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : B ^ b ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have he : B ^ e = B ^ (e - 1) * B := by rw [← pow_succ]; congr 1; omega
  have h0 : 0 ≤ B ^ (e - 1) := by positivity
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ u), mul_nonneg (sub_nonneg.2 hu) h0,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ u) h0) (by linarith : (0 : ℝ) ≤ B - 2)]

theorem scaled_pow_add_pow_le {Y β T Γ q : ℝ} {n e cF k m : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T) (hGammaNonneg12 : 0 ≤ Γ)
    (hΓ : Γ ≤ (β * T) ^ 4) (hk : 4 * k + 30 * cF < e) (hm : 4 * m < e) (hq : Y ^ n * (β * T) ^ e ≤ q) :
    Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k + Γ ^ m ≤ q := by
  have hB : 2 ≤ β * T := by nlinarith
  have hB0 : 0 ≤ β * T := by linarith
  have hu : 1 ≤ Y ^ n := one_le_pow₀ hY
  have hBetaMulTPowNonneg : 0 ≤ β * T ^ 30 := mul_nonneg (by linarith) (by positivity)
  have hBetaMulTPowLe : β * T ^ 30 ≤ (β * T) ^ 30 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
  have hF : (β * T ^ 30) ^ cF ≤ (β * T) ^ (30 * cF) := by
    rw [pow_mul]; exact pow_le_pow_left₀ hBetaMulTPowNonneg hBetaMulTPowLe cF
  have hGammaPowLe : ∀ i : ℕ, Γ ^ i ≤ (β * T) ^ (4 * i) := fun i => by
    rw [pow_mul]; exact pow_le_pow_left₀ hGammaNonneg12 hΓ i
  have h1 : Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k ≤ Y ^ n * (β * T) ^ (30 * cF + 4 * k) := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hF (by linarith)) (hGammaPowLe k) (pow_nonneg hGammaNonneg12 _)
      (mul_nonneg (by linarith) (pow_nonneg hB0 _))
  have h3 := mul_pow_add_pow_le_mul_pow hB hu (a := 30 * cF + 4 * k) (b := 4 * m) (e := e) (by omega) hm
  linarith [hGammaPowLe m]
theorem prime_power_scale_bounds {w : Setup2 L} {c₂ cF : ℕ} {sc₂ : InfiniteDepthScaling} {g : ExtendedGridPoint} {T : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c₂ cF sc₂ (extendedGrid g T) T σ p κ) (hβ : 1 ≤ g.β)
    (hGammaEq2 : K.Γ = powerCeiling (underlyingPrime p) (copyScale g T)) :
    2 ≤ underlyingPrime p ∧ 1 < copyScale g T ∧ 100 ≤ T ∧ (powerCeiling (underlyingPrime p) (copyScale g T) : ℝ) ≤ (g.β * T) ^ 4 ∧
      1 ≤ powerCeiling (underlyingPrime p) (copyScale g T) := by
  have hT : 100 ≤ T := K.cardBound_ge_hundred
  have hB : 100 ≤ g.β * T := by nlinarith
  have hle : (K.Γ : ℝ) ≤ (g.β * T) ^ 4 := K.gamma_le_fourth
  have hBetaTCubeLeGamma : (g.β * T) ^ 3 ≤ (K.Γ : ℝ) := K.cube_le_gamma
  rw [hGammaEq2] at hle hBetaTCubeLeGamma
  have hBetaTLeCube : g.β * T ≤ (g.β * T) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hx : 1 < copyScale g T := by unfold copyScale; linarith
  have hTwoLeGReal : (2 : ℝ) ≤ (powerCeiling (underlyingPrime p) (copyScale g T) : ℝ) := by linarith
  have hTwoLeG : 2 ≤ powerCeiling (underlyingPrime p) (copyScale g T) := by exact_mod_cast hTwoLeGReal
  obtain ⟨k, hk⟩ := K.gamma_is_prime_power
  rw [hGammaEq2] at hk
  have hP2 : 2 ≤ underlyingPrime p := by
    by_contra h
    have h1 := Nat.pow_le_pow_left (show underlyingPrime p ≤ 1 by omega) k
    rw [one_pow, ← hk] at h1
    omega
  exact ⟨hP2, hx, hT, hle, by omega⟩
theorem stage_modulus_of_pos {κ : Type} {Ps : Finset (Place2 L)} (g : ExtendedGridPoint) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * n + 1) :
    copyModulus (Ps := Ps) g T n q (copyIndex3 p j α) = stageModulus (underlyingPrime p.1) (copyScale g T) n (q α) j := by
  have h0 : j ≠ 0 := by omega
  simp only [copyIndex3, if_neg h0, copyModulus, Sum.elim_inr]
  rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

theorem stage_modulus_zero {κ : Type} {Ps : Finset (Place2 L)} (g : ExtendedGridPoint) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) : copyModulus (Ps := Ps) g T n q (copyIndex3 p 0 α) = q α := by
  simp only [copyIndex3, ↓reduceIte, copyModulus, Sum.elim_inl]

theorem stage_profile_eq_translatedCopies {κ : Type} {Ps : Finset (Place2 L)} (g : ExtendedGridPoint) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n : ℕ)
    (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (p : Ps) (α : κ) {j : ℕ} (h2 : j ≤ 2 * n + 1) (τ' : L ≃ₐ[ℚ] L) :
    copyProfile (Ps := Ps) g σ n iA tA S (copyIndex3 p j α, τ') =
      (rectangleFamily g σ n (iA α) (tA α) (lowerGridIndex g (iA α) (underlyingPrime p.1)) (S α) j τ').toBoundedStep := by
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · simp only [copyIndex3, ↓reduceIte, copyProfile]
    rw [translated_copies_initial]
  · simp only [copyIndex3, if_neg (show j ≠ 0 by omega), copyProfile, if_neg hσ]
    rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

def extendRectangle (g : ExtendedGridPoint) (T : ℝ) (A : RectangleRepresentation g) : RectangleRepresentation (extendedGrid g T) where
  φ := A.φ
  f := fun i => if i < g.K then A.f i else 0
  mono_le := A.mono_le
  φ_one := fun i h => A.φ_one i (by split_ifs at h <;> omega)

theorem extendRectangle_toBoundedStep (g : ExtendedGridPoint) (T : ℝ) (A : RectangleRepresentation g) : (extendRectangle g T A).toBoundedStep = A.toBoundedStep := by
  funext m μ
  have hK : (extendedGrid g T).K = g.K + ⌈Real.log T / g.η⌉₊ := rfl
  show ∑ i ∈ Finset.range (extendedGrid g T).K,
      (if m < (if i < g.K then A.f i else 0) then A.φ i * (g.windowBand i).indicator 1 μ else 0) =
    ∑ i ∈ Finset.range g.K, (if m < A.f i then A.φ i * (g.windowBand i).indicator 1 μ else 0)
  rw [hK, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range ⌈Real.log T / g.η⌉₊,
      (if m < (if g.K + x < g.K then A.f (g.K + x) else 0) then A.φ (g.K + x) * (g.windowBand (g.K + x)).indicator 1 μ
        else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]

theorem extendRectangle_preserves_relation (g : ExtendedGridPoint) (T : ℝ) {A B : RectangleRepresentation g} {lo hi : ℝ} (h : IsUnitDecrementOnBand A B lo hi) :
    IsUnitDecrementOnBand (extendRectangle g T A) (extendRectangle g T B) lo hi := by
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := h i
  by_cases hi : i < g.K
  · simp only [extendRectangle, if_pos hi]
    exact ⟨h1, h2, h3, h4⟩
  · simp only [extendRectangle, if_neg hi]
    exact ⟨h1, le_rfl, by omega, fun h => absurd rfl h⟩

theorem stage_relation_of_single_change {κ : Type} {Ps : Finset (Place2 L)} (g : ExtendedGridPoint) (T : ℝ) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1)
    (n : ℕ) (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (p : Ps) (α : κ) {j₁ j₂ : ℕ} (h₁ : j₁ ≤ 2 * n + 1)
    (h₂ : j₂ ≤ 2 * n + 1) (τ : L ≃ₐ[ℚ] L) (lo hi : ℝ)
    (hoff : ∀ τ', τ' ≠ τ → rectangleFamily g σ n (iA α) (tA α) (lowerGridIndex g (iA α) (underlyingPrime p.1)) (S α) j₂ τ' =
      rectangleFamily g σ n (iA α) (tA α) (lowerGridIndex g (iA α) (underlyingPrime p.1)) (S α) j₁ τ')
    (hTerm8 : IsUnitDecrementOnBand (rectangleFamily g σ n (iA α) (tA α) (lowerGridIndex g (iA α) (underlyingPrime p.1)) (S α) j₁ τ)
      (rectangleFamily g σ n (iA α) (tA α) (lowerGridIndex g (iA α) (underlyingPrime p.1)) (S α) j₂ τ) lo hi) :
    singleRectangleChange (g := extendedGrid g T) (copyProfile (Ps := Ps) g σ n iA tA S) (copyIndex3 p j₁ α) (copyIndex3 p j₂ α) τ
      lo hi := by
  refine ⟨fun τ' => extendRectangle g T (rectangleFamily g σ n (iA α) (tA α) (lowerGridIndex g (iA α) (underlyingPrime p.1)) (S α) j₁ τ'),
    fun τ' => extendRectangle g T (rectangleFamily g σ n (iA α) (tA α) (lowerGridIndex g (iA α) (underlyingPrime p.1)) (S α) j₂ τ'),
    fun τ' => ?_, fun τ' => ?_, fun τ' h => ?_, fun i => rfl, extendRectangle_preserves_relation g T hTerm8⟩
  · rw [stage_profile_eq_translatedCopies g hσ n iA tA S p α h₁, extendRectangle_toBoundedStep]
  · rw [stage_profile_eq_translatedCopies g hσ n iA tA S p α h₂, extendRectangle_toBoundedStep]
  · simp only [hoff τ' h]

theorem stage_modulus_lower {P : ℕ} {x Y β T : ℝ} {n c cF qα j : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (powerCeiling P x : ℝ) ≤ (β * T) ^ 4) (hOneLeG14 : 1 ≤ powerCeiling P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hj : j ≤ 2 * n + 1) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF * (powerCeiling P x : ℝ) ^ 4 ≤ (stageModulus P x n qα j : ℝ) := by
  have hGNonneg : (0 : ℝ) ≤ powerCeiling P x := Nat.cast_nonneg _
  have hPos34 : (0 : ℝ) < powerCeiling P x := by exact_mod_cast hOneLeG14
  have hComparison5 : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hnum := scaled_pow_add_pow_le (cF := cF) (e := c * (n + 1)) (k := 4 + j) (m := n + 3 + j) hY hβ hT hGNonneg hG (by omega) (by omega) hq
  have hb := (scaled_stage_modulus_bounds P x n qα j).2
  have hs : (stageDivisor P x n : ℝ) = (powerCeiling P x : ℝ) ^ (n + 3) := by rw [stageDivisor, Nat.cast_pow]
  rw [hs] at hb
  have e1 : Y ^ n * (β * T ^ 30) ^ cF * (powerCeiling P x : ℝ) ^ 4 * (powerCeiling P x : ℝ) ^ j =
      Y ^ n * (β * T ^ 30) ^ cF * (powerCeiling P x : ℝ) ^ (4 + j) := by ring
  have e2 : (powerCeiling P x : ℝ) ^ (n + 3) * (powerCeiling P x : ℝ) ^ j = (powerCeiling P x : ℝ) ^ (n + 3 + j) := by ring
  rw [e2] at hb
  refine le_of_mul_le_mul_right ?_ (pow_pos hPos34 j)
  rw [e1]
  linarith

theorem quotient_lower_and_power_le_modulus {P : ℕ} {x Y β T : ℝ} {n c cF qα : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (powerCeiling P x : ℝ) ≤ (β * T) ^ 4) (hOneLeG14 : 1 ≤ powerCeiling P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF < ((qα / (stageDivisor P x n * powerCeiling P x ^ n) : ℕ) : ℝ) ∧
      stageDivisor P x n * powerCeiling P x ^ (2 * n + 1) ≤ qα := by
  have hGNonneg : (0 : ℝ) ≤ powerCeiling P x := Nat.cast_nonneg _
  have hPos34 : (0 : ℝ) < powerCeiling P x := by exact_mod_cast hOneLeG14
  have hComparison5 : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hD : ((stageDivisor P x n * powerCeiling P x ^ n : ℕ) : ℝ) = (powerCeiling P x : ℝ) ^ (2 * n + 3) := by
    rw [stageDivisor]; push_cast; ring
  have hScaleMulGPowPos : 0 < stageDivisor P x n * powerCeiling P x ^ n := by
    unfold stageDivisor; positivity
  have hlt := Nat.lt_mul_div_succ qα hScaleMulGPowPos
  have hlt' : (qα : ℝ) < ((stageDivisor P x n * powerCeiling P x ^ n : ℕ) : ℝ) *
      (((qα / (stageDivisor P x n * powerCeiling P x ^ n) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  rw [hD] at hlt'
  have hnum := scaled_pow_add_pow_le (cF := cF) (e := c * (n + 1)) (k := 2 * n + 3) (m := 2 * n + 3) hY hβ hT hGNonneg hG (by omega) (by omega) hq
  have hProdNonneg21 : 0 ≤ Y ^ n * (β * T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  have hGPowPos : 0 < (powerCeiling P x : ℝ) ^ (2 * n + 3) := pow_pos hPos34 _
  refine ⟨lt_of_mul_lt_mul_right (a := (powerCeiling P x : ℝ) ^ (2 * n + 3)) ?_ hGPowPos.le, ?_⟩
  · nlinarith
  · have hEstimateAtZero := scaled_pow_add_pow_le (cF := cF) (e := c * (n + 1)) (k := 0) (m := 3 * n + 4) hY hβ hT hGNonneg hG (by omega) (by omega) hq
    have hr : ((stageDivisor P x n * powerCeiling P x ^ (2 * n + 1) : ℕ) : ℝ) ≤ (qα : ℝ) := by
      rw [stageDivisor]; push_cast
      have hGPowMulEq : (powerCeiling P x : ℝ) ^ (n + 3) * (powerCeiling P x : ℝ) ^ (2 * n + 1) =
          (powerCeiling P x : ℝ) ^ (3 * n + 4) := by ring
      rw [hGPowMulEq]; simp only [pow_zero, mul_one] at hEstimateAtZero; linarith
    exact_mod_cast hr

end StageModulusEstimates

theorem eventually_stage_context_condition : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : Fin (2 * sc.n + 1)), (U.ctx p hp).IsAdmissibleModulus4 (copyModulus (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j))) := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hC U p hp α j
  have hj := j.isLt
  have hOneLeBeta9 : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.hundred_le_T] : (1 : ℝ) ≤ sc.T)).trans hC.hGood14.1.2.2.2.1
  obtain ⟨hP2, hx, hT, hTPos12, hOneLeG14⟩ := StageModulusEstimates.prime_power_scale_bounds (U.ctx p hp) hOneLeBeta9 (U.hGammaEq9 p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.seven_le_Y]
  have hN : copyModulus (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j)) =
      stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) (j.1 + 1) := rfl
  obtain ⟨hInrCompatLeft, -, hInrCompatRight⟩ := (U.contextCondition p hp).2 (Sum.inr (⟨p, hp⟩, α, j))
  obtain ⟨-, hnNonneg, hQEq7, hTPos4, -⟩ := (U.ctx p hp).scaleAgreement
  obtain ⟨⟨-, hn2, -, hNEq6, hTSqLe6⟩, -⟩ := U.inner
  refine ⟨hInrCompatLeft, ?_, ?_, hInrCompatRight⟩
  · rw [U.hGammaEq9 p hp, hN]
    unfold stageModulus stageDivisor
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  · rw [hnNonneg, hQEq7, hTPos4, hn2, hNEq6, hTSqLe6, U.hGammaEq9 p hp, hN, Real.rpow_natCast]
    exact StageModulusEstimates.stage_modulus_lower hY hOneLeBeta9 hT hTPos12 hOneLeG14 sc.one_le_n hc (by omega) (hC.side α)

theorem eventually_stage_modulus_bound : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : ℕ), j ≤ 2 * sc.n →
        copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ (j + 1) α) * (U.ctx p hp).Γ ≤ copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ j α) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hC U p hp α j hj
  have hA : copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ (j + 1) α) =
      stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) (j + 1) :=
    StageModulusEstimates.stage_modulus_of_pos g sc.T sc.n q ⟨p, hp⟩ α (by omega) (by omega)
  rw [U.hGammaEq9 p hp, hA]
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · rw [StageModulusEstimates.stage_modulus_zero]
    have h := (scaled_stage_modulus_bounds (underlyingPrime p) (copyScale g sc.T) sc.n (q α) (0 + 1)).1
    simpa using h
  · have hB : copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ j α) =
        stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) j :=
      StageModulusEstimates.stage_modulus_of_pos g sc.T sc.n q ⟨p, hp⟩ α h1 (by omega)
    rw [hB]
    exact stage_modulus_succ_mul_le _ _ _ _ _

theorem eventually_initial_stage_condition : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ α : κ,
        let s₀ := stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n
        let ω := stageDivisorTimesBase (underlyingPrime p) (copyScale g sc.T) sc.n
        let coordValue := copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ sc.n α)
        let Nf := copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ (2 * sc.n + 1) α)
        underlyingPrime p ∣ s₀ ∧ s₀ ∣ ω ∧ s₀ ∣ coordValue ∧ s₀ ∣ Nf ∧ (U.ctx p hp).IsAdmissibleModulus2 coordValue ∧ (U.ctx p hp).IsAdmissibleModulus2 Nf ∧
          (U.ctx p hp).IsAdmissibleModulus2 (coordValue / s₀) ∧ coordValue / s₀ * (U.ctx p hp).Γ ≤ 2 * Nf ∧ Nf * (U.ctx p hp).Γ ≤ coordValue := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hC U p hp α
  dsimp only
  have hn1 := sc.one_le_n
  have hOneLeBeta9 : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.hundred_le_T] : (1 : ℝ) ≤ sc.T)).trans hC.hGood14.1.2.2.2.1
  obtain ⟨hP2, hx, hT, hTPos12, hOneLeG14⟩ := StageModulusEstimates.prime_power_scale_bounds (U.ctx p hp) hOneLeBeta9 (U.hGammaEq9 p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.seven_le_Y]
  have hCoordAtN : copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ sc.n α) =
      stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) sc.n :=
    StageModulusEstimates.stage_modulus_of_pos g sc.T sc.n q ⟨p, hp⟩ α hn1 (by omega)
  have hCoordAtTwoNAddOne : copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ (2 * sc.n + 1) α) =
      stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) (2 * sc.n + 1) :=
    StageModulusEstimates.stage_modulus_of_pos g sc.T sc.n q ⟨p, hp⟩ α (by omega) le_rfl
  have hSp := (U.contextCondition p hp).2 (copyIndex3 ⟨p, hp⟩ sc.n α)
  have hCompatAtTwoNAddOne := (U.contextCondition p hp).2 (copyIndex3 ⟨p, hp⟩ (2 * sc.n + 1) α)
  rw [hCoordAtN] at hSp
  rw [hCoordAtTwoNAddOne] at hCompatAtTwoNAddOne
  rw [hCoordAtN, hCoordAtTwoNAddOne, U.hGammaEq9 p hp]
  obtain ⟨hBoundAtN, -, hSpecAtN⟩ := stage_modulus_divisibility (underlyingPrime p) (copyScale g sc.T) sc.n (q α) sc.n
  have hBoundAtTwoNAddOne := (stage_modulus_divisibility (underlyingPrime p) (copyScale g sc.T) sc.n (q α) (2 * sc.n + 1)).1
  have hPos34 : 0 < powerCeiling (underlyingPrime p) (copyScale g sc.T) := by omega
  have hScalePos : 0 < stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n := by unfold stageDivisor; exact pow_pos hPos34 _
  have hDivScaleEq : stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) sc.n / stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n =
      q α / (stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ sc.n) := by
    unfold stageModulus; exact Nat.mul_div_cancel_left _ hScalePos
  obtain ⟨hSideLeft, hSideRight⟩ := StageModulusEstimates.quotient_lower_and_power_le_modulus hY hOneLeBeta9 hT hTPos12 hOneLeG14 hn1 hc (hC.side α)
  have hProdNonneg21 : 0 ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  obtain ⟨-, hnNonneg, hQEq7, hTPos4, -⟩ := (U.ctx p hp).scaleAgreement
  obtain ⟨⟨-, hn2, -, hNEq6, hTSqLe6⟩, -⟩ := U.inner
  refine ⟨(power_ceiling_bounds_and_dvd hP2 hx).2.2.trans hSpecAtN, (stage_modulus_divisibility (underlyingPrime p) (copyScale g sc.T) sc.n 0 0).2.1, hBoundAtN, hBoundAtTwoNAddOne,
    hSp, hCompatAtTwoNAddOne, ?_, ?_, ?_⟩
  · rw [hDivScaleEq]
    have ha0 := lt_of_le_of_lt hProdNonneg21 hSideLeft
    refine ⟨Nat.cast_ne_zero.mp ha0.ne', ?_, ?_⟩
    · rw [hnNonneg, hQEq7, hTPos4, hn2, hNEq6, hTSqLe6, Real.rpow_natCast]
      exact hSideLeft.le
    · have hle : ((q α / (stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ sc.n) : ℕ) : ℝ) ≤
          (stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) sc.n : ℝ) := by
        exact_mod_cast (by unfold stageModulus; exact Nat.le_mul_of_pos_left _ hScalePos)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log ha0 hle) (Nat.cast_nonneg _)) hSp.2.2
  · rw [hDivScaleEq]
    have hb1 : 0 < q α / (stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ (2 * sc.n + 1)) :=
      Nat.div_pos hSideRight (Nat.mul_pos hScalePos (pow_pos hPos34 _))
    have hab : q α / (stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ sc.n) /
        powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ (sc.n + 1) =
        q α / (stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ (2 * sc.n + 1)) := by
      rw [Nat.div_div_eq_div_mul]; congr 1; ring
    have hlt := Nat.lt_mul_div_succ
      (q α / (stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ sc.n))
      (pow_pos hPos34 (sc.n + 1))
    rw [hab] at hlt
    calc q α / (stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ sc.n) *
          powerCeiling (underlyingPrime p) (copyScale g sc.T)
        ≤ powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ (sc.n + 1) *
          (q α / (stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ (2 * sc.n + 1)) + 1) *
          powerCeiling (underlyingPrime p) (copyScale g sc.T) := Nat.mul_le_mul_right _ hlt.le
      _ = powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ (sc.n + 2) *
          (q α / (stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ (2 * sc.n + 1)) + 1) := by
        ring
      _ ≤ powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ (sc.n + 3) *
          (2 * (q α / (stageDivisor (underlyingPrime p) (copyScale g sc.T) sc.n * powerCeiling (underlyingPrime p) (copyScale g sc.T) ^ (2 * sc.n + 1)))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hPos34 (by omega)) (by omega)
      _ = 2 * stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) (2 * sc.n + 1) := by
        simp only [stageModulus, stageDivisor]; ring
  · calc stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) (2 * sc.n + 1) * powerCeiling (underlyingPrime p) (copyScale g sc.T)
        ≤ stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) (2 * sc.n) := stage_modulus_succ_mul_le _ _ _ _ _
      _ ≤ stageModulus (underlyingPrime p) (copyScale g sc.T) sc.n (q α) sc.n := by
        unfold stageModulus
        exact Nat.mul_le_mul_left _ (Nat.div_le_div_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hPos34 (by omega)))
          (Nat.mul_pos hScalePos (pow_pos hPos34 _)))

theorem eventually_stage_relations : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, ∀ p (hp : p ∈ Ps),
      σ ≠ 1 → ∀ α : κ,
        (∀ j < sc.n, singleRectangleChange (g := extendedGrid g sc.T) (copyProfile g σ sc.n iA tA S)
          (copyIndex3 ⟨p, hp⟩ j α) (copyIndex3 ⟨p, hp⟩ (j + 1) α) σ g.β (gridValue g (lowerGridIndex g (iA α) (underlyingPrime p)))) ∧
        singleRectangleChange (g := extendedGrid g sc.T) (copyProfile g σ sc.n iA tA S)
          (copyIndex3 ⟨p, hp⟩ sc.n α) (copyIndex3 ⟨p, hp⟩ (sc.n + 1) α) 1 (gridValue g (iA α)) (gridValue g (tA α)) ∧
        ∀ r < sc.n, singleRectangleChange (g := extendedGrid g sc.T) (copyProfile g σ sc.n iA tA S)
          (copyIndex3 ⟨p, hp⟩ (sc.n + 1 + r) α) (copyIndex3 ⟨p, hp⟩ (sc.n + 2 + r) α) σ
          (gridValue g (lowerGridIndex g (iA α) (underlyingPrime p))) (gridValue g (iA α)) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hC U p hp hσ α
  have hS := hC.depth α
  have hS0 := hC.below α
  refine ⟨fun j hj => ?_, ?_, fun r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := translated_copies_lower_band_step g hσ sc.n (iA α) (tA α) (lowerGridIndex g (iA α) (underlyingPrime p)) (S α) hj
    exact StageModulusEstimates.stage_relation_of_single_change g sc.T hσ sc.n iA tA S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2
  · obtain ⟨h1, h2⟩ := translated_copies_identity_step g hσ sc.n (iA α) (tA α) (lowerGridIndex g (iA α) (underlyingPrime p)) (S α) hS
    exact StageModulusEstimates.stage_relation_of_single_change g sc.T hσ sc.n iA tA S ⟨p, hp⟩ α (by omega) (by omega) 1 _ _ h1 h2
  · obtain ⟨h1, h2⟩ := translated_copies_upper_band_step g hσ sc.n (iA α) (tA α) (lowerGridIndex g (iA α) (underlyingPrime p)) (S α) hS0 hr
    exact StageModulusEstimates.stage_relation_of_single_change g sc.T hσ sc.n iA tA S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2

end ZeroEstimates.Field.Quantitative2.LowerBound
