/- Reading edition
Shows that box sums of zero-first-moment elements keep first moment zero, and that box
sums of rationally approximable elements remain approximable with controlled height, size
and error bounds.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData
public import P.AuxiliaryBounds.G.GaloisTwistedApproximantCombinations
public import P.PrimeCoordinates.B.BoxSumGrowthAndDegreeBounds
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels.BoxSumApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem firstMoment_boxSum_eq_zero2 (w : Setup2 L) {ι : Type} (s : Finset ι) (x : ι → w.W.M.F)
    (hx : ∀ i ∈ s, (x i).mean2 = 0) : (coneSum s x).mean2 = 0 := by
  unfold coneSum
  have h0 : (0 : w.W.M.F).mean2 = 0 := (Ext.IsRat.topPath : w.IsRat 0 0 0).mean
  have key : ∀ l : List ι, (∀ i ∈ l, (x i).mean2 = 0) → ((l.map x).foldr (· ⊞₂ ·) 0).mean2 = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      rw [Filtration2.degree_box, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hx i (Finset.mem_toList.1 hi)

theorem zero_approximation (w : Setup2 L) {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.PathApproximation (0 : w.W.M.F) R B e :=
  ⟨0, (Ext.IsRat.topPath : w.IsRat 0 0 0).mono hR hB, by simpa using he⟩

theorem approx_rational_boxSum (w : Setup2 L) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (ω : PrimeWeights2) (hω : w.Support2 ω) {X β R₀ B₀ e₀ : ℝ} (hX : 100 ≤ X) (hβ : 1 ≤ β)
    (hR₀ : 1 ≤ R₀) (hR0LeX : R₀ ≤ X) (hNX : (N : ℝ) ≤ X) (hCardLeX : (Fintype.card w.D : ℝ) ≤ X)
    (hDLeX : w.supportedSet ≤ X) (he₀ : 0 < e₀) (hBaseErrorLeOne : e₀ ≤ 1) (hInvLeX : e₀⁻¹ ≤ X) (hB₀ : 0 ≤ B₀)
    (hB0Le : B₀ ≤ β * X ^ 8) (hΛ : β * X ^ 20 ≤ ω.Λ) (hx0 : ∀ i ∈ s, (x i).mean2 = 0)
    (hx : ∀ i ∈ s, w.PathApproximation (x i) R₀ B₀ e₀) :
    w.PathApproximation (coneSum s x) (X ^ 3) (β * X ^ 10) (20 * N * e₀) := by
  have hXNonneg : 0 ≤ X := by linarith
  have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hc1 : 1 ≤ w.supportedSet := hOneLeCardD2.trans w.card_index_le_scale
  have hc0 : 0 ≤ w.supportedSet := by linarith
  set S : ℝ := N * (R₀ + 2) with hSEq3
  have hS0 : 0 ≤ S := by positivity
  have hS : S ≤ 2 * X ^ 2 := by
    have : S ≤ X * (X + 2) := mul_le_mul hNX (by linarith) (by linarith) hXNonneg
    nlinarith [mul_nonneg hXNonneg (show 0 ≤ X - 2 by linarith)]
  have hRatioNonneg : 0 ≤ 2 * S / e₀ := by positivity
  have hq : 2 * S / e₀ ≤ X ^ 4 := by
    rw [div_eq_mul_inv]
    have : 2 * S * e₀⁻¹ ≤ (4 * X ^ 2) * X := mul_le_mul (by linarith) hInvLeX (by positivity) (by positivity)
    have h3 : 0 ≤ X ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h3]
  have hLogLeXPow : Real.log (2 * S / e₀) ≤ X ^ 4 := (Real.log_le_self hRatioNonneg).trans hq
  have hProdLe : w.supportedSet * N * S ≤ X * X * (2 * X ^ 2) :=
    mul_le_mul (mul_le_mul hDLeX hNX hNNonneg hXNonneg) hS hS0 (by positivity)
  have hProdLogLe : w.supportedSet * N * S * Real.log (2 * S / e₀) ≤ X * X * (2 * X ^ 2) * X ^ 4 :=
    (mul_le_mul_of_nonneg_left hLogLeXPow (by positivity)).trans
      (mul_le_mul_of_nonneg_right hProdLe (by positivity))
  have hNB : (N : ℝ) * B₀ ≤ X * (β * X ^ 8) := mul_le_mul hNX hB0Le hB₀ hXNonneg
  have hPowEightLeNine : X ^ 8 ≤ X ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hPowLeBetaMul : X ^ 9 ≤ β * X ^ 9 := le_mul_of_one_le_left (by positivity) hβ
  have hSumLeBetaPow : N * B₀ + w.supportedSet * N * S * Real.log (2 * S / e₀) ≤ β * X ^ 10 := by
    have e1 : X * (β * X ^ 8) = β * X ^ 9 := by ring
    have e2 : X * X * (2 * X ^ 2) * X ^ 4 = 2 * X ^ 8 := by ring
    have hPowSplit : β * X ^ 10 = X * (β * X ^ 9) := by ring
    rw [hPowSplit]
    rw [e1] at hNB
    rw [e2] at hProdLogLe
    have hp : 0 ≤ β * X ^ 9 := by positivity
    have hNinetyNineLe := mul_le_mul_of_nonneg_right (show (99 : ℝ) ≤ X - 1 by linarith) hp
    have hEightLeBeta : 2 * X ^ 8 ≤ 99 * (β * X ^ 9) := by linarith
    nlinarith
  have hS2 : 2 * S ≤ X ^ 3 := by
    have h2 : 0 ≤ X ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h2]
  have hNCubeLe : (N : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ hNNonneg hNX 3
  have hSixteenLe : (16 : ℝ) ≤ X ^ 4 := by
    have := le_self_pow₀ (show (1 : ℝ) ≤ X by linarith) (show 4 ≠ 0 by norm_num)
    linarith
  have hMainBound : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.supportedSet * N * S * Real.log (2 * S / e₀))) /
      1 ^ 3 ≤ ω.Λ := by
    rw [one_pow, div_one]
    have a1 : 8 * S * N ^ 3 * (N * B₀ + w.supportedSet * N * S * Real.log (2 * S / e₀)) ≤
        8 * S * N ^ 3 * (β * X ^ 10) := mul_le_mul_of_nonneg_left hSumLeBetaPow (by positivity)
    have a2 : 8 * S * N ^ 3 * (β * X ^ 10) ≤ 8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10) := by
      have : 8 * S * (N : ℝ) ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
        mul_le_mul (by linarith) hNCubeLe (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have a3 : (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤
        X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) := mul_le_mul_of_nonneg_right hCardLeX (by positivity)
    have hProdLeBetaPow : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤ β * X ^ 20 := by
      have hProdEq : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) = β * (16 * X ^ 16) := by ring
      have hPowTwentySplit : β * X ^ 20 = β * (X ^ 4 * X ^ 16) := by ring
      rw [hProdEq, hPowTwentySplit]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSixteenLe (by positivity)) (by linarith)
    calc _ ≤ (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) :=
          mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity)
      _ ≤ _ := a3.trans hProdLeBetaPow
      _ ≤ _ := hΛ
  obtain ⟨h, -⟩ := w.weighted_box_sum_path_approx s hs hN x (fun _ => 1) ω hω hx0 hx (fun _ _ => le_rfl) hR₀ hB₀ he₀ hBaseErrorLeOne
    one_pos hSEq3 hMainBound
  simp only [one_smul] at h
  exact Setup2.PathApproximation.mono w h hS2 hSumLeBetaPow le_rfl

end ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels.BoxSumApproximation

namespace ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_threshold_approx_double_sum (cH c₂ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : Setup2 L) (sc sc₂ : InfiniteDepthScaling) (g : ExtendedGridPoint) (cF : ℕ)
    {ι : Type} [Fintype ι] (x : ι → (L ≃ₐ[ℚ] L) → w.W.M.F), w.HasBalancedWitness c sc g → IsCompatibleRescaling w sc sc₂ g c₂ cF →
    (Fintype.card ι : ℝ) ≤ sc.T ^ 4 →
    (∀ i τ', x i τ' = 0 ∨ (InFixedPolar (x i τ') ∧
      w.PathApproximation (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹)) →
    w.PathApproximation (coneSum Finset.univ fun i => coneSum Finset.univ fun τ' => x i τ') (sc.T ^ c) (g.β * sc.T ^ c)
      (sc.T ^ 20)⁻¹ := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 30 * cH + 30 * c₂ + 301 := ⟨_, rfl⟩
  refine ⟨60 * M, fun c hc w sc sc₂ g cF ι _ x hR hI hcard hx => ?_⟩
  set T : ℝ := sc.T with hTDef
  have hT : 100 ≤ T := sc.hundred_le_T
  have hOneLeT : 1 ≤ T := by linarith
  have hTPos : 0 < T := by linarith
  have hc1 : 1 ≤ c := by omega
  have hTTwoEq : sc₂.T = T ^ 30 := hI.1.2.2.2.2
  have hPowLeBeta : T ^ c ≤ g.β := hR.2.1.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hPowLeBeta
  have hBetaPowLeLam : (g.β * T) ^ c ≤ sc.ω.Λ := hR.2.1.2.2.2.2.1
  have hω : w.Support2 sc.ω := Setup2.HasVanishingLift.supported4 w hR.2.2.1
  have hWPowLeT : w.supportedSet ^ 10 ≤ T := hR.2.2.2
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hOneLeW : 1 ≤ w.supportedSet := hOneLeCardD2.trans w.card_index_le_scale
  have hWLeT : w.supportedSet ≤ T := (le_self_pow₀ hOneLeW (by norm_num)).trans hWPowLeT
  have hCardLeT : (Fintype.card w.D : ℝ) ≤ T := w.card_index_le_scale.trans hWLeT
  have hBetaPowLeLam2 : ∀ k ≤ c, g.β * T ^ k ≤ sc.ω.Λ := by
    intro k hk
    have p1 : T ^ k ≤ T ^ c := pow_le_pow_right₀ hOneLeT hk
    have p2 : g.β ≤ g.β ^ c := le_self_pow₀ hβ (by omega)
    calc g.β * T ^ k ≤ g.β ^ c * T ^ c := mul_le_mul p2 p1 (by positivity) (by positivity)
      _ = (g.β * T) ^ c := (mul_pow _ _ _).symm
      _ ≤ _ := hBetaPowLeLam
  obtain ⟨X₁, hXOneDef⟩ : ∃ X : ℝ, X = T ^ M := ⟨_, rfl⟩
  have hTLeXOne : T ≤ X₁ := by rw [hXOneDef]; exact le_self_pow₀ hOneLeT (by omega)
  have hX₁ : 100 ≤ X₁ := hT.trans hTLeXOne
  have hPowLeXOne : ∀ k ≤ M, T ^ k ≤ X₁ := fun k hk => hXOneDef ▸ pow_le_pow_right₀ hOneLeT hk
  have hAutCardEqCardD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [w.card_index_eq_finrank2, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  obtain ⟨N₁, hN₁⟩ : ∃ N : ℕ, N = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  have hNOneLeT : (N₁ : ℝ) ≤ T := by rw [hN₁, hAutCardEqCardD]; exact hCardLeT
  have hOneLeNOne : 1 ≤ N₁ := by rw [hN₁]; exact Fintype.card_pos
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 30 * (c₂ + 10) := ⟨_, rfl⟩
  have hInvEq : (sc₂.T ^ (c₂ + 10))⁻¹ = (T ^ K)⁻¹ := by rw [hTTwoEq, ← pow_mul, hK]
  have hTK : (1 : ℝ) ≤ T ^ K := one_le_pow₀ hOneLeT
  have he₀ : 0 < (sc₂.T ^ (c₂ + 10))⁻¹ := by rw [hInvEq]; positivity
  have hBaseErrorLeOne : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by rw [hInvEq]; exact inv_le_one_of_one_le₀ hTK
  have hInvLeX : ((sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₁ := by rw [hInvEq, inv_inv]; exact hPowLeXOne K (by omega)
  have hTTwoPowEq : sc₂.T ^ cH = T ^ (30 * cH) := by rw [hTTwoEq, ← pow_mul]
  have hR₀ : 1 ≤ sc₂.T ^ cH := by rw [hTTwoPowEq]; exact one_le_pow₀ hOneLeT
  have hR0LeX : sc₂.T ^ cH ≤ X₁ := by rw [hTTwoPowEq]; exact hPowLeXOne _ (by omega)
  have hB0Le : g.β * sc₂.T ^ cH ≤ g.β * X₁ ^ 8 :=
    mul_le_mul_of_nonneg_left (hR0LeX.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
  have hBetaXOneLe : g.β * X₁ ^ 20 ≤ sc.ω.Λ := by rw [hXOneDef, ← pow_mul]; exact hBetaPowLeLam2 _ (by omega)
  have hBetaPowNonneg : 0 ≤ g.β * sc₂.T ^ cH := mul_nonneg (by linarith) (by linarith)
  have hBoxBound : ∀ i, w.PathApproximation (coneSum Finset.univ fun τ' => x i τ') (X₁ ^ 3) (g.β * X₁ ^ 10)
      (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ∧ (coneSum Finset.univ fun τ' => x i τ').mean2 = 0 := by
    intro i
    have hm : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i τ').mean2 = 0 := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨hN, -⟩
      · rw [h0]; exact (Ext.IsRat.topPath : w.IsRat 0 0 0).mean
      · exact first_moment_eq_zero_of_fixed_polar hN
    have ha : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        w.PathApproximation (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹ := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨-, h⟩
      · rw [h0]; exact BoxSumApproximation.zero_approximation w (by linarith) hBetaPowNonneg he₀.le
      · exact h
    exact ⟨BoxSumApproximation.approx_rational_boxSum w Finset.univ (N := N₁) (Finset.card_univ.trans hN₁.symm).le hOneLeNOne (fun τ' => x i τ') sc.ω hω
      hX₁ hβ hR₀ hR0LeX (hNOneLeT.trans hTLeXOne) (hCardLeT.trans hTLeXOne) (hWLeT.trans hTLeXOne) he₀ hBaseErrorLeOne hInvLeX hBetaPowNonneg hB0Le hBetaXOneLe hm ha,
      BoxSumApproximation.firstMoment_boxSum_eq_zero2 w _ _ hm⟩
  obtain ⟨X₂, hXTwoDef⟩ : ∃ X : ℝ, X = X₁ ^ 3 := ⟨_, rfl⟩
  have hOneLeXOne : 1 ≤ X₁ := by linarith
  have hXOneLeXTwo : X₁ ≤ X₂ := by rw [hXTwoDef]; exact le_self_pow₀ hOneLeXOne (by norm_num)
  have hX₂ : 100 ≤ X₂ := hX₁.trans hXOneLeXTwo
  have hXTwoEq : X₂ = T ^ (M * 3) := by rw [hXTwoDef, hXOneDef, ← pow_mul]
  obtain ⟨N₂, hNTwoDef⟩ : ∃ N : ℕ, N = Fintype.card ι + 1 := ⟨_, rfl⟩
  have hNTwoLe : (N₂ : ℝ) ≤ 2 * T ^ 4 := by
    rw [hNTwoDef]; push_cast
    have : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ hOneLeT
    linarith
  have hNTwoLeXTwo : (N₂ : ℝ) ≤ X₂ := by
    have p1 : 2 * T ^ 4 ≤ T * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have p2 : T * T ^ 4 = T ^ 5 := by ring
    have hTPow9 : T ^ 5 ≤ T ^ (M * 3) := pow_le_pow_right₀ hOneLeT (by omega)
    rw [hXTwoEq]; linarith
  have hOneLeXOneCube : 1 ≤ X₁ ^ 3 := one_le_pow₀ hOneLeXOne
  have hOneLeTwentyN : (1 : ℝ) ≤ 20 * N₁ := by
    have : (1 : ℝ) ≤ N₁ := by exact_mod_cast hOneLeNOne
    linarith
  have hRatioPos : 0 < 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := by positivity
  have hRatioLeOne : 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by
    rw [hInvEq]
    have p1 : (20 : ℝ) * N₁ ≤ T ^ 2 := by nlinarith
    have p2 : T ^ 2 ≤ T ^ K := pow_le_pow_right₀ hOneLeT (by omega)
    have hTPow9 : (0 : ℝ) < T ^ K := by positivity
    rw [← div_eq_mul_inv, div_le_one hTPow9]
    linarith
  have hRatioInvLe : (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₂ := by
    have p1 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := le_mul_of_one_le_left he₀.le hOneLeTwentyN
    exact ((inv_anti₀ he₀ p1).trans hInvLeX).trans hXOneLeXTwo
  have hBetaXOneNonneg : 0 ≤ g.β * X₁ ^ 10 := mul_nonneg (by linarith) (by positivity)
  have hBetaXOneLeXTwo : g.β * X₁ ^ 10 ≤ g.β * X₂ ^ 8 := by
    rw [hXTwoDef, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeXOne (by norm_num)) (by linarith)
  have hBetaXTwoLe : g.β * X₂ ^ 20 ≤ sc.ω.Λ := by rw [hXTwoEq, ← pow_mul]; exact hBetaPowLeLam2 _ (by omega)
  have hout := BoxSumApproximation.approx_rational_boxSum w Finset.univ (N := N₂) (by rw [Finset.card_univ]; omega) (by omega)
    (fun i => coneSum Finset.univ fun τ' => x i τ') sc.ω hω hX₂ hβ hOneLeXOneCube hXTwoDef.ge hNTwoLeXTwo
    (hCardLeT.trans (hTLeXOne.trans hXOneLeXTwo)) (hWLeT.trans (hTLeXOne.trans hXOneLeXTwo)) hRatioPos hRatioLeOne hRatioInvLe hBetaXOneNonneg hBetaXOneLeXTwo hBetaXTwoLe
    (fun i _ => (hBoxBound i).2) (fun i _ => (hBoxBound i).1)
  have hXTwoCubeLe : X₂ ^ 3 ≤ T ^ c := by rw [hXTwoEq, ← pow_mul]; exact pow_le_pow_right₀ hOneLeT (by omega)
  have hBetaXTwoLeT : g.β * X₂ ^ 10 ≤ g.β * T ^ c := by
    rw [hXTwoEq, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by omega)) (by linarith)
  have hA : 400 * (N₂ : ℝ) * N₁ * T ^ 20 ≤ T ^ K := by
    have p1 : (N₂ : ℝ) * N₁ ≤ 2 * T ^ 4 * T := mul_le_mul hNTwoLe hNOneLeT (by positivity) (by positivity)
    have p2 : (800 : ℝ) ≤ T ^ 2 := by nlinarith
    have hTPow9 : T ^ 27 ≤ T ^ K := pow_le_pow_right₀ hOneLeT (by omega)
    calc 400 * (N₂ : ℝ) * N₁ * T ^ 20 = 400 * ((N₂ : ℝ) * N₁) * T ^ 20 := by ring
      _ ≤ 400 * (2 * T ^ 4 * T) * T ^ 20 := by gcongr
      _ = 800 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := by gcongr
      _ = T ^ 27 := by ring
      _ ≤ T ^ K := hTPow9
  have hProdLeInv : 20 * (N₂ : ℝ) * (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ≤ (T ^ 20)⁻¹ := by
    rw [hInvEq, show 20 * (N₂ : ℝ) * (20 * N₁ * (T ^ K)⁻¹) = 400 * N₂ * N₁ / T ^ K by ring, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact Setup2.PathApproximation.mono w hout hXTwoCubeLe hBetaXTwoLeT hProdLeInv

end ZeroEstimates.Field.Quantitative2.LowerBound.OrderedLevels
