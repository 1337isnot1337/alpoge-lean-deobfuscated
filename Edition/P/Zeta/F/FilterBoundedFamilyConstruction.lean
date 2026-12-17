/- Reading edition
Proves logarithmic helper bounds, injectivity of the modular grid lift, and existence of a
nonempty bounded integer array family satisfying lift-size and weighted finite-entropy
bounds.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.B.BoundedIntegerFamilyEntropyBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

private theorem log_le_div_five {Θ : ℝ} (hΘ : 100 ≤ Θ) : Real.log Θ ≤ Θ / 5 := by
  have h := Real.log_le_rpow_div (x := Θ) (ε := 1 / 2) (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ Θ by linarith)
  have hTenLeSqrtTheta : (10 : ℝ) ≤ Real.sqrt Θ := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hΘ
  nlinarith

private theorem log_mul_powers_le_theta_sq {Θ : ℝ} {C κ m N : ℕ} (hN : 1 ≤ N) (hC : 1 ≤ C) (hκ : 1 ≤ κ) (hm : 1 ≤ m)
    (hΘ : 100 ≤ Θ) (hCLeTheta : (C : ℝ) ≤ Θ) (hKappaLe3 : (κ : ℝ) ≤ Θ) (hMLeTheta : (m : ℝ) ≤ Θ)
    (hLogNLeTheta : Real.log N ≤ Θ) :
    Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 := by
  have hNPos7 : (0 : ℝ) < N := by exact_mod_cast hN
  have hOneLeC : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hOneLeKappa6 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hOneLeProd8 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le hOneLeKappa6 hm1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have hLogCLeLogTheta : Real.log C ≤ Real.log Θ := Real.log_le_log (by linarith) hCLeTheta
  have hLogKappaM : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
    have h2 : Real.log ((κ : ℝ) * m) ≤ Real.log (Θ ^ 2) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have h1 : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
    mul_le_mul hMLeTheta hLogCLeLogTheta (Real.log_nonneg hOneLeC) (by linarith)
  have h2 : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) :=
    mul_le_mul hCLeTheta hLogKappaM (Real.log_nonneg hOneLeProd8) (by linarith)
  have h5 := log_le_div_five hΘ
  have hThetaLogBound : Θ * Real.log Θ ≤ Θ * (Θ / 5) := mul_le_mul_of_nonneg_left h5 (by linarith)
  nlinarith

private theorem uncurryFinset_abs_le {κ m : ℕ} {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {entryBound : ℝ}
    (hEntryBound : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ entryBound) :
    ∀ z ∈ uncurryFinset E, ∀ α, |((z α : ℤ) : ℝ)| ≤ entryBound := by
  intro z hz α
  simp only [uncurryFinset, Finset.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact hEntryBound a ha α.1 α.2

private theorem gridLiftInt_injective {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) :
    Function.Injective (gridLiftInt 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

theorem exists_bounded_entropy_family : ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ (Θ : ℝ) (κ m N : ℕ) [NeZero N], 1 ≤ κ → 1 ≤ m →
    100 ≤ Θ → (C : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → Real.log N ≤ Θ →
    ∃ E : Finset (Fin κ → Fin (m + 1) → ℤ), (uncurryFinset E).Nonempty ∧
      Function.Injective (gridLiftInt (uncurryFinset E) N) ∧
      (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) ∧
      (∀ x α, |(gridLiftInt (uncurryFinset E) N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ∧
      Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ≤ Θ ^ 2 ∧
      (∑ v, complementWeight v * ∑ i : Fin m,
          AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              transformVec v (liftResidueArray (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * AuxiliaryTheory.FiniteEntropy.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (tetrahedralNumber m : ℝ) * indicatorWeight + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) := by
  obtain ⟨regConst, hHullConst, hreg⟩ := exists_bounded_set_with_entropy_bound
  refine ⟨⌈8 * regConst⌉₊, ?_⟩
  intro C hC Θ κ m N _ hκ hm hΘ hCLeTheta hKappaLe3 hMLeTheta hLogNLeTheta
  obtain ⟨E, entryBound, hENonempty, hRb, hEntryBound, hH⟩ := hreg m κ hκ
  have hEightMulLeC : 8 * regConst ≤ (C : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hC)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hOneLeC : 1 ≤ C := by exact_mod_cast (show (1 : ℝ) ≤ C by linarith)
  have hOneLeKappa6 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hOneLeProd8 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le hOneLeKappa6 hm1
  have hParameterBound := log_mul_powers_le_theta_sq (N := N) (by exact_mod_cast hN1) hOneLeC hκ hm hΘ hCLeTheta hKappaLe3 hMLeTheta hLogNLeTheta
  have hRadiusNonneg : 0 ≤ entryBound := by
    obtain ⟨y, hy⟩ := hENonempty
    exact (abs_nonneg _).trans (hEntryBound y hy ⟨0, hκ⟩ 0)
  have hsq : (((m + 1) * κ : ℕ) : ℝ) ^ 2 ≤ 4 * ((κ : ℝ) * m) ^ 2 := by
    push_cast
    have h1 : ((m : ℝ) + 1) * κ ≤ 2 * ((κ : ℝ) * m) := by nlinarith
    have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * κ := by positivity
    calc (((m : ℝ) + 1) * κ) ^ 2 ≤ (2 * ((κ : ℝ) * m)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 4 * ((κ : ℝ) * m) ^ 2 := by ring
  have hEightMulPowLe : 8 * regConst ^ m ≤ (C : ℝ) ^ m := by
    have hEightLePow : (8 : ℝ) ≤ 8 ^ m := by
      calc (8 : ℝ) = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hm
    calc 8 * regConst ^ m ≤ 8 ^ m * regConst ^ m :=
          mul_le_mul_of_nonneg_right hEightLePow (by positivity)
      _ = (8 * regConst) ^ m := (mul_pow _ _ _).symm
      _ ≤ (C : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hEightMulLeC m
  have hTwoLeC : 2 ≤ C := by exact_mod_cast (show (2 : ℝ) ≤ C by linarith)
  have hKappaMSqLePow : ((κ : ℝ) * m) ^ 2 ≤ ((κ : ℝ) * m) ^ C := pow_le_pow_right₀ hOneLeProd8 hTwoLeC
  have hX1 : 1 ≤ ((κ : ℝ) * m) ^ 2 * regConst ^ m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeProd8) (one_le_pow₀ hHullConst)
  have hRadiusBound6 : entryBound ≤ 4 * ((κ : ℝ) * m) ^ 2 * regConst ^ m :=
    hRb.trans (mul_le_mul_of_nonneg_right hsq (by positivity))
  have hRadiusAddOne : entryBound + 1 ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C :=
    calc entryBound + 1 ≤ ((κ : ℝ) * m) ^ 2 * (8 * regConst ^ m) := by nlinarith
      _ ≤ ((κ : ℝ) * m) ^ C * (C : ℝ) ^ m := mul_le_mul hKappaMSqLePow     hEightMulPowLe (by positivity) (by positivity)
      _ = (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := mul_comm _ _
  have hOneLeProduct : 1 ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul hN1 h1 (by norm_num) (by linarith)
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring
  have hRadiusScaled : entryBound ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    have h1 : (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) :=
      le_mul_of_one_le_left (by positivity) hN1
    rw [← mul_assoc] at h1
    linarith
  refine ⟨E, hENonempty.map, gridLiftInt_injective _, ?_, ?_, hOneLeProduct, hParameterBound, hH N⟩
  · intro y hy k l
    calc |((y k l : ℤ) : ℝ)| ≤ entryBound := hEntryBound y hy k l
      _ ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := hRadiusScaled
      _ = Real.exp (Real.log ((N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)) :=
          (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Θ ^ 2) := Real.exp_le_exp.mpr hParameterBound
  · intro x α
    have hz := uncurryFinset_abs_le hEntryBound x.1.1 x.1.2 α
    have hValNonneg : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := by positivity
    have hValLtN : ((x.2 α).val : ℝ) < N := by exact_mod_cast ZMod.val_lt (x.2 α)
    have hT : (gridLiftInt (uncurryFinset E) N x α : ℝ) = (N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ) := by
      simp [gridLiftInt]
    rw [hT]
    have hNPos7 : (0 : ℝ) ≤ N := by linarith
    calc |(N : ℝ) * (x.1.1 α : ℝ) + ((x.2 α).val : ℝ)|
        ≤ |(N : ℝ) * (x.1.1 α : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
      _ = (N : ℝ) * |(x.1.1 α : ℝ)| + ((x.2 α).val : ℝ) := by
          rw [abs_mul, abs_of_nonneg hNPos7, abs_of_nonneg hValNonneg]
      _ ≤ (N : ℝ) * entryBound + N := by nlinarith
      _ = (N : ℝ) * (entryBound + 1) := by ring
      _ ≤ (N : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) := mul_le_mul_of_nonneg_left hRadiusAddOne hNPos7
      _ = (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by ring

end ZetaTheory.Filter
