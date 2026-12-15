/- Reading edition
Establishes inverse fiber coordinates, identifies fiber sizes with prefix sums and bounds
the support, monotonicity and successive drops of fiber profiles.
-/

module

public import P.Zeta.C.ChainDecompositionOfDepthFunctions
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : ZeroDensityData2 L)

private theorem level_weight_nonneg (j : ℕ) : 0 ≤ E.bandScale j := by
  unfold bandScale
  have := E.g.betaPos
  positivity

private theorem beta_le_level_weight (j : ℕ) : E.g.β ≤ E.bandScale j := by
  unfold bandScale
  have hb := E.g.betaPos
  have hη := E.g.etaPos
  have h1 : 1 ≤ Real.exp (j * E.N₁ * E.g.η) := Real.one_le_exp (by positivity)
  nlinarith

private theorem level_weight_mono {i j : ℕ} (h : i ≤ j) : E.bandScale i ≤ E.bandScale j := by
  unfold bandScale
  have hb := E.g.betaPos
  have hη := E.g.etaPos
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  gcongr

private theorem five_le_prime_cast : (5 : ℝ) ≤ E.P := by
  have := E.primeBound
  exact_mod_cast this

private theorem level_weight_add_step (j : ℕ) : E.bandScale (j + E.m₁) = E.P * E.bandScale j := by
  unfold bandScale
  have hP : (0 : ℝ) < E.P := by linarith [five_le_prime_cast E]
  push_cast
  rw [show ((j : ℝ) + E.m₁) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + E.N₁ * E.m₁ * E.g.η by ring, Real.exp_add,
    E.clippedFloor, Real.exp_log hP]
  ring

private theorem fiber_endpoint_gap_lt_step {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) :
    V.2 < E.index7 ∧ E.index7 - 1 - V.2 < E.m₁ := by
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hV
  have hx2 : x.2 < E.index7 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
  have hm : 0 < E.m₁ := E.hFiberBound2
  have h1 := Nat.div_add_mod (E.index7 - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.index7 - 1 - x.2) hm
  simp only [frobeniusNormalize]
  rw [mul_comm] at h1
  generalize (E.index7 - 1 - x.2) / E.m₁ * E.m₁ = M at h1 ⊢
  omega

private theorem step_mul_le_endpoint2 {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.chainLength3 V) : k * E.m₁ ≤ V.2 := by
  unfold chainLength3 at hk
  exact (Nat.le_div_iff_mul_le E.hFiberBound2).1 (by omega)

private theorem step_index_of_fiber_point {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) {k : ℕ}
    (hk : k < E.chainLength3 V) : E.shiftCount (E.shiftSite V k).2 = k := by
  obtain ⟨hV2, hVr⟩ := fiber_endpoint_gap_lt_step E hV
  have hkm2 := step_mul_le_endpoint2 E hk
  have hm : 0 < E.m₁ := E.hFiberBound2
  simp only [shiftCount, shiftSite]
  have e : E.index7 - 1 - (V.2 - k * E.m₁) = (E.index7 - 1 - V.2) + k * E.m₁ := by
    generalize k * E.m₁ = M at hkm2 ⊢
    omega
  rw [e, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hVr, zero_add]

private theorem exists_prefix_interval (f : ℕ → ℕ) {h j : ℕ} (hj : j < Local2.LocalFiltration2.prefixSum2 f h) :
    ∃ i < h, Local2.LocalFiltration2.prefixSum2 f i ≤ j ∧ j < Local2.LocalFiltration2.prefixSum2 f (i + 1) := by
  induction h with
  | zero => simp [Local2.LocalFiltration2.prefixSum2] at hj
  | succ h ih =>
    by_cases hlt : j < Local2.LocalFiltration2.prefixSum2 f h
    · obtain ⟨i, hi, h1, h2⟩ := ih hlt
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨h, by omega, by omega, hj⟩

private theorem fiber_weight_bounds (f : DepthProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) :
    E.bandScale (E.shiftSite V k).2 / E.P ≤ E.chainScale f V k ∧
      E.chainScale f V k ≤ E.bandScale (E.shiftSite V k).2 := by
  have hP : (1 : ℝ) ≤ E.P := by linarith [five_le_prime_cast E]
  have h0 := level_weight_nonneg E (E.shiftSite V k).2
  have hd : E.bandScale (E.shiftSite V k).2 / E.P ≤ E.bandScale (E.shiftSite V k).2 := div_le_self h0 hP
  unfold chainScale
  split_ifs
  · exact ⟨le_rfl, hd⟩
  · exact ⟨hd, le_rfl⟩

theorem fiber_point_properties {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) {k : ℕ} (hk : k < E.chainLength3 V) :
    E.frobeniusNormalize (E.shiftSite V k) = V ∧ (E.shiftSite V k).2 < E.index7 := by
  obtain ⟨hV2, -⟩ := fiber_endpoint_gap_lt_step E hV
  have hkm2 := step_mul_le_endpoint2 E hk
  have hn := step_index_of_fiber_point E hV hk
  refine ⟨?_, ?_⟩
  · change (E.Frame2⁻¹ ^ E.shiftCount (E.shiftSite V k).2 * (E.shiftSite V k).1,
      (E.shiftSite V k).2 + E.shiftCount (E.shiftSite V k).2 * E.m₁) = V
    rw [hn]
    simp only [shiftSite]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, inv_mul_cancel_left]
    · exact Nat.sub_add_cancel hkm2
  · simp only [shiftSite]
    exact lt_of_le_of_lt (Nat.sub_le _ _) hV2

theorem fiber_coordinates_inverse (x : (L ≃ₐ[ℚ] L) × ℕ) (hx : x.2 < E.index7) :
    E.shiftSite (E.frobeniusNormalize x) (E.shiftCount x.2) = x ∧ E.shiftCount x.2 < E.chainLength3 (E.frobeniusNormalize x) := by
  have hm : 0 < E.m₁ := E.hFiberBound2
  refine ⟨?_, ?_⟩
  · simp only [shiftSite, frobeniusNormalize, shiftCount]
    refine Prod.ext ?_ ?_
    · simp only [inv_pow, mul_inv_cancel_left]
    · exact Nat.add_sub_cancel _ _
  · simp only [chainLength3, frobeniusNormalize, shiftCount]
    rw [Nat.add_mul_div_right _ _ hm]
    generalize x.2 / E.m₁ = A
    generalize (E.index7 - 1 - x.2) / E.m₁ = B
    omega

theorem prefix_sum_eq_fiber_size (f : DepthProfile L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) :
    Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) (E.chainLength3 V) = E.classMass f V := by
  unfold Local2.LocalFiltration2.prefixSum2 classMass
  refine Finset.sum_nbij' (E.shiftSite V) (fun x => E.shiftCount x.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k < E.chainLength3 V := Finset.mem_range.1 hk
    obtain ⟨h1, h2⟩ := fiber_point_properties E hV hk'
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨h2, h1⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (fiber_coordinates_inverse E x hx.1).2
    rw [hx.2] at h
    exact Finset.mem_range.2 h
  · intro k hk
    exact step_index_of_fiber_point E hV (Finset.mem_range.1 hk)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hx
    have h := (fiber_coordinates_inverse E x hx.1).1
    rw [hx.2] at h
    exact h
  · intro k hk
    simp only [chainDepth, if_pos (Finset.mem_range.1 hk)]

theorem fiber_weight_nonneg (f : DepthProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : 0 ≤ E.chainScale f V k := by
  exact le_trans (div_nonneg (level_weight_nonneg E _) (Nat.cast_nonneg _)) (fiber_weight_bounds E f V k).1

theorem fiber_weight_antitone (f : DepthProfile L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) {k k' : ℕ} (hBitStep : k ≤ k')
    (hk' : k' < E.chainLength3 V) : E.chainScale f V k' ≤ E.chainScale f V k := by
  have hP : (0 : ℝ) < E.P := by linarith [five_le_prime_cast E]
  have hkm' := step_mul_le_endpoint2 E hk'
  have hkk' : k * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ hBitStep
  have hle : E.bandScale (E.shiftSite V k').2 ≤ E.bandScale (E.shiftSite V k).2 :=
    level_weight_mono E (Nat.sub_le_sub_left hkk' _)
  unfold chainScale
  split_ifs with h1 h2 h2
  · exact div_le_div_of_nonneg_right hle hP.le
  · exact absurd (fun k'' hk'' => h1 k'' (lt_of_lt_of_le hk'' hBitStep)) h2
  · have hlt : k < k' := by
      rcases lt_or_eq_of_le hBitStep with h | h
      · exact h
      · subst h
        exact absurd h2 h1
    have hMulLe52 : (k + 1) * E.m₁ ≤ k' * E.m₁ := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at hMulLe52
    simp only [shiftSite]
    have e1 : V.2 - k * E.m₁ = (V.2 - k * E.m₁ - E.m₁) + E.m₁ := by
      generalize k * E.m₁ = M at hMulLe52 hkk' ⊢
      generalize k' * E.m₁ = M' at hMulLe52 hkk' hkm' ⊢
      omega
    have e2 : V.2 - k' * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
      generalize k * E.m₁ = M at hMulLe52 hkk' ⊢
      generalize k' * E.m₁ = M' at hMulLe52 hkk' hkm' ⊢
      omega
    rw [e1, level_weight_add_step, le_div_iff₀ hP]
    have := level_weight_mono E e2
    nlinarith
  · exact hle

theorem fiber_profile_zero_of_size_le (f : DepthProfile L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) {j : ℕ}
    (hj : E.classMass f V ≤ j) : E.chainProfile f V j = 0 := by
  unfold chainProfile
  apply Local2.LocalFiltration2.sigma_eq_zero_of_ge
  rw [prefix_sum_eq_fiber_size E f hV]
  exact hj

theorem fiber_profile_antitone_nonneg (f : DepthProfile L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) :
    Antitone (E.chainProfile f V) ∧ ∀ j, 0 ≤ E.chainProfile f V j := by
  have hμ : ∀ i < E.chainLength3 V, 0 ≤ E.chainScale f V i := fun i _ => fiber_weight_nonneg E f V i
  exact ⟨Local2.LocalFiltration2.sigma_antitone hμ, fun j => Local2.LocalFiltration2.sigma_nonneg hμ j⟩

theorem fiber_profile_drop_bounds (f : DepthProfile L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.index7) (hPLeT3 : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) (j : ℕ) :
    (E.chainProfile f V j - E.chainProfile f V (j + 1) = 0 ∨
        E.g.β / E.sc.T ≤ E.chainProfile f V j - E.chainProfile f V (j + 1)) ∧
      E.chainProfile f V j - E.chainProfile f V (j + 1) ≤ E.bandScale (E.index7 - E.m₁) := by
  have hFiveLeP := five_le_prime_cast E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.betaPos
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have hAux := level_weight_nonneg E (E.index7 - E.m₁)
  unfold chainProfile
  by_cases hj : Local2.LocalFiltration2.prefixSum2 (E.chainDepth f V) (E.chainLength3 V) ≤ j
  · rw [Local2.LocalFiltration2.sigma_eq_zero_of_ge hj, Local2.LocalFiltration2.sigma_eq_zero_of_ge (le_trans hj (Nat.le_succ j))]
    exact ⟨Or.inl (by ring), by linarith⟩
  · push_neg at hj
    obtain ⟨i, hi, h1, h2⟩ := exists_prefix_interval (E.chainDepth f V) hj
    rw [Local2.LocalFiltration2.sigma_sub_succ_eq hi h1 h2]
    have hdi : E.chainDepth f V i ≠ 0 := by
      rw [Local2.LocalFiltration2.prefixSum_succ] at h2
      omega
    have hfi : f (E.shiftSite V i).1 (E.shiftSite V i).2 ≠ 0 := by
      simpa only [chainDepth, if_pos hi] using hdi
    have hbelow := hf _ _ hfi
    obtain ⟨hs1, hStep47⟩ := fiber_weight_bounds E f V i
    refine ⟨Or.inr ?_, ?_⟩
    · have hbl := beta_le_level_weight E (E.shiftSite V i).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.bandScale (E.shiftSite V i).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    · exact hStep47.trans (level_weight_mono E (by omega))

theorem family_fiber_profile_le {ι : Type} [Fintype ι] {f : ι → DepthProfile L} {n m F : ℕ} {Λ : ℝ}
    (h : E.IsSeparatedFamily f n m F Λ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) (j : ℕ) :
    E.chainProfile (sumDepths f) V j ≤ F * Λ / E.P := by
  have hFiveLeP := five_le_prime_cast E
  have hP : (0 : ℝ) < E.P := by linarith
  have hΛ := h.lambda_nonneg
  have hNonzeroImp : ∀ k < E.chainLength3 V, E.chainDepth (sumDepths f) V k ≠ 0 →
      E.bandScale ((E.shiftSite V k).2 + 1) ≤ Λ := by
    intro k hk hdk
    have hsum : ∑ a, f a (E.shiftSite V k).1 (E.shiftSite V k).2 ≠ 0 := by
      simpa only [chainDepth, if_pos hk, sumDepths] using hdk
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    exact h.support_le a _ _ ha
  have hCoeffBound : ∀ i < E.chainLength3 V, E.chainDepth (sumDepths f) V i ≠ 0 → E.chainScale (sumDepths f) V i ≤ Λ / E.P := by
    intro i hi hdi
    unfold chainScale
    split_ifs with hAbsBound
    · exact div_le_div_of_nonneg_right ((level_weight_mono E (Nat.le_succ _)).trans (hNonzeroImp i hi hdi)) hP.le
    · push_neg at hAbsBound
      obtain ⟨k, hk, hdk⟩ := hAbsBound
      have hkm2 := step_mul_le_endpoint2 E hi
      have hMulLe52 : (k + 1) * E.m₁ ≤ i * E.m₁ := Nat.mul_le_mul_right _ hk
      rw [add_mul, one_mul] at hMulLe52
      have hk' := hNonzeroImp k (lt_trans hk hi) hdk
      simp only [shiftSite] at hk' ⊢
      have e1 : E.bandScale (V.2 - k * E.m₁) = E.P * E.bandScale (V.2 - k * E.m₁ - E.m₁) := by
        rw [← level_weight_add_step]
        congr 1
        generalize k * E.m₁ = M at hMulLe52 ⊢
        generalize i * E.m₁ = M' at hMulLe52 hkm2 ⊢
        omega
      have e2 : V.2 - i * E.m₁ ≤ V.2 - k * E.m₁ - E.m₁ := by
        generalize k * E.m₁ = M at hMulLe52 ⊢
        generalize i * E.m₁ = M' at hMulLe52 hkm2 ⊢
        omega
      have h3 := level_weight_mono E e2
      have h4 := level_weight_mono E (Nat.le_succ (V.2 - k * E.m₁))
      rw [le_div_iff₀ hP]
      nlinarith
  calc E.chainProfile (sumDepths f) V j ≤ E.chainProfile (sumDepths f) V 0 :=
        (fiber_profile_antitone_nonneg E (sumDepths f) hV).1 (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range (E.chainLength3 V), (E.chainDepth (sumDepths f) V i : ℝ) * E.chainScale (sumDepths f) V i := by
        unfold chainProfile
        exact Local2.LocalFiltration2.sigma_zero
    _ ≤ ∑ i ∈ Finset.range (E.chainLength3 V), (E.chainDepth (sumDepths f) V i : ℝ) * (Λ / E.P) := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hd : E.chainDepth (sumDepths f) V i = 0
        · simp [hd]
        · exact mul_le_mul_of_nonneg_left (hCoeffBound i (Finset.mem_range.1 hi) hd) (Nat.cast_nonneg _)
    _ = (E.classMass (sumDepths f) V : ℝ) * (Λ / E.P) := by
        rw [← Finset.sum_mul, ← prefix_sum_eq_fiber_size E (sumDepths f) hV]
        unfold Local2.LocalFiltration2.prefixSum2
        push_cast
        rfl
    _ ≤ F * (Λ / E.P) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.aggregate_sum_flat_le V) (div_nonneg hΛ hP.le)
    _ = F * Λ / E.P := by ring

theorem adjusted_profile_properties (f : DepthProfile L) (hf : ∀ τ j, f τ j ≠ 0 → j + E.m₁ < E.index7) (hPLeT3 : (E.P : ℝ) ≤ E.sc.T)
    {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.siteImage) {k : ℕ} (hk : k < E.chainLength3 V) (hNonzero24 : E.chainDepth f V k ≠ 0) :
    (∀ j, E.chainProfileStep f V k j ≤ E.chainProfile f V j) ∧ (∀ j, E.classMass f V ≤ j → E.chainProfileStep f V k j = 0) ∧
      ∀ j, E.chainProfileStep f V k j - E.chainProfileStep f V k (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ E.chainProfileStep f V k j - E.chainProfileStep f V k (j + 1) ∧
          E.chainProfileStep f V k j - E.chainProfileStep f V k (j + 1) ≤ E.bandScale (E.shiftSite V k).2) := by
  have hFiveLeP := five_le_prime_cast E
  have hP : (0 : ℝ) < E.P := by linarith
  have hb := E.g.betaPos
  have hT : (0 : ℝ) < E.sc.T := by linarith
  have hμ : ∀ i < E.chainLength3 V, 0 ≤ E.chainScale f V i := fun i _ => fiber_weight_nonneg E f V i
  have hanti : ∀ i k, i ≤ k → k < E.chainLength3 V → E.chainScale f V k ≤ E.chainScale f V i :=
    fun i k hik hk => fiber_weight_antitone E f hV hik hk
  have hle : ∀ j, E.chainProfileStep f V k j ≤ E.chainProfile f V j := fun j =>
    (Local2.LocalFiltration2.droppedTangent_le_tangent (hμ k hk) j).trans (Local2.LocalFiltration2.tangent_le_sigma hμ hanti hk j)
  refine ⟨hle, fun j hj => ?_, fun j => ?_⟩
  · have h1 := hle j
    rw [fiber_profile_zero_of_size_le E f hV hj] at h1
    have h0 : 0 ≤ E.chainProfileStep f V k j := le_max_left _ _
    linarith
  · have ht : 0 < E.g.β / E.sc.T := div_pos hb hT
    obtain ⟨hs1, hStep47⟩ := fiber_weight_bounds E f V k
    have htμ : E.g.β / E.sc.T ≤ E.chainScale f V k := by
      have hbl := beta_le_level_weight E (E.shiftSite V k).2
      have e1 : E.g.β / E.sc.T ≤ E.g.β / E.P := by
        rw [div_le_div_iff₀ hT hP]
        nlinarith
      have e2 : E.g.β / E.P ≤ E.bandScale (E.shiftSite V k).2 / E.P := div_le_div_of_nonneg_right hbl hP.le
      linarith
    rcases Local2.LocalFiltration2.droppedTangent_sub_succ_cases hμ ht hk htμ j with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h2.trans hStep47⟩

end ZetaTheory.ZeroDensityData2

end
