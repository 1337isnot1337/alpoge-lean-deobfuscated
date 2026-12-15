/- Reading edition
Shows that scaling decreasing profiles by a nonnegative constant preserves monotonicity,
bounds, support windows and gap conditions, scales good points accordingly, and constructs
reduction witnesses from harmonic balance.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.I.IndependentModularCoordinateExtension
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

theorem scaled_profile_decreasing_bounded_supp {g : ExtendedGridPoint} {n : ℕ} {σ : Type} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α))
    (hProfile2 : ∀ α, g.IsBandConstant (a α)) (hLeOne7 : ∀ α m μ, a α m μ ≤ 1) {betaScale2 supportUpper : ℝ} (hMatchLe : 0 ≤ betaScale2)
    (hBetaGeOne2 : 1 ≤ g.β) (hK : g.β * Real.exp (g.K * g.η) < supportUpper) :
    (∀ α, IsDecreasingProfile n ((betaScale2.toNNReal • a) α)) ∧ (∀ α m μ, ((betaScale2.toNNReal • a) α m μ : ℝ) ≤ betaScale2) ∧
      ∀ α m μ, (betaScale2.toNNReal • a) α m μ ≠ 0 → 1 < μ ∧ μ < supportUpper := by
  have hc : ((betaScale2.toNNReal : ℝ)) = betaScale2 := Real.coe_toNNReal _ hMatchLe
  refine ⟨fun α => ?_, fun α m μ => ?_, fun α m μ hNonzero => ?_⟩
  · obtain ⟨hmeas, ⟨B, hB⟩, hanti, hActivityAux⟩ := ha α
    refine ⟨fun m => ?_, ⟨betaScale2.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · exact (hmeas m).const_mul _
    · exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · exact mul_le_mul_of_nonneg_left (hanti m μ) zero_le
    · funext μ
      show betaScale2.toNNReal * a α m μ = 0
      rw [hActivityAux m hm]
      simp
  · show ((betaScale2.toNNReal * a α m μ : ℝ≥0) : ℝ) ≤ betaScale2
    have h1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast hLeOne7 α m μ
    rw [NNReal.coe_mul, hc]
    calc betaScale2 * (a α m μ : ℝ) ≤ betaScale2 * 1 := mul_le_mul_of_nonneg_left h1 hMatchLe
      _ = betaScale2 := mul_one betaScale2
  · have hne' : a α m μ ≠ 0 := fun h => hNonzero (by
      show betaScale2.toNNReal * a α m μ = 0
      rw [h, mul_zero])
    have hex : ∃ i < g.K, μ ∈ g.windowBand i := by
      by_contra h
      push Not at h
      exact hne' ((hProfile2 α).2 m μ h)
    obtain ⟨i, hi, hμ⟩ := hex
    obtain ⟨hμ1, hMuUpper⟩ := hμ
    have hη := g.eta_pos
    have hβ := g.beta_pos
    have hIMulEtaNonneg : (0 : ℝ) ≤ (i : ℝ) * g.η := by positivity
    have hOneLeExpIEta : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp hIMulEtaNonneg
    have hSuccEtaLeKEta : ((i : ℝ) + 1) * g.η ≤ (g.K : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this hη.le
    have hExpSuccLeExpK : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((g.K : ℝ) * g.η) := Real.exp_le_exp.mpr hSuccEtaLeKEta
    constructor
    · calc (1 : ℝ) ≤ g.β := hBetaGeOne2
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right hβ.le hOneLeExpIEta
        _ < μ := hμ1
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := hMuUpper
        _ ≤ g.β * Real.exp ((g.K : ℝ) * g.η) := mul_le_mul_of_nonneg_left hExpSuccLeExpK hβ.le
        _ < supportUpper := hK

theorem scaled_profile_gap_bounds {n : ℕ} {σ : Type} {i j : σ} {a : σ → ℕ → ℝ → ℝ≥0} {β T betaScale2 lo hi scaleUpper : ℝ} {k : ℕ}
    (hMatchLe : 0 < betaScale2) (hHiLe2 : hi ≤ scaleUpper) (hk : 0 < k) (hRatioLe19 : 2 * hi / k ≤ β / T ^ 2)
    (hint : ∀ m μ, a j m μ ≤ a i m μ ∧ a i (m + 1) μ ≤ a j m μ)
    (hEval13 : ∀ m μ, (a i m μ : ℝ) - a j m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ β / T ^ 2 ≤ betaScale2 * ((a i m μ : ℝ) - a j m μ) ∧
      betaScale2 * ((a i m μ : ℝ) - a j m μ) ≤ μ) :
    (∀ m μ, (betaScale2.toNNReal • a) j m μ ≤ (betaScale2.toNNReal • a) i m μ ∧
      (betaScale2.toNNReal • a) i (m + 1) μ ≤ (betaScale2.toNNReal • a) j m μ) ∧
    (∀ m μ, ((betaScale2.toNNReal • a) i m μ : ℝ) - (betaScale2.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((betaScale2.toNNReal • a) i m μ : ℝ) - (betaScale2.toNNReal • a) j m μ ∧
        ((betaScale2.toNNReal • a) i m μ : ℝ) - (betaScale2.toNNReal • a) j m μ ≤ μ) ∧
    (∀ m μ, ((betaScale2.toNNReal • a) i m μ : ℝ) - (betaScale2.toNNReal • a) j m μ ≠ 0 →
      μ ≤ scaleUpper ∧ 2 * μ / k ≤ ((betaScale2.toNNReal • a) i m μ : ℝ) - (betaScale2.toNNReal • a) j m μ ∧
        ((betaScale2.toNNReal • a) i m μ : ℝ) - (betaScale2.toNNReal • a) j m μ ≤ μ) := by
  have hc : ((betaScale2.toNNReal : ℝ)) = betaScale2 := Real.coe_toNNReal _ hMatchLe.le
  have hdiff : ∀ m μ, ((betaScale2.toNNReal • a) i m μ : ℝ) - (betaScale2.toNNReal • a) j m μ =
      betaScale2 * ((a i m μ : ℝ) - a j m μ) := by
    intro m μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hc]
    ring
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hScaledDiffNeImp : ∀ m μ, ((betaScale2.toNNReal • a) i m μ : ℝ) - (betaScale2.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((betaScale2.toNNReal • a) i m μ : ℝ) - (betaScale2.toNNReal • a) j m μ ∧
        ((betaScale2.toNNReal • a) i m μ : ℝ) - (betaScale2.toNNReal • a) j m μ ≤ μ := by
    intro m μ hNonzero
    rw [hdiff] at hNonzero ⊢
    have hne' : (a i m μ : ℝ) - a j m μ ≠ 0 := fun h => hNonzero (by rw [h, mul_zero])
    obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := hEval13 m μ hne'
    refine ⟨⟨hlo, hhi⟩, ?_, h2⟩
    calc 2 * μ / k ≤ 2 * hi / k := by gcongr
      _ ≤ β / T ^ 2 := hRatioLe19
      _ ≤ _ := h1
  refine ⟨fun m μ => ⟨?_, ?_⟩, hScaledDiffNeImp, fun m μ hNonzero => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hint m μ).1 zero_le
  · exact mul_le_mul_of_nonneg_left (hint m μ).2 zero_le
  · obtain ⟨⟨-, hhi⟩, h1, h2⟩ := hScaledDiffNeImp m μ hNonzero
    exact ⟨hhi.trans hHiLe2, h1, h2⟩

theorem scaled_good_point_properties2 (w : Setup2) (sc : InfiniteDepthScaling) {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, IsDecreasingProfile sc.n (a α)) {V : σ → SampleDomain → ℤ} {x : w.A.M.F} (hx : w.IsGoodCombinedPoint sc a V x) {betaScale2 : ℝ}
    (hMatchLe : 0 ≤ betaScale2) :
    (betaScale2.toNNReal • x).mean2 = 0 ∧ w.PathApproximation (betaScale2.toNNReal • x) (betaScale2 * sc.G) (betaScale2 * sc.G) (betaScale2 * sc.e) ∧
      sc.ω.ForMostGoodPrimes (1 / 10) fun P => ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Bounds5 sc.τ E V →
        dist (w.A.restrictValue P (betaScale2.toNNReal • x)) (w.coneSum2 P sc.n (betaScale2.toNNReal • a) E) ≤ betaScale2 * sc.e := by
  obtain ⟨hXMem, ⟨y, hy, hdy⟩, hXCondition⟩ := hx
  have hc : ((betaScale2.toNNReal : ℝ)) = betaScale2 := Real.coe_toNNReal _ hMatchLe
  refine ⟨?_, ⟨betaScale2.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [Filtration2.degree_smul, hXMem, mul_zero]
  · have h := IsRat.smul w.additionLawsExistIff hy betaScale2.toNNReal
    rwa [hc] at h
  · rw [MetricCone.dist_smul_smul, hc]
    exact mul_le_mul_of_nonneg_left hdy hMatchLe
  · unfold PrimeWeights2.ForMostGoodPrimes at hXCondition ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) hXCondition
    intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP.1
    rw [Setup2.cone_sum_smul w P h7 ha betaScale2.toNNReal hE.1, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hc]
    exact mul_le_mul_of_nonneg_left (hQ E hE.1 hE.2) hMatchLe

theorem exists_reduction_witness_of_balance {c : ℕ} (hc : 2 ≤ c) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hGood16 : ScalingGridBounds c sc g) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {N : ℕ} [NeZero N] {Nodes Grid : Type} [Fintype Nodes]
    [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {X : SampleDomain → ZMod N} {T₀ : SampleDomain → Nodes} {T₁ : SampleDomain → Grid}
    (hNondegData : Uniform2 fun ω => (X ω, T₀ ω, T₁ ω)) {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (AlgNumbers β)] {U : ∀ β, SampleDomain → ZMod (AlgNumbers β)}
    (hU₀ : ∀ a, determinedBy (U (.inl a)) T₀) (hU₁ : ∀ b, determinedBy (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgNumbers β ∧ (AlgNumbers β : ℝ) ≤ Real.exp sc.T)
    (hEncodings : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω β => E β ω) ∧
      ∀ β, prob (fun ω => E β ω ≠ project2 _ (lift2 (U β)) ω) ≤ sc.τ / 4)
    (hNLarge2 : (AlgNumbers (.inr j) : ℝ) * sc.T ^ c ≤ N) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      Bounds5 (sc.τ / 4) E (fun α => α.elim (lift2 X) fun β => lift2 (U β)) := by
  intro P hP
  obtain ⟨E, hENondeg, hEAux⟩ := hEncodings P hP
  have hXTPairNondeg : Uniform2 (pair2 X (pair2 T₀ T₁)) := hNondegData
  have hTPairLoc : Loc (pair2 T₀ T₁) := (Uniform2.snd hXTPairNondeg).1
  have hX : Uniform2 X := Uniform2.of_pair_left hXTPairNondeg
  have hXZ : Indep X (pair2 T₀ T₁) := Uniform2.linear_independent_of_cover hXTPairNondeg
  have hV : ∀ β, determinedBy (lift2 (U β)) (pair2 T₀ T₁) := by
    intro β ω ω' h
    obtain ⟨h0, h1⟩ : T₀ ω = T₀ ω' ∧ T₁ ω = T₁ ω' := Prod.ext_iff.mp h
    rcases β with a | b
    · show ((U (.inl a) ω).val : ℤ) = ((U (.inl a) ω').val : ℤ)
      rw [hU₀ a ω ω' h0]
    · show ((U (.inr b) ω).val : ℤ) = ((U (.inr b) ω').val : ℤ)
      rw [hU₁ b ω ω' h1]
  obtain ⟨⟨-, hInnerBound⟩, -, -, hScaleBound, -⟩ := hGood16
  have hT := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c := by omega
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hOneLeT
  have hTLeTPow : sc.T ≤ sc.T ^ c := le_self_pow₀ hOneLeT (by omega)
  have hBetaGeOne2 : (1 : ℝ) ≤ g.β := by linarith
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hBetaTSqLePow : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ hOneLeBetaT hc
  have hFourBetaLePow : 4 * g.β ≤ (g.β * sc.T) ^ c := by nlinarith
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have hPPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPLeY _
  have hPPowNonneg : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  obtain ⟨hQ, -⟩ := hQb (.inr j)
  have hQNonneg : (0 : ℝ) ≤ (AlgNumbers (.inr j) : ℝ) := by positivity
  have hQLeN : (AlgNumbers (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right hQNonneg hOneLeTPow) hNLarge2
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ N := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ AlgNumbers (.inr j) := hQ
      _ ≤ N := hQLeN
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ hOneLeBetaT
        _ ≤ N := hPQ
    exact_mod_cast this
  obtain ⟨E', hNewEFirst, hNewESecond, hNewEThird⟩ := exists_modular_extension_of_indep hTPairLoc hm hX hXZ hV hENondeg
  refine ⟨E', hNewEFirst, ?_⟩
  rintro (_ | β)
  · refine hNewEThird.trans ?_
    have hNPos : (0 : ℝ) < N := by
      have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      exact this
    have hBetaPos : (0 : ℝ) < g.β := g.beta_pos
    have h4 : 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr
        _ ≤ N := hPQ
    push_cast
    rw [div_le_iff₀ hNPos]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) = ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc ((P : ℕ) : ℝ) ^ sc.n = g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by linarith) hPPowNonneg) (by linarith [sc.eps_pos])
  · exact (hNewESecond β).trans (hEAux β)

end ZeroEstimates
