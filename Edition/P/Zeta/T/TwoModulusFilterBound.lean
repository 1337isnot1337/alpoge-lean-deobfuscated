/- Reading edition
Counts wraparound events under translations, checks admissibility of tiered weights and selects a
chain of moduli to prove a lift bound for the digit shift. Warnings: `hMuLower` states the upper
bound `Real.log Q' ≤ T ^ (1 / 1000 : ℝ)`, not a lower bound. `hSmallTermBound` binds `0 ≤ τ`, not
a bound on a small term. No simplex property of `weightedSimplex` is stated or proved in this
module.
-/

module
public import P.Zeta.T.TieredProfileProperties
public import P.Zeta.A.ApproximantSupply
public import P.Zeta.P.PointwiseWeightOrdering
import P.Zeta.A.ActionComparisonCalculus
import P.Zeta.A.ApproximateActionPerturbation
import P.ZeroEstimates.G.GeometricGridRectangleIntegrals

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter


private theorem card_filter_add_overflow_le {n : ℕ} [NeZero n] (a : ZMod n) (v : ℕ) :
    (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card ≤ v := by
  classical
  have h1 : (Finset.univ.filter fun c : ZMod n => n ≤ (a + c).val + v).card =
      (Finset.univ.filter fun b : ZMod n => n ≤ b.val + v).card := by
    apply Finset.card_nbij' (fun c => a + c) (fun b => b - a)
    · exact fun c hc => by simpa using hc
    · exact fun b hb => by simpa using hb
    · exact fun c _ => by simp
    · exact fun b _ => by simp
  rw [h1]
  calc (Finset.univ.filter fun b : ZMod n => n ≤ b.val + v).card
      ≤ (Finset.Ico (n - v) n).card := by
        apply Finset.card_le_card_of_injOn (fun b => b.val)
        · intro b hb
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
          simp only [Finset.coe_Ico, Set.mem_Ico]
          exact ⟨by omega, ZMod.val_lt b⟩
        · intro b₁ _ b₂ _ h
          exact ZMod.val_injective n h
    _ ≤ v := by
        rw [Nat.card_Ico]
        omega

private theorem card_wraparound_mul_le {X : Type*} [Fintype X] {n : ℕ} [NeZero n] (e : ZMod n → X ≃ X)
    (φ : X → ZMod n) (v : X → ℕ) (V : ℕ) (hφ : ∀ c x, φ (e c x) = φ x + c)
    (hWitness : ∀ c x, v (e c x) = v x) (hV : ∀ x, v x ≤ V) :
    n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card ≤ V * Fintype.card X := by
  classical
  have hc : ∀ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card =
      (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card := by
    intro c
    apply Finset.card_nbij' (fun x => e c x) (fun x => (e c).symm x)
    · exact fun x hx => by simpa using hx
    · exact fun x hx => by simpa using hx
    · exact fun x _ => by simp
    · exact fun x _ => by simp
  calc n * (Finset.univ.filter fun x => n ≤ (φ x).val + v x).card
      = ∑ c : ZMod n, (Finset.univ.filter fun x => n ≤ (φ (e c x)).val + v (e c x)).card := by
        rw [Finset.sum_congr rfl (fun c _ => hc c), Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ = ∑ x : X, (Finset.univ.filter fun c : ZMod n => n ≤ (φ x + c).val + v x).card := by
        simp only [Finset.card_filter, hφ, hWitness]
        exact Finset.sum_comm
    _ ≤ ∑ _x : X, V := Finset.sum_le_sum fun x _ => (card_filter_add_overflow_le (φ x) (v x)).trans (hV x)
    _ = V * Fintype.card X := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private theorem digitShift_bijective {κ m N N₁ : ℕ} {𝓔 : Finset (CoordIndex2 κ m → ℤ)} (D : CoordIndex2 κ m → ZMod N₁) :
    Function.Bijective fun x : weightedSimplex 𝓔 N => residualShiftAct (N₁ := N₁) x D :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight fun α => (((D α).val : ℕ) : ZMod N))).bijective

private theorem digitShift_combine {κ m N Q N₁ : ℕ} [NeZero Q] {𝓔 : Finset (CoordIndex2 κ m → ℤ)}
    (x : weightedSimplex 𝓔 N) (d : CoordIndex2 κ m → ZMod Q) (d₁ : CoordIndex2 κ m → ZMod N₁)
    (h : ∀ α, (d α).val + (d₁ α).val < Q) :
    residualShiftAct (N₁ := Q) (residualShiftAct (N₁ := N₁) x d₁) d =
      residualShiftAct (N₁ := Q) x (fun α => PrimePowerApproximation.addLiftedResidue Q N₁ (d α) (d₁ α)) := by
  refine Prod.ext rfl (funext fun α => ?_)
  have hα := h α
  have hWitness : (d α + (((d₁ α).val : ℕ) : ZMod Q)).val = (d α).val + (d₁ α).val := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_left _ _) hα),
      Nat.mod_eq_of_lt hα]
  simp only [residualShiftAct, liftAdd, PrimePowerApproximation.addLiftedResidue]
  rw [hWitness]
  push_cast
  ring

open Classical in
private theorem card_wraparound_triples_le {κ m N Q N₁ : ℕ} [NeZero N] [NeZero Q] [NeZero N₁] (𝓔 : Finset (CoordIndex2 κ m → ℤ))
    {τ : ℝ} (hτ : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q) :
    ((Finset.univ.filter fun p : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ m → ZMod N₁) =>
        residualShiftAct (N₁ := Q) (residualShiftAct (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          residualShiftAct (N₁ := Q) p.1 (fun α => PrimePowerApproximation.addLiftedResidue Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      τ * (Fintype.card (weightedSimplex 𝓔 N) * Fintype.card (CoordIndex2 κ m → ZMod Q) *
        Fintype.card (CoordIndex2 κ m → ZMod N₁)) := by
  have hQ : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  let S : CoordIndex2 κ m → Finset (weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ m → ZMod N₁)) := fun β =>
    Finset.univ.filter fun p => Q ≤ (p.2.1 β).val + (p.2.2 β).val
  have hS : ∀ β, Q * (S β).card ≤
      N₁ * Fintype.card (weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ m → ZMod N₁)) :=
    fun β => card_wraparound_mul_le
      (fun c => Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
        (Equiv.addRight (Pi.single β c : CoordIndex2 κ m → ZMod Q)) (Equiv.refl _)))
      (fun p : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ m → ZMod N₁) => p.2.1 β)
      (fun p : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ m → ZMod N₁) => (p.2.2 β).val) N₁
      (fun c p => by simp [Equiv.prodCongr_apply])
      (fun c p => by simp [Equiv.prodCongr_apply]) (fun p => (ZMod.val_lt _).le)
  have hCardPlaneNorm : Fintype.card (CoordIndex2 κ m) = κ * (m + 1) := by
    simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
  have hP : (Fintype.card (weightedSimplex 𝓔 N) : ℝ) * Fintype.card (CoordIndex2 κ m → ZMod Q) *
      Fintype.card (CoordIndex2 κ m → ZMod N₁) =
      (Fintype.card (weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ m → ZMod N₁)) : ℝ) := by
    push_cast [Fintype.card_prod]
    ring
  rw [hP]
  have hsum : Q * ∑ β, (S β).card ≤
      κ * (m + 1) * N₁ * Fintype.card (weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ m → ZMod N₁)) := by
    rw [Finset.mul_sum]
    calc ∑ β, Q * (S β).card
        ≤ ∑ _β : CoordIndex2 κ m, N₁ * Fintype.card (weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ m → ZMod N₁)) :=
          Finset.sum_le_sum fun β _ => hS β
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, hCardPlaneNorm, smul_eq_mul]
          ring
  have hcard : (Finset.univ.filter fun p : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ m → ZMod N₁) =>
        residualShiftAct (N₁ := Q) (residualShiftAct (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
          residualShiftAct (N₁ := Q) p.1 (fun α => PrimePowerApproximation.addLiftedResidue Q N₁ (p.2.1 α) (p.2.2 α))).card ≤
      ∑ β, (S β).card := by
    refine le_trans (Finset.card_le_card ?_) Finset.card_biUnion_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter]
    by_contra hNonzero
    simp only [not_exists, not_le] at hNonzero
    exact hp (digitShift_combine p.1 p.2.1 p.2.2 hNonzero)
  have hQMulFilteredCard : (Q : ℝ) * ((Finset.univ.filter
        fun p : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ m → ZMod N₁) =>
          residualShiftAct (N₁ := Q) (residualShiftAct (N₁ := N₁) p.1 p.2.2) p.2.1 ≠
            residualShiftAct (N₁ := Q) p.1 (fun α => PrimePowerApproximation.addLiftedResidue Q N₁ (p.2.1 α) (p.2.2 α))).card : ℝ) ≤
      ((κ * (m + 1) * N₁ : ℕ) : ℝ) *
        Fintype.card (weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ m → ZMod N₁)) := by
    exact_mod_cast (Nat.mul_le_mul_left Q hcard).trans hsum
  have hTauMulCard := mul_le_mul_of_nonneg_right hτ
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ m → ZMod N₁))))
  refine le_of_mul_le_mul_left ?_ hQ
  calc _ ≤ _ := hQMulFilteredCard
    _ ≤ _ := hTauMulCard
    _ = _ := by ring

private theorem indicator_sum_eq_of_mem (g : ExtendedGridPoint) (s : Finset ℕ) (c : ℕ → ℝ≥0) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.schemeTensor i) :
    ∑ i' ∈ s, c i' * (g.schemeTensor i').indicator 1 μ = if i ∈ s then c i else 0 := by
  have hIndicatorCoeff : ∀ i', c i' * (g.schemeTensor i').indicator 1 μ = if i = i' then c i' else 0 := by
    intro i'
    by_cases h : i = i'
    · subst h
      simp [hμ]
    · have hn : μ ∉ g.schemeTensor i' := fun h' => Set.disjoint_left.mp (g.grid_intervals_disjoint h) hμ h'
      simp [h, hn]
  rw [Finset.sum_congr rfl (fun i' _ => hIndicatorCoeff i'), Finset.sum_ite_eq]

private theorem indicator_sum_eq_zero (g : ExtendedGridPoint) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (hμ : ∀ i ∈ s, μ ∉ g.schemeTensor i) : ∑ i' ∈ s, c i' * (g.schemeTensor i').indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [hμ i hi]

private theorem exists_mem_of_indicator_sum_ne (g : ExtendedGridPoint) (s : Finset ℕ) (c : ℕ → ℝ≥0) {μ : ℝ}
    (h : ∑ i' ∈ s, c i' * (g.schemeTensor i').indicator 1 μ ≠ 0) : ∃ i ∈ s, μ ∈ g.schemeTensor i := by
  by_contra hNonzero
  push Not at hNonzero
  exact h (indicator_sum_eq_zero g s c hNonzero)

private theorem tieredWeight_eq (g : ExtendedGridPoint) {κ m : ℕ} (i₀ kl logTwoSteps : ℕ) (α : CoordIndex2 κ m) (j : ℕ) (μ : ℝ) :
    tieredWeight g i₀ kl logTwoSteps α j μ = ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps),
      (fun i => if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) i *
        (g.schemeTensor i).indicator 1 μ := rfl

private theorem tier_coeff_le_one {κ m : ℕ} (i₀ i : ℕ) (α : CoordIndex2 κ m) (j : ℕ) :
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
  split_ifs
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · have h5 : (0 : ℝ≥0) < 5 * m := by positivity
      rw [div_le_one h5]
      have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
      exact this.trans (le_mul_of_one_le_left zero_le (by norm_num))
  · exact le_rfl
  · exact zero_le

private theorem tieredWeight_admissible {g : ExtendedGridPoint} {i₀ kl logTwoSteps κ m : ℕ} (hK : i₀ + logTwoSteps ≤ g.K) (α : CoordIndex2 κ m) :
    ZeroEstimates.IsDecreasingProfile m (tieredWeight g i₀ kl logTwoSteps α) ∧ g.IsBandConstant (tieredWeight g i₀ kl logTwoSteps α) ∧ (∀ j μ, tieredWeight g i₀ kl logTwoSteps α j μ ≤ 1) ∧
      (∀ j μ, tieredWeight g i₀ kl logTwoSteps α j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps), μ ∈ g.schemeTensor i) := by
  have hle : ∀ j μ, tieredWeight g i₀ kl logTwoSteps α j μ ≤ 1 := by
    intro j μ
    rw [tieredWeight_eq]
    by_cases h : ∃ i, μ ∈ g.schemeTensor i
    · obtain ⟨i, hi⟩ := h
      rw [indicator_sum_eq_of_mem g _ _ hi]
      by_cases hs : i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps)
      · simp only [hs, ↓reduceIte]
        exact tier_coeff_le_one i₀ i α j
      · simp only [hs, ↓reduceIte]
        exact zero_le
    · push Not at h
      rw [indicator_sum_eq_zero g _ _ fun i _ => h i]
      exact zero_le
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    hle, fun j μ h => ?_⟩
  · unfold tieredWeight
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
  · rw [tieredWeight_eq, tieredWeight_eq]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_left ?_ _
    dsimp only
    split_ifs <;> first | (gcongr; omega) | exact le_rfl | exact zero_le | omega
  · funext μ
    rw [tieredWeight_eq]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : m - (α.2 : ℕ) - j = 0 := by omega
    simp only [h0, Nat.cast_zero, zero_div]
    split_ifs <;> first | omega | simp
  · rw [tieredWeight_eq, tieredWeight_eq, indicator_sum_eq_of_mem g _ _ hμ, indicator_sum_eq_of_mem g _ _ hμ']
  · rw [tieredWeight_eq]
    refine indicator_sum_eq_zero g _ _ fun i hi => hμ i ?_
    rw [Finset.mem_Ico] at hi
    omega
  · rw [tieredWeight_eq] at h
    exact exists_mem_of_indicator_sum_ne g _ _ h

private theorem rowWeight_admissible {g : ExtendedGridPoint} {i₀ kl logTwoSteps m : ℕ} (hK : i₀ + logTwoSteps ≤ g.K) (row : ℕ) :
    ZeroEstimates.IsDecreasingProfile m (iteratedTierProfile g i₀ kl logTwoSteps m m row) ∧ g.IsBandConstant (iteratedTierProfile g i₀ kl logTwoSteps m m row) ∧
      (∀ j μ, iteratedTierProfile g i₀ kl logTwoSteps m m row j μ ≤ 1) ∧
      (∀ j μ, iteratedTierProfile g i₀ kl logTwoSteps m m row j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps), μ ∈ g.schemeTensor i) := by
  obtain ⟨h1, h2, h3⟩ := iteratedTier_admissible (kl := kl) (m := m) hK (n := m) le_rfl m row
  obtain ⟨-, -, hRowSpec⟩ := rowWindow_admissible (kl := kl) hK (n := m) (k := m) (row := row) le_rfl
  refine ⟨h1, h2, fun j μ => (h3 j μ).trans ?_, fun j μ h => ?_⟩
  · rcases hRowSpec j μ with h | h <;> rw [h]
    exact zero_le
  · have hs : rowWindow g i₀ kl logTwoSteps m row j μ ≠ 0 := by
      intro h0
      exact h (le_antisymm ((h3 j μ).trans h0.le) zero_le)
    unfold rowWindow at hs
    obtain ⟨i, hi, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply hNonzero
    split_ifs <;> simp [hμ]

private theorem exists_modulus_chain {T : ℝ} (hT : 100 ≤ T)
    (hBalance6 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {Q : ℕ} (hQPos9 : 0 < Q)
    (hQ : Real.log Q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q' Q₂ : ℕ, 0 < Q' ∧ 0 < Q₂ ∧ (Q : ℝ) * T ^ 10 ≤ Q' ∧ (Q' : ℝ) * T ^ 10 ≤ Q₂ ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q' ∧ Real.log Q' ≤ T ^ (1 / 1000 : ℝ) ∧
      T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
  set E := Real.exp (T ^ (1 / 2000 : ℝ)) with hEDef11
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hOneLeE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hEPos : 0 < E := Real.exp_pos _
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg hOneLeT
  have hQLeE : (Q : ℝ) ≤ E := by
    rw [← Real.exp_log (Nat.cast_pos.mpr hQPos9)]
    exact Real.exp_le_exp.mpr hQ
  have hHundredLeTPowTen : (100 : ℝ) ≤ T ^ 10 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hTPowTwenty : T ^ 20 = T ^ 10 * T ^ 10 := by ring
  have hTPowTwentyOne : T ^ 21 = T ^ 20 * T := by ring
  have hA : 0 ≤ E * T ^ 10 := by positivity
  have hB1 : 1 ≤ E * T ^ 21 := one_le_mul_of_one_le_of_one_le hOneLeE (one_le_pow₀ hOneLeT)
  set Q' := ⌈E * T ^ 10⌉₊ with hFactorsDef
  set Q₂ := ⌊E * T ^ 21⌋₊ with hQTwoDef2
  have hQPrimeLower : E * T ^ 10 ≤ Q' := Nat.le_ceil _
  have hQPrimeUpper : (Q' : ℝ) < E * T ^ 10 + 1 := Nat.ceil_lt_add_one hA
  have hQTwoLower : E * T ^ 21 - 1 < Q₂ := Nat.sub_one_lt_floor _
  have hQTwoUpper : (Q₂ : ℝ) ≤ E * T ^ 21 := Nat.floor_le (by linarith)
  have hQPrimePos3 : (0 : ℝ) < Q' := lt_of_lt_of_le (by positivity) hQPrimeLower
  have hQPrimeMulPowLeQTwo : (Q' : ℝ) * T ^ 10 ≤ Q₂ := by
    have h1 : (Q' : ℝ) * T ^ 10 ≤ (E * T ^ 10 + 1) * T ^ 10 :=
      mul_le_mul_of_nonneg_right hQPrimeUpper.le (by positivity)
    have h2 : T ^ 10 + 1 ≤ T ^ 20 := by nlinarith
    have h3 : T ^ 20 ≤ E * T ^ 20 * (T - 1) := by
      have : 1 ≤ E * (T - 1) := by nlinarith
      nlinarith [pow_pos hTPos 20]
    have h4 : (E * T ^ 10 + 1) * T ^ 10 ≤ E * T ^ 21 - 1 := by
      rw [hTPowTwentyOne]
      nlinarith
    linarith
  have hQTwoPos : (0 : ℝ) < Q₂ := by
    have : (0 : ℝ) < (Q' : ℝ) * T ^ 10 := by positivity
    linarith
  have hQPrimeLe2 : (Q' : ℝ) ≤ Q₂ := by
    have : (Q' : ℝ) ≤ (Q' : ℝ) * T ^ 10 := le_mul_of_one_le_right hQPrimePos3.le (by linarith)
    linarith
  have hLogE : Real.log E = T ^ (1 / 2000 : ℝ) := Real.log_exp _
  have hlo : T ^ (1 / 2000 : ℝ) ≤ Real.log Q' := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 2000 : ℝ) + 10 * Real.log T := by linarith
      _ = Real.log (E * T ^ 10) := by
        rw [Real.log_mul hEPos.ne' (by positivity), hLogE, Real.log_pow]
        push_cast
        ring
      _ ≤ Real.log Q' := Real.log_le_log (by positivity) hQPrimeLower
  have hhi : Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ) := by
    calc Real.log Q₂ ≤ Real.log (E * T ^ 21) := Real.log_le_log hQTwoPos hQTwoUpper
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hEPos.ne' (by positivity), hLogE, Real.log_pow]
        push_cast
        ring
      _ ≤ _ := hBalance6
  have hmono : Real.log Q' ≤ Real.log Q₂ := Real.log_le_log hQPrimePos3 hQPrimeLe2
  exact ⟨Q', Q₂, by exact_mod_cast hQPrimePos3, by exact_mod_cast hQTwoPos,
    (mul_le_mul_of_nonneg_right hQLeE (by positivity)).trans hQPrimeLower, hQPrimeMulPowLeQTwo, hlo, hmono.trans hhi, hlo.trans hmono, hhi⟩

theorem digitShift_le_two_moduli : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {κ m N Q N₁ i₀ kl logTwoSteps : ℕ} [NeZero N]
    [NeZero Q] [NeZero N₁] {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {ξ : StructuralData w (weightedSimplex 𝓔 N)} {δ S Λ e τ : ℝ},
    PrimePowerApproximation.isAdmissible2 sc → m ≤ sc.n → i₀ + logTwoSteps ≤ g.K →
    sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    IsGoodModulus w sc g i₀ kl logTwoSteps m Q →
    (N₁ : ℝ) * sc.T ^ c ≤ Q → Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (ζ₁ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc Q (iteratedTierProfile g i₀ kl logTwoSteps m m α.2))
      (ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc N₁ (tieredWeight g i₀ kl logTwoSteps α)),
    (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ₁ α)) → (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
    Le (residualShiftAct (𝓔 := 𝓔) (N₁ := Q)) ξ (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ₁ α).toStructuralData)) δ →
    TransferCertificate.AsympMonotone ξ S Λ e → 0 ≤ τ → τ ≤ 1 → ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q →
    Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) ξ (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData))
      (2 * δ + 2 * (5 * m * (PrimePowerApproximation.lowDigitSum sc 2 * √((κ * (m + 1) : ℕ) : ℝ))) + e + Λ * hKBound6 τ S) := by
  obtain ⟨c₀, hc₀⟩ := PrimePowerApproximation.exists_le_of_weights_mono
  refine ⟨c₀, ?_⟩
  intro w sc g κ m N Q N₁ i₀ kl logTwoSteps _ _ _ 𝓔 ξ δ S Λ e τ hScaleOk _ hK hBalance6 hsup hNQ hLogQ ζ₁ ζ hζ₁ hζ h₁ hM
    hSmallTermBound hτ₁ hτ
  obtain ⟨Q', Q₂, hQPrimePos, hQTwoPositive, hQQ', hQPrimeLe2, hLo, hMuLower, hLogQTwoLower, hHiLeTTwo⟩ :=
    exists_modulus_chain sc.hundred_le_T hBalance6 (NeZero.pos Q) hLogQ
  have : NeZero Q' := ⟨hQPrimePos.ne'⟩
  have : NeZero Q₂ := ⟨hQTwoPositive.ne'⟩
  have hper : ∀ α : CoordIndex2 κ m, Le (PrimePowerApproximation.addLiftedResidue Q N₁) (ζ₁ α).toStructuralData (ζ α).toStructuralData (PrimePowerApproximation.lowDigitSum sc 2) := by
    intro α
    obtain ⟨hRowDecreasing, hAAux, hRowLeOne, ha4⟩ := rowWeight_admissible (kl := kl) (m := m) hK α.2
    obtain ⟨hb1, hb2, hBBound, hProductEstimate⟩ := tieredWeight_admissible (kl := kl) hK α
    have hSupA := hsup _ hRowDecreasing hAAux hRowLeOne ha4
    have hSupB := hsup _ hb1 hb2 hBBound hProductEstimate
    exact hc₀ (iteratedTier_final_le_tieredWeight α) (hSupA.1 Q' hLo hMuLower).some (hSupB.1 Q' hLo hMuLower).some
      (hSupA.1 Q₂ hLogQTwoLower hHiLeTTwo).some (hζ₁ α) (hζ α) hNQ hQQ' hQPrimeLe2 hHiLeTTwo hMuLower hScaleOk
  have hpi : Le (fun (a : CoordIndex2 κ m → ZMod Q) (d : CoordIndex2 κ m → ZMod N₁) α => PrimePowerApproximation.addLiftedResidue Q N₁ (a α) (d α))
      (StructuralData.stack fun α => (ζ₁ α).toStructuralData) (StructuralData.stack fun α => (ζ α).toStructuralData)
      (Real.sqrt (∑ _α : CoordIndex2 κ m, PrimePowerApproximation.lowDigitSum sc 2 ^ 2)) :=
    TransferCertificate.le_stack (act := fun _ => PrimePowerApproximation.addLiftedResidue Q N₁) hper
  have hch : Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) ξ
      (StructuralData.smul (5 * m : ℝ≥0) (StructuralData.stack fun α => (ζ α).toStructuralData))
      (2 * δ + 2 * (((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : CoordIndex2 κ m, PrimePowerApproximation.lowDigitSum sc 2 ^ 2)) + e +
        Λ * hKBound6 τ S) :=
    TransferCertificate.le_compose_of_mostly_eq (act := fun x d => residualShiftAct (N₁ := Q) x d)
      (mapFn := fun (a : CoordIndex2 κ m → ZMod Q) (d : CoordIndex2 κ m → ZMod N₁) α => PrimePowerApproximation.addLiftedResidue Q N₁ (a α) (d α))
      (combine3 := fun x d => residualShiftAct (N₁ := N₁) x d) h₁ (TransferCertificate.le_smul hpi (5 * m : ℝ≥0)) (fun D => digitShift_bijective (N := N) (𝓔 := 𝓔) D)
      hSmallTermBound hτ₁ (by convert card_wraparound_triples_le (N := N) 𝓔 hτ) hM
  have hCardPlaneNorm : Fintype.card (CoordIndex2 κ m) = κ * (m + 1) := by
    simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
  have hSqrtSumEq : ((5 * m : ℝ≥0) : ℝ) * Real.sqrt (∑ _α : CoordIndex2 κ m, PrimePowerApproximation.lowDigitSum sc 2 ^ 2) =
      5 * m * (PrimePowerApproximation.lowDigitSum sc 2 * √((κ * (m + 1) : ℕ) : ℝ)) := by
    have h0 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 := Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _
    rw [Finset.sum_const, Finset.card_univ, hCardPlaneNorm, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h0]
    push_cast
    ring
  rw [hSqrtSumEq] at hch
  exact hch

end ZetaTheory.BlockIndex3.Supply
