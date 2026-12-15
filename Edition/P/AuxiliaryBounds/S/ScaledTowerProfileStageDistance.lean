/- Reading edition
Locates the support of consecutive scaled tower profile differences in a short window with
controlled ratio, and bounds the stage distance of approximants by the number of
components.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.S.ScaledTowerProfiles
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities
public import P.AuxiliaryBounds.T.TowerProfilesAndReindexing
public import P.AuxiliaryBounds.N.NondegenerateFamiliesAndWeightedSupport

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem exists_window_scaled_tower_profile (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (hK : Real.exp (g.K * g.η) ≤ sc.T) (hn : (sc.n : ℝ) ≤ sc.T)
    (P : Nat.Primes) (S : RectangleRepresentation g) (hi : ℝ) (hS : S.ImportedBelow hi) (hf : ∀ i, S.f i ≤ sc.n) (s : ℝ)
    (hs : s = 0 ∨ g.β / sc.T ≤ s ∧ s ≤ g.β * sc.T) :
    ∃ lo hi' : ℝ, g.β ≤ lo ∧ lo ≤ hi' ∧ hi' ≤ g.β * sc.T ^ 2 ∧ hi' / lo ≤ P * (1 - 1 / sc.T) ∧
      ∀ m μ, ((scaledTowerProfile g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          scaledTowerProfile g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
        (lo ≤ μ ∧ μ ≤ hi') ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((scaledTowerProfile g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          scaledTowerProfile g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((scaledTowerProfile g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          scaledTowerProfile g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
  have hβ := g.beta_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hBetaTPos2 : 0 < g.β * sc.T := by positivity
  have hs0 : 0 ≤ s := by
    rcases hs with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have hP2 : (2 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.two_le
  have key : ∀ m μ, ((scaledTowerProfile g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
      scaledTowerProfile g S hi s P (g.β * sc.T) 1 m μ) ≠ 0 →
      max g.β (3 * hi / (P : ℕ)) < μ ∧ μ ≤ min hi (g.β * sc.T) ∧
        g.β / sc.T ^ 2 ≤ g.β * sc.T * ((scaledTowerProfile g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          scaledTowerProfile g S hi s P (g.β * sc.T) 1 m μ) ∧
        g.β * sc.T * ((scaledTowerProfile g S hi s P (g.β * sc.T) 0 m μ : ℝ) -
          scaledTowerProfile g S hi s P (g.β * sc.T) 1 m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.windowBand i
    · obtain ⟨i, hIndexLe, hMu⟩ := hμ
      rw [TowerProfiles.scaledTowerProfile_of_mem g S hi s P _ 0 hIndexLe hMu, TowerProfiles.scaledTowerProfile_of_mem g S hi s P _ 1 hIndexLe hMu]
        at hd ⊢
      unfold truncatedCellScale at hd ⊢
      by_cases hc : S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / ((P : ℕ) : ℝ) ≤ g.β * Real.exp (i * g.η)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hd ⊢
        set st := min (g.β * Real.exp (i * g.η)) (s / S.f i) with hst
        have he : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.eta_pos.le))
        have hStNonneg : 0 ≤ st := le_min (by positivity) (div_nonneg hs0 (Nat.cast_nonneg _))
        have hmf : m < S.f i := by
          by_contra hm
          have h0 : S.f i - (m + 0) = 0 := by omega
          have h1 : S.f i - (m + 1) = 0 := by omega
          rw [h0, h1] at hd
          simp at hd
        have hcast : ((S.f i - (m + 0) : ℕ) : ℝ) = ((S.f i - (m + 1) : ℕ) : ℝ) + 1 := by
          have : S.f i - (m + 0) = S.f i - (m + 1) + 1 := by omega
          rw [this]; push_cast; ring
        have hd' : g.β * sc.T * (((((S.f i - (m + 0) : ℕ) : ℝ) * st / (g.β * sc.T)).toNNReal : ℝ) -
            ((((S.f i - (m + 1) : ℕ) : ℝ) * st / (g.β * sc.T)).toNNReal : ℝ)) = st := by
          rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), hcast]
          field_simp
          ring
        rw [hd']
        have hμ1 : g.β * Real.exp (i * g.η) < μ := hMu.1
        have hMuLeBetaExp : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hMu.2
        have hStNeZero : st ≠ 0 := by
          intro h0
          apply hd
          rcases mul_eq_zero.1 (hd'.trans h0) with h3 | h3
          · exact absurd h3 hBetaTPos2.ne'
          · exact h3
        have hBetaExpLeBetaT : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T := by
          have e1 := TowerProfiles.beta_exp_mono g (show i + 1 ≤ g.K by omega)
          rw [Nat.cast_succ] at e1
          have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
          linarith
        refine ⟨max_lt (by linarith) (by linarith [hc.2.2]), le_min (hMuLeBetaExp.trans (hS i hIndexLe hc.1 hc.2.1))
          (hMuLeBetaExp.trans hBetaExpLeBetaT), ?_, (min_le_left _ _).trans hμ1.le⟩
        rcases hs with h | h
        · exfalso
          apply hStNeZero
          rw [hst, h, zero_div]
          exact min_eq_right (by positivity)
        · have hf1 : (1 : ℝ) ≤ S.f i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc.2.1
          have hFiLeT : (S.f i : ℝ) ≤ sc.T := (by exact_mod_cast hf i : (S.f i : ℝ) ≤ sc.n).trans hn
          refine le_min ?_ ?_
          · calc g.β / sc.T ^ 2 ≤ g.β := div_le_self hβ.le (by nlinarith)
              _ ≤ _ := he
          · calc g.β / sc.T ^ 2 = g.β / sc.T / sc.T := by ring
              _ ≤ s / sc.T := div_le_div_of_nonneg_right h.1 hTPos.le
              _ ≤ s / S.f i := div_le_div_of_nonneg_left hs0 (by linarith) hFiLeT
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hd
        simp at hd
    · push Not at hμ
      simp [TowerProfiles.scaledTowerProfile_of_not_mem g S hi s P _ _ hμ] at hd
  by_cases hc : max g.β (3 * hi / (P : ℕ)) ≤ min hi (g.β * sc.T)
  · refine ⟨max g.β (3 * hi / (P : ℕ)), min hi (g.β * sc.T), le_max_left _ _, hc, ?_, ?_, ?_⟩
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le)
    · have hhi : 0 < hi := by
        have := (le_max_left g.β (3 * hi / (P : ℕ))).trans (hc.trans (min_le_left _ _))
        linarith
      have h3 : 0 < 3 * hi / ((P : ℕ) : ℝ) := by positivity
      have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
      calc min hi (g.β * sc.T) / max g.β (3 * hi / (P : ℕ)) ≤ hi / (3 * hi / (P : ℕ)) :=
            div_le_div₀ hhi.le (min_le_left _ _) h3 (le_max_right _ _)
        _ = ((P : ℕ) : ℝ) / 3 := by field_simp
        _ ≤ ((P : ℕ) : ℝ) * (1 - 1 / sc.T) := by nlinarith
    · intro m μ hd
      obtain ⟨h1, h2, h3, h4⟩ := key m μ hd
      exact ⟨⟨h1.le, h2⟩, h3, h4⟩
  · refine ⟨g.β, g.β, le_rfl, le_rfl, ?_, ?_, ?_⟩
    · exact le_mul_of_one_le_right hβ.le (by nlinarith)
    · rw [div_self hβ.ne']
      have hTi : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
      nlinarith
    · intro m μ hd
      obtain ⟨h1, h2, -, -⟩ := key m μ hd
      exact absurd (h1.le.trans h2) hc

section

attribute [-instance] AuxiliaryTheory.EffectiveMixedShimuraModelForm.instNeZeroNatHPowValPrime_p

theorem exists_stage_dist_bound (hS : ProfilePerturbationBound) : ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScalingGridBounds c sc g →
    ∀ (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (2 * Fintype.card σ + 1 : ℝ) ≤ sc.T →
    ∀ (S : σ → RectangleRepresentation g) (hi : σ → ℝ), (∀ α, (S α).ImportedBelow (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (hU2 secondModulus : σ → ℕ) [∀ α, NeZero (hU2 α)] [∀ α, NeZero (secondModulus α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ secondModulus α) → (∀ α, (secondModulus α : ℝ) * sc.T ^ c ≤ hU2 α) →
      (∀ α, 4 * (P : ℝ) * secondModulus α ≤ sc.τ * hU2 α) → ∑ α, (Real.log (hU2 α) + Real.log (secondModulus α)) ≤ sc.T →
    ∀ (U : ∀ α, SampleDomain → ZMod (hU2 α)) (values4 : ∀ α, SampleDomain → ZMod (secondModulus α)), Uniform2 (fun ω α => (U α ω, values4 α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → SampleDomain → ℤ),
      (∀ A α, V A (.inl α) = if α ∈ A then lift2 (fun ω => U α ω - ((P * (values4 α ω).val : ℕ) : ZMod (hU2 α)))
        else lift2 (U α)) → (∀ A α, V A (.inr α) = lift2 (values4 α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : σ ⊕ σ → SampleDomain → ZMod ((P' : ℕ) ^ sc.n), Uniform2 (fun ω k => E k ω) ∧
        ∀ k, prob (fun ω => E k ω ≠ project2 _ (V A k) ω) ≤ sc.τ / 4) →
    ∀ x : Finset σ → w.A.M.F,
      (∀ A, w.IsGoodCombinedPoint sc (fun k : σ ⊕ σ => k.elim
        (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.A.pl P).nu2 ((g.β * sc.T).toNNReal • x ∅))
        ((w.A.pl P).nu2 ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨c, ?_⟩
  intro w sc g hR P hP σ _ _ hσ S hi hSAux hf s hs hU2 secondModulus _ _ hYLoLeQ hSizeEstimate hSizeAux hLogLt U values4 hUY V hVl hVr hE x hx
  have hβ := g.beta_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hBetaTPos : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.n_le_T2
  have hs0 : ∀ β, 0 ≤ s β := by
    intro β
    rcases hs β with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have hSLeBetaT : ∀ β, s β ≤ g.β * sc.T := by
    intro β
    rcases hs β with h | h
    · rw [h]; positivity
    · exact h.2
  have hb : ∀ k : σ ⊕ σ, IsDecreasingProfile sc.n ((fun k : σ ⊕ σ => k.elim
      (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      g.IsBandConstant ((fun k : σ ⊕ σ => k.elim
      (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k) ∧
      ∀ m μ, (fun k : σ ⊕ σ => k.elim
      (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * sc.T) 0)
      (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * sc.T) 1)) k m μ ≤ 1 := by
    rintro (β | β)
    · exact scaledTowerProfile_props sc.n g P (S β) (hi β) (hf β) (hs0 β) (hSLeBetaT β) 0
    · exact scaledTowerProfile_props sc.n g P (S β) (hi β) (hf β) (hs0 β) (hSLeBetaT β) 1
  have hModuliNeZero : ∀ k : σ ⊕ σ, NeZero (TowerProfiles.sumModuli hU2 secondModulus k) := by
    rintro (β | β) <;> simp only [TowerProfiles.sumModuli, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have hLogModuliLeT : ∀ k : σ ⊕ σ, Real.log (TowerProfiles.sumModuli hU2 secondModulus k) ≤ sc.T := by
    have hnn : ∀ β, 0 ≤ Real.log (hU2 β) + Real.log (secondModulus β) := fun β =>
      add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    rintro (β | β)
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [TowerProfiles.sumModuli, Sum.elim_inl]
      linarith [Real.log_natCast_nonneg (secondModulus β)]
    · have h1 := Finset.single_le_sum (fun β _ => hnn β) (Finset.mem_univ β)
      simp only [TowerProfiles.sumModuli, Sum.elim_inr]
      linarith [Real.log_natCast_nonneg (hU2 β)]
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (TowerProfiles.sumModuli hU2 secondModulus k : ℝ) ∧
      (TowerProfiles.sumModuli hU2 secondModulus k : ℝ) ≤ Real.exp sc.T := by
    intro k
    have hpos : (0 : ℝ) < TowerProfiles.sumModuli hU2 secondModulus k := by
      have := (hModuliNeZero k).out
      exact_mod_cast Nat.pos_of_ne_zero this
    refine ⟨?_, ?_⟩
    · rcases k with β | β
      · have h1 := hYLoLeQ β
        have h2 := hSizeEstimate β
        have h3 : (secondModulus β : ℝ) ≤ secondModulus β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT)
        simp only [TowerProfiles.sumModuli, Sum.elim_inl]
        linarith
      · simpa only [TowerProfiles.sumModuli, Sum.elim_inr] using hYLoLeQ β
    · calc (TowerProfiles.sumModuli hU2 secondModulus k : ℝ) = Real.exp (Real.log (TowerProfiles.sumModuli hU2 secondModulus k)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (hLogModuliLeT k)
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ), V A k = lift2 (TowerProfiles.combinedFamily2 P A U values4 k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases hMemA8 : β ∈ A
      · simp only [TowerProfiles.combinedFamily2, hMemA8, ↓reduceIte]; rfl
      · simp only [TowerProfiles.combinedFamily2, hMemA8, ↓reduceIte]; rfl
    · rw [hVr]; rfl
  have hVInsertEq : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have hNonzero : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, hNonzero]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.A.pl P).nu2 ((g.β * sc.T).toNNReal • x A))
        ((w.A.pl P).nu2 ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α hNotMem
    have hUYNondeg : Uniform2 (pair2 (U α) (values4 α)) := (nondegenerate_family_iff.1 hUY).1 α
    have hUNondeg : Uniform2 (U α) := Locality.nondegenerate_fst_of_pair hUYNondeg
    obtain ⟨lo, hi', hlo, hLoSpec, hhi, hHiSpec, hdiff⟩ :=
      exists_window_scaled_tower_profile sc g hK hn P (S α) (hi α) (hSAux α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) : ℝ) ≤ sc.T := by
      rw [Fintype.card_congr (TowerProfiles.optionSumEquiv3 α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      linarith
    have hFiberInj : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, values4 j ω)) = (fun j : {β // β ≠ α} => (U j ω', values4 j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ values4 j ω = values4 j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have hCardZModLeExpT : (Fintype.card (ZMod (secondModulus α)) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]; exact (hQb (.inr α)).2
    have hCardOtherPairsLeExpT : (Fintype.card (∀ j : {β // β ≠ α}, ZMod (hU2 j) × ZMod (secondModulus j)) : ℝ) ≤ Real.exp sc.T := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_prod, ZMod.card]
      push_cast
      have hpos : ∀ j : {β // β ≠ α}, (0 : ℝ) < (hU2 j : ℝ) * secondModulus j := fun j => by
        have h1 : (0 : ℝ) < hU2 j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have h2 : (0 : ℝ) < secondModulus j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        positivity
      have heq : ∏ j : {β // β ≠ α}, ((hU2 j : ℝ) * secondModulus j) =
          Real.exp (∑ j : {β // β ≠ α}, (Real.log (hU2 j) + Real.log (secondModulus j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : (hU2 j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        have h2 : (secondModulus j : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
        rw [← Real.log_mul h1 h2, Real.exp_log (hpos j)]
      rw [heq]
      refine Real.exp_le_exp.2 (le_trans ?_ hLogLt)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => Real.log (hU2 β) + Real.log (secondModulus β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    have hTripleNondeg : Uniform2 (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, values4 j ω)), values4 α ω)) :=
      Locality.nondegenerate_comp_equiv hUY ((Equiv.piSplitAt α fun β => ZMod (hU2 β) × ZMod (secondModulus β)).trans
        { toFun := fun p => (p.1.1, p.2, p.1.2), invFun := fun q => ((q.1, q.2.2), q.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, Uniform2 (TowerProfiles.combinedFamily2 P A U values4 k) := by
      rintro (β | β)
      · have hp : Uniform2 (pair2 (U β) (values4 β)) := (nondegenerate_family_iff.1 hUY).1 β
        by_cases hMemA8 : β ∈ A
        · simp only [TowerProfiles.combinedFamily2, hMemA8, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := nondegenerate_pair_iff.1 hp
          exact (Indep.shearMatrix hX hXY fun y => Equiv.subRight ((P * y.val : ℕ) : ZMod (hU2 β))).1
        · simp only [TowerProfiles.combinedFamily2, hMemA8, ↓reduceIte]
          exact Locality.nondegenerate_fst_of_pair hp
      · exact Locality.nondegenerate_snd_of_pair ((nondegenerate_family_iff.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        determinedBy (TowerProfiles.combinedFamily2 P A U values4 (TowerProfiles.optionSumEquiv3 α (some (.inl b)))) (fun ω j => (U j ω, values4 j ω) : SampleDomain → ∀ j : {β // β ≠ α}, _) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have hNonzero : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := hFiberInj ω ω' h ⟨β, hNonzero⟩
        show TowerProfiles.combinedFamily2 P A U values4 (.inl β) ω = TowerProfiles.combinedFamily2 P A U values4 (.inl β) ω'
        by_cases hMemA8 : β ∈ A
        · simp only [TowerProfiles.combinedFamily2, hMemA8, ↓reduceIte]; rw [e1, e2]
        · simp only [TowerProfiles.combinedFamily2, hMemA8, ↓reduceIte]; exact e1
      · have hNonzero : β ≠ α := fun e => h2 (by rw [e])
        exact (hFiberInj ω ω' h ⟨β, hNonzero⟩).2
    have hExistsReindexedFamily : ∀ P' ∈ sc.ω.S, ∃ E : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit → SampleDomain → ZMod ((P' : ℕ) ^ sc.n),
        Uniform2 (fun ω β => E β ω) ∧
        ∀ β, prob (fun ω => E β ω ≠ project2 _ (lift2 (TowerProfiles.combinedFamily2 P A U values4 (TowerProfiles.optionSumEquiv3 α (some β)))) ω) ≤ sc.τ / 4 := by
      intro P' hP'
      obtain ⟨E, hENondeg, hESpec⟩ := hE A P' hP'
      refine ⟨fun β => E (TowerProfiles.optionSumEquiv3 α (some β)), Uniform2.reindex3 hENondeg ?_, fun β => ?_⟩
      · intro β β' h
        exact Option.some_injective _ ((TowerProfiles.optionSumEquiv3 α).injective h)
      · rw [← hVc]; exact hESpec _
    have hx0 := TowerProfiles.isGoodCombinedPoint_reindex w sc (TowerProfiles.optionSumEquiv3 α) (fun k => (hb k).1) (hx A)
    have hx1 := TowerProfiles.isGoodCombinedPoint_reindex w sc (TowerProfiles.optionSumEquiv3 α) (fun k => (hb k).1) (hx (insert α A))
    have hV0 : V A (.inl α) = lift2 (U α) := by rw [hVl]; simp only [hNotMem, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) =
        lift2 (fun ω => U α ω - ((P * (values4 α ω).val : ℕ) : ZMod (hU2 α))) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have hVInlLocal : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp hUNondeg.1 (fun z : ZMod (hU2 α) => ((z.val : ℕ) : ℤ))
    have hLocAfter : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp hUYNondeg.1
        (fun z : ZMod (hU2 α) × ZMod (secondModulus α) => (((z.1 - ((P * z.2.val : ℕ) : ZMod (hU2 α))).val : ℕ) : ℤ))
    have hp0 : prob (fun ω => V A (.inl α) ω ≠ lift2 (U α) ω + (0 : ℤ) * lift2 (values4 α) ω) ≤ sc.τ / 4 := by
      have : prob (fun ω => V A (.inl α) ω ≠ lift2 (U α) ω + (0 : ℤ) * lift2 (values4 α) ω) = 0 := by
        simp [hV0, prob]
      rw [this]; linarith [sc.eps_pos]
    have hp1 : prob (fun ω => V (insert α A) (.inl α) ω ≠ lift2 (U α) ω + (-((P : ℕ) : ℤ)) * lift2 (values4 α) ω) ≤
        sc.τ / 4 := by
      rw [hV1]; exact TowerProfiles.lift_sub_mul_error_le hUYNondeg P (hSizeAux α)
    have hZeroCongNegP : (0 : ℤ) ≡ -((P : ℕ) : ℤ) [ZMOD ((P : ℕ) : ℤ)] :=
      (Int.modEq_iff_dvd.2 (by simp))
    have hu0 : Real.log (1 + ((|(0 : ℤ)| : ℤ) : ℝ)) ≤ sc.T := by simp; linarith
    have hu1 : Real.log (1 + ((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) ≤ sc.T := by
      have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (((|(-((P : ℕ) : ℤ))| : ℤ) : ℝ)) = ((P : ℕ) : ℝ) := by
        rw [abs_neg, Nat.abs_cast]; push_cast; rfl
      rw [this]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((P : ℕ) : ℝ) by linarith)
      linarith
    have hVReindexEq : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V A (TowerProfiles.optionSumEquiv3 α o)) =
        fun o => o.elim (V A (.inl α)) fun β => lift2 (TowerProfiles.combinedFamily2 P A U values4 (TowerProfiles.optionSumEquiv3 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have hVInsertReindexEq : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) => V (insert α A) (TowerProfiles.optionSumEquiv3 α o)) =
        fun o => o.elim (V (insert α A) (.inl α)) fun β => lift2 (TowerProfiles.combinedFamily2 P A U values4 (TowerProfiles.optionSumEquiv3 α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, hVInsertEq A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [TowerProfiles.optionSumEquiv3]
    rw [hVReindexEq] at hx0
    rw [hVInsertReindexEq] at hx1
    have : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit, NeZero (TowerProfiles.sumModuli hU2 secondModulus (TowerProfiles.optionSumEquiv3 α (some β))) :=
      fun β => hModuliNeZero _
    exact hc w sc g hR P hP {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit () hcard
      (fun o => (fun k : σ ⊕ σ => k.elim
        (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * sc.T) 0)
        (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * sc.T) 1)) (TowerProfiles.optionSumEquiv3 α o))
      (fun o => (hb _).1) (fun o => (hb _).2.1) (fun o => (hb _).2.2) (g.β * sc.T) lo hi'
      (le_mul_of_one_le_right hβ.le hOneLeT) (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le) hlo hLoSpec hhi hHiSpec
      (fun m μ => TowerProfiles.scaledTowerProfile_interlace g (S α) (hi α) (s α) P (hs0 α) hBetaTPos m μ) hdiff
      (hU2 α) (∀ j : {β // β ≠ α}, ZMod (hU2 j) × ZMod (secondModulus j)) (ZMod (secondModulus α)) (U α)
      (fun ω j => (U j ω, values4 j ω)) (values4 α) hCardOtherPairsLeExpT hCardZModLeExpT hTripleNondeg
      (fun β => TowerProfiles.sumModuli hU2 secondModulus (TowerProfiles.optionSumEquiv3 α (some β))) (fun β => TowerProfiles.combinedFamily2 P A U values4 (TowerProfiles.optionSumEquiv3 α (some β)))
      (fun β => hUc _) hF₀ (fun _ => Locality.factors_through_self _)
      (fun β => hQb _) hExistsReindexedFamily (hSizeEstimate α) (hQb (.inl α)).2 0 (-((P : ℕ) : ℤ)) hZeroCongNegP hu0 hu1
      (V A (.inl α)) (V (insert α A) (.inl α)) hVInlLocal hLocAfter hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.A.pl P).nu2 ((g.β * sc.T).toNNReal • x ∅))
      ((w.A.pl P).nu2 ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.A.pl P).nu2 ((g.β * sc.T).toNNReal • x ∅)) ((w.A.pl P).nu2 ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.A.pl P).nu2 ((g.β * sc.T).toNNReal • x A))
              ((w.A.pl P).nu2 ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end

end ZeroEstimates
