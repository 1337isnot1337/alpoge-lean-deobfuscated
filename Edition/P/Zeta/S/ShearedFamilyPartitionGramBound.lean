/- Reading edition
Uses a dominating grid profile and a two-coordinate cone comparison to bound the Gram
pairing of a sheared family with the original box partition.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.P.PairRestrictionAndBandProfile
public import P.Zeta.B.BandUnionConeGramTransfer
public import P.Zeta.B.BalancedPairProjection
public import P.Zeta.S.SinglePairShearReduction
public import P.Zeta.S.ShiftedCellGramSmallness
public import P.Zeta.U.UnimodularTransformGramBounds
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs
public import P.Zeta.P.PairedFamilyGramDecomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedFamilyPartitionBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

private theorem sheared_pair_gram_le_uniform_sum (w : ZeroEstimates.Setup2) (e : PairDecomposition Unit Empty (Fin 2)) (P : Nat.Primes) (n : ℕ)
    (st : Fin 2 → ℕ → ℝ → ℝ≥0) (s : ℕ → ℝ → ℝ≥0) (hst : ∀ α, IsDecreasingProfile n (st α)) (hs : IsDecreasingProfile n s)
    (hle : ∀ α j μ, st α j μ ≤ s j μ) (u : ℤ) (E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 fun ω α => E α ω) {Γ : Type} (V : SampleDomain → Γ) (hV : Loc V) :
    pairing2 (w.cone2 P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
             w.cone2 P n (st (e.lo ())) (E (e.lo ()))) (partitionValue (w.A.res P) V) ≤
      pairing2 (coneSum Finset.univ fun α => w.cone2 P n s (E α)) (partitionValue (w.A.res P) V) := by
  have hUpNeLo : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset (Fin 2)) = {e.up (), e.lo ()} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with ⟨⟨⟩, i⟩ | y
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact y.elim
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [ZeroEstimates.Setup2.cone2, h7, ↓reduceDIte]
    rw [← AuxiliaryTheory.PrimeCoordinates.Core.pushforward_add, ← ZeroEstimates.Core.shift_finsetBoxSum, ← AuxiliaryTheory.PrimeCoordinates.Core.pushforward_partitionElement (w.core P) hV,
      ((w.core P).gram_norm_pushforward _ _).1, ((w.core P).gram_norm_pushforward _ _).1]
    have key := ZetaTheory.SelectedCoordinatePairs.gram_cone_unimodular_le (w.sys P h7) (n := n) hst hs hle
      (Matrix.transvection (e.up ()) (e.lo ()) u)
      (by rw [Matrix.det_transvection_of_ne _ _ hUpNeLo]; simp) hE hV
    refine le_of_eq_of_le ?_ key
    congr 1
    simp only [ZeroEstimates.Cone.coneSum2]
    rw [huniv, AuxiliaryTheory.PrimeCoordinates.DigitPartitions.finsetBoxSum_pair hUpNeLo]
    congr 2
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at hUpNeLo ⊢
      generalize e.lo () = b at hUpNeLo ⊢
      fin_cases a <;> fin_cases b <;> simp at hUpNeLo ⊢ <;> ring
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at hUpNeLo ⊢
      generalize e.lo () = b at hUpNeLo ⊢
      fin_cases a <;> fin_cases b <;> simp at hUpNeLo ⊢
  · simp only [ZeroEstimates.Setup2.cone2, h7, ↓reduceDIte]
    rw [huniv, AuxiliaryTheory.PrimeCoordinates.DigitPartitions.finsetBoxSum_pair hUpNeLo]

private theorem grid_band_profile_decreasing (g : ExtendedGridPoint) {m n : ℕ} (hm : m ≤ n) (l L : ℕ) :
    IsDecreasingProfile n (TransferPartitionGramBound.bandUnionProfile g m l L) := by
  have hI : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.schemeTensor i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold TransferPartitionGramBound.bandUnionProfile ZeroEstimates.glue2
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold TransferPartitionGramBound.bandUnionProfile ZeroEstimates.glue2
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
    · simp
  · unfold TransferPartitionGramBound.bandUnionProfile ZeroEstimates.glue2
    by_cases h : j + 1 < m
    · simp only [h, (by omega : j < m), ↓reduceIte]
      exact le_rfl
    · simp only [h, ↓reduceIte]
      exact zero_le
  · have hjm : ¬ j < m := by omega
    unfold TransferPartitionGramBound.bandUnionProfile    ZeroEstimates.glue2
    simp [hjm]

private theorem profile_le_grid_band_profile {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Pl Rest σ : Type} [Fintype σ]
    {e : PairDecomposition Pl Rest σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ}
    (hC : LevelInductionData c sc g e st m l L q₀ N Q H) (α : σ) (j : ℕ) (μ : ℝ) :
    st α j μ ≤ TransferPartitionGramBound.bandUnionProfile g m l L j μ := by
  by_cases h0 : st α j μ = 0
  · rw [h0]
    exact zero_le
  obtain ⟨i, hi, hμ⟩ := hC.supp α j μ h0
  have hj : j < m := by
    by_contra hj
    exact h0 (by rw [(hC.toBoundedStep α).2.2.2 j (by omega)]; rfl)
  unfold TransferPartitionGramBound.bandUnionProfile ZeroEstimates.glue2
  have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.schemeTensor i := Set.mem_biUnion (s := (Finset.Ico l (l + L) : Set ℕ)) hi hμ
  simp only [hj, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply]
  exact hC.le_one α j μ

private theorem gram_partition_le_of_band_approximant (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (e : PairDecomposition Unit Empty (Fin 2))
      (st : Fin 2 → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : Fin 2 → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
        pairing2 ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)))
          (partitionValue w.A.toEquivariantModel B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨thresholdK, hK⟩ := TransferPartitionGramBound.gram_partitionElement_le_of_cone hS (c₁ + 1)
  obtain ⟨thresholdReduction, hReduced⟩ := SinglePairShearReduction.exists_threshold_shear_first_moment_bound (c₁ + 4)
  refine ⟨max thresholdK thresholdReduction, ?_⟩
  intro c hc w sc g hR hG e st m l L q₀ N Q _ _ H hC J u hu B' Z hNondegPair11
  have hThresholdKLeC : thresholdK ≤ c := le_trans (le_max_left _ _) hc
  have hcR : thresholdReduction ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeT5 : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT5) hβ
  have hV : Uniform2 fun o => liftAdd (B' o) (Z o) :=
    TransferCertificate.nondegenerate_comp_balanced (shiftAdd_isBalanced (Q := Q) (N := N)) _ hNondegPair11
  have hScaledQLoLeQUp : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.piBound ()
    have h1 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ hTPos4.le (by nlinarith) c
    have hHNonneg : 0 ≤ H := le_trans zero_le_one hC.one_le_height_of_totalRadius_pos
    have hLowerQNonneg : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hHNonneg) hLowerQNonneg
      _ ≤ Q (e.up ()) := h
  have hcard : (Fintype.card (Fin 2) : ℝ) ≤ 2 := by simp
  obtain ⟨-, hReducedBound⟩ := hReduced c hcR e J hC.one_le_height_of_totalRadius_pos hu hScaledQLoLeQUp hR.1.1 _ hV
  have hB' : Uniform2 B' := (nondegenerate_pair_iff.1 hNondegPair11).1
  have hPartitionNormLeT : ∀ P : Nat.Primes, norm2 (partitionValue (w.A.res P) B') ≤ sc.T := by
    intro P
    have hH : AuxiliaryTheory.PrimeCoordinates.H B' ≤ sc.T ^ 2 := by
      rw [entropy_eq_log_card_of_uniform hB', Fintype.card_pi]
      simp only [ZMod.card]
      rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
      calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Fin 2, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogQLe6 α
        _ = 2 * (sc.T / 100) := by simp
        _ ≤ sc.T ^ 2 := by nlinarith
    have h2 := normFromZero_partitionElement_sq (W := w.A.res P) hB'.1
    nlinarith [normOf_nonneg (partitionValue (w.A.res P) B')]
  refine (hK c hThresholdKLeC w sc g hR hG m l L q₀ N Q hC.prime hC.baseLeT hC.parameter_bounds hC.expLeScaledBase hC.depth hC.alphaSizeBound
    hC.alphaProductBound hC.hLogQLe6 hC.alphaBound2 hcard B' Z hNondegPair11 _ ((sc.T ^ (c₁ + 1))⁻¹) (by positivity) ?_).trans ?_
  · refine ZeroEstimates.PrimeWeights2.ForMostGoodPrimes.mono sc.ω hReducedBound ?_ ?_
    · have h4 : (4 : ℝ) ≤ sc.T ^ (c₁ + 4) := le_trans (by linarith) (le_self_pow₀ hOneLeT5 (by omega))
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    · intro P _ hP E hE hpr
      obtain ⟨hd, -⟩ := hP E ⟨hE, hpr⟩
      have hmono := sheared_pair_gram_le_uniform_sum w e P sc.n st (TransferPartitionGramBound.bandUnionProfile g m l L) (fun α => (J α).toBoundedStep)
        (grid_band_profile_decreasing g hC.depth l L) (profile_le_grid_band_profile hC) u E hE B' hB'.1
      set F := partitionValue (w.A.res P) B'
      set y := w.cone2 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
        E (e.lo ()) ω) ⊞₂ w.cone2 P sc.n (st (e.lo ())) (E (e.lo ()))
      set x := w.A.restrictValue P ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y fun o => liftAdd (B' o) (Z o))
      have hlip : pairing2 x F ≤ pairing2 y F + norm2 F * dist x y := by
        have h := abs_inner_sub_le_norm_mul_dist F x y
        rw [inner_comm F x, inner_comm F y] at h
        linarith [(abs_le.1 h).2]
      have hNormDistBound : norm2 F * dist x y ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
        mul_le_mul (hPartitionNormLeT P) hd dist_nonneg hTPos4.le
      have hnum : sc.T * (sc.T ^ (c₁ + 4))⁻¹ ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
        have hp : sc.T ^ (c₁ + 4) = sc.T ^ (c₁ + 1) * sc.T * sc.T ^ 2 := by ring
        have hOneLeTSq : 1 ≤ sc.T ^ 2 := one_le_pow₀ hOneLeT5
        have hA : 0 < sc.T ^ (c₁ + 1) := by positivity
        rw [hp, mul_inv, mul_inv, ← mul_assoc]
        calc sc.T * ((sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹) * (sc.T ^ 2)⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * (sc.T ^ 2)⁻¹ := by
              field_simp
          _ ≤ (sc.T ^ (c₁ + 1))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hOneLeTSq) (inv_nonneg.2 hA.le)
          _ = (sc.T ^ (c₁ + 1))⁻¹ := mul_one _
      linarith
  · have hp : sc.T ^ (c₁ + 1) = sc.T ^ c₁ * sc.T := pow_succ _ _
    have hA : 0 < sc.T ^ c₁ := by positivity
    rw [hp, mul_inv]
    have hTi : sc.T⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ hTPos4]; linarith
    nlinarith [inv_pos.2 hA]

theorem sheared_family_partition_gram_le (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
        pairing2 ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)))
          (partitionValue w.A.toEquivariantModel B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, h₂⟩ := gram_partition_le_of_band_approximant hS (c₁ + 2)
  obtain ⟨c₃, h₃⟩ := ZetaTheory.SelectedCoordinatePairs.gram_shifted_cell_partition_small hS (c₁ + 2)
  refine ⟨max (max c₂ c₃) 10, ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z hNondegPair11
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hTenLeC : 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : 1 ≤ sc.T := by linarith
  have hTPos4 : 0 < sc.T := by linarith
  rw [ZetaTheory.PairedFamilyGramDecomp.gram_decomp_pairs_and_rest e _ u B' Z hNondegPair11]
  have hP : ∀ π : Pl, pairing2 ((shearedFamily TransferPartitionGramBound.singlePairEquiv (fun i => (J (TransferPartitionGramBound.pairCoord3 e π i)).toRationalApproximantFamily.toStructuralData) u).Y
          (fun o => liftAdd (fun i => B' o (TransferPartitionGramBound.pairCoord3 e π i)) (fun i => Z o (TransferPartitionGramBound.pairCoord3 e π i))))
          (partitionValue w.A.toEquivariantModel fun o i => B' o (TransferPartitionGramBound.pairCoord3 e π i)) ≤ (sc.T ^ (c₁ + 2))⁻¹ := fun π =>
    h₂ c hc₂ w sc g hR hG TransferPartitionGramBound.singlePairEquiv (fun i => st (TransferPartitionGramBound.pairCoord3 e π i)) m l L q₀
      (fun i => N (TransferPartitionGramBound.pairCoord3 e π i)) (fun i => Q (TransferPartitionGramBound.pairCoord3 e π i)) H
      (TransferPartitionGramBound.modelParams_restrict_pair e hC π) (fun i => J (TransferPartitionGramBound.pairCoord3 e π i)) u hu _ _
      (TransferPartitionGramBound.nondegenerate_basis_pair e hNondegPair11 π)
  have hI : ∀ i : Rest, pairing2 ((J (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData.Y (fun o => liftAdd (B' o) (Z o) (e (Sum.inr i))))
          (partitionValue w.A.toEquivariantModel fun o => B' o (e (Sum.inr i))) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    set α := e (Sum.inr i) with hα
    have hBZPairNondeg : Uniform2 (pair2 (fun o => B' o α) (fun o => Z o α)) := by
      let φ : (Box Q × Box N) →+ ZMod (Q α) × ZMod (N α) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α).prodMap (Pi.evalAddMonoidHom (fun β => ZMod (N β)) α)
      have hφ : Function.Surjective φ := fun y =>
        ⟨(Pi.single α y.1, Pi.single α y.2), by simp [φ]⟩
      exact TransferCertificate.nondegenerate_comp_balanced (TransferPartitionGramBound.isBalancedMap_of_surjective_hom φ hφ) _ hNondegPair11
    have hNTTenLeQ : (N α : ℝ) * sc.T ^ 10 ≤ Q α := by
      refine le_trans ?_ (hC.alphaProductBound α)
      gcongr
    have hLogQLeHalfT : Real.log (Q α) ≤ sc.T / 2 := by
      have := hC.hLogQLe6 α
      linarith
    have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT5) hR.2.2.2.1
    have hBetaTPowLeG : (g.β * sc.T) ^ c₃ ≤ sc.G :=
      le_trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ hOneLeT5) hc₃) hG
    have hN₃ : (q₀ : ℝ) ^ m * sc.T ^ c₃ ≤ N α :=
      le_trans (by gcongr) (hC.alphaSizeBound α)
    have h := h₃ w sc g (ScaleConditions2.mono hc₃ hR) hBetaTPowLeG q₀ hC.prime hC.baseLeT l L hC.parameter_bounds hC.expLeScaledBase (st α) m
      hC.depth (hC.toBoundedStep α) (hC.le_one α) (hC.tiles α) (hC.supp α) (N α) hN₃ (Q α) hNTTenLeQ hLogQLeHalfT (J α)
      (fun o => B' o α) (fun o => Z o α) hBZPairNondeg
    have hY : (fun o => liftAdd (B' o) (Z o) α) = shift2 (fun o => B' o α) (lift2 fun o => Z o α) := by
      funext o
      simp [liftAdd, shift2, lift2]
    rw [hY]
    exact h
  have hCardDecomp : (Fintype.card Pl : ℝ) * 2 + Fintype.card Rest = Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have hCardSigmaLeT : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hsP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hP π
  have hSumLe := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hI i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsP hSumLe
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e2 : (sc.T ^ (c₁ + 2))⁻¹ = a * sc.T⁻¹ * sc.T⁻¹ := by
    rw [show c₁ + 2 = c₁ + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
  rw [e2] at hsP hSumLe
  have hPl : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
  have hCardRestNonneg : (0 : ℝ) ≤ Fintype.card Rest := Nat.cast_nonneg _
  have hsum : ((Fintype.card Pl : ℝ) + Fintype.card Rest) ≤ sc.T := by linarith
  have hCardScaledInvBound : ((Fintype.card Pl : ℝ) + Fintype.card Rest) * (a * sc.T⁻¹ * sc.T⁻¹) ≤ a * sc.T⁻¹ := by
    calc ((Fintype.card Pl : ℝ) + Fintype.card Rest) * (a * sc.T⁻¹ * sc.T⁻¹)
        ≤ sc.T * (a * sc.T⁻¹ * sc.T⁻¹) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = a * sc.T⁻¹ := by field_simp
  have hTi : a * sc.T⁻¹ ≤ a := by
    have : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeT5
    nlinarith
  nlinarith

end ZetaTheory.IsAdmissibleZeta.ShearedFamilyPartitionBounds
