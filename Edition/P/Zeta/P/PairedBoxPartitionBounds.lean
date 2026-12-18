/- Reading edition
Computes the logarithm of a paired box cardinality as a sum of logarithms, compares
the small and large moduli, and bounds partition norms by twice the sum of
`log (Q α)`. Sheared and reweighted paired families get norm bounds in terms of
total self energy, and the paired upper coordinates at shifts zero and one get both
norm bounds and a path approximation. A profile energy bound by cardinality times
depth is also proved. Warnings: `profile_gram_sum_le_card_mul_depth` bounds total
self energy and states no Gram pairing; `threshold_le_half` binds `T ≤ G`, with no
half; the `nondegenerate` names concern `Uniform2` uniformity.
-/

module

public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.P.ProfileEnergyBounds
public import P.Zeta.P.PlaceLogListSums
public import P.Zeta.S.SingleFamilyNormEnergyBound
public import P.Zeta.I.IndependentPairPartition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.PairedBoxPartitionBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.GradedFamilies2

theorem log_card_box_prod_eq_sum {σ : Type} [Fintype σ] [DecidableEq σ] (Q N : σ → ℕ) [∀ α, NeZero (Q α)]
    [∀ α, NeZero (N α)] :
    Real.log (Fintype.card (Box Q × Box N)) = ∑ α, Real.log (Q α) + ∑ α, Real.log (N α) := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [ZMod.card]
  have hQ : ((∏ α, Q α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (Q α))
  have hN : ((∏ α, N α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (N α))
  rw [Nat.cast_mul, Real.log_mul hQ hN, Nat.cast_prod, Nat.cast_prod,
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α)),
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]

theorem log_small_modulus_le_log_large {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ]
    [DecidableEq σ] {e : PairDecomposition Pl Rest σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : LevelInductionData c sc g e st m l L q₀ N Q Hc) (α : σ) :
    Real.log (N α) ≤ Real.log (Q α) := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hNPos : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
  exact Real.log_le_log hNPos (le_trans (le_mul_of_one_le_right hNPos.le (one_le_pow₀ hOneLeT)) (hC.alphaProductBound α))

theorem partition_norm_sq_le_two_sum_log {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest]
    [Fintype σ] [DecidableEq σ] {e : PairDecomposition Pl Rest σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : LevelInductionData c sc g e st m l L q₀ N Q Hc)
    (w : ZeroEstimates.Setup2) {Γ : Type} {B' : SampleDomain → Box Q} {Z : SampleDomain → Box N} (hUniformPair : Uniform2 (pair2 B' Z)) {V : SampleDomain → Γ}
    (hV : determinedBy V (pair2 B' Z)) : norm2 (partitionValue w.A.toEquivariantModel V) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  rw [normFromZero_partitionElement_sq (hUniformPair.1.of_determined hV)]
  refine ((entropy_le_of_measurable hUniformPair.1 hV).trans_eq hUniformPair.H).trans ?_
  rw [log_card_box_prod_eq_sum]
  have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => log_small_modulus_le_log_large hC α
  linarith

theorem shifted_pair_partition_norm_bounds (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
      norm2 ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o))) ^ 2 ≤ totalSelfEnergy sc.n st + (sc.T ^ c₁)⁻¹ ∧
      norm2 ((reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y (pair2 B' Z)) ^ 2 ≤
        2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ ∧
      norm2 (partitionValue w.A.toEquivariantModel (pair2 (shearedUpper e 0 Z) (shearedUpper e 0 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) ∧
      norm2 (partitionValue w.A.toEquivariantModel (pair2 (shearedUpper e 1 Z) (shearedUpper e 1 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  obtain ⟨cF, hF⟩ := ZetaTheory.ShearBlockAnalysis.norm_sq_le_diagonal_energy_add (c₁ + 10)
  refine ⟨cF, ?_⟩
  intro c hc w sc g hR _ Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC J u _ B' Z hUniformPair
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hp : sc.T ^ c₁ * sc.T ≤ sc.T ^ (c₁ + 10) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ hOneLeT (by norm_num)) (by positivity)
  have hδ : (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ sc.T * (sc.T ^ c₁ * sc.T)⁻¹ :=
          mul_le_mul hcard (inv_anti₀ (by positivity) hp) (by positivity) hTPos.le
      _ = (sc.T ^ c₁)⁻¹ := by rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hTPos.ne', mul_one]
  set gradedFamilies : ∀ α, StructuralData w (ZMod (Q α)) := fun α => (J α).toRationalApproximantFamily.toStructuralData with hJSpec3
  set X : SampleDomain → Box Q := fun o => liftAdd (B' o) (Z o) with hXDef
  have hX : Uniform2 X := TransferCertificate.nondegenerate_comp_balanced shiftAdd_isBalanced (pair2 B' Z) hUniformPair
  set Y : SampleDomain → Box Q := fun o => e.shearMatrix u (X o) with hYBound7
  have hY : Uniform2 Y := TransferCertificate.nondegenerate_comp_balanced (e.shear_matrix_balanced u) X hX
  have hU : ∀ α, Uniform2 fun o => Y o α := fun α => (nondegenerate_family_iff.mp hY).1 α
  have hYListEq : (shearedFamily e gradedFamilies u).Y X = ZetaTheory.ShearBlockAnalysis.listBoxSum3 (Finset.univ : Finset σ).toList (fun α => (gradedFamilies α).Y (fun o => Y o α)) := rfl
  have hsq : norm2 ((shearedFamily e gradedFamilies u).Y X) ^ 2 = ∑ α, norm2 ((gradedFamilies α).Y (fun o => Y o α)) ^ 2 := by
    rw [hYListEq, ZetaTheory.ShearBlockAnalysis.normFromZero_sq_placeLogSum_indep hY _ (fun α => (gradedFamilies α).mean _ (hU α)) (fun α => (gradedFamilies α).fix _ (hU α)) _
      (Finset.nodup_toList _), Finset.sum_map_toList]
  have h1 : norm2 ((shearedFamily e gradedFamilies u).Y X) ^ 2 ≤ totalSelfEnergy sc.n st + (sc.T ^ c₁)⁻¹ := by
    rw [hsq]
    calc ∑ α, norm2 ((gradedFamilies α).Y (fun o => Y o α)) ^ 2
        ≤ ∑ α, (crossEnergy sc.n (st α) (st α) + (sc.T ^ (c₁ + 10))⁻¹) :=
          Finset.sum_le_sum fun α _ => hF c hc w sc g hR (J α) _ (hU α)
      _ = totalSelfEnergy sc.n st + Fintype.card σ * (sc.T ^ (c₁ + 10))⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      _ ≤ totalSelfEnergy sc.n st + (sc.T ^ c₁)⁻¹ := by linarith
  have hP : norm2 (partitionValue w.A.toEquivariantModel B') ^ 2 = ∑ α, Real.log (Q α) :=
    ZetaTheory.IsAdmissibleZeta.EnergyBounds.partition_norm_sq_eq_sum_log w B' Z hUniformPair
  have hYPairEq : (reweightedShearedFamily e gradedFamilies u N).Y (pair2 B' Z) =
      (shearedFamily e gradedFamilies u).Y X ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel B' := rfl
  have h2 : norm2 ((reweightedShearedFamily e gradedFamilies u N).Y (pair2 B' Z)) ^ 2 ≤
      2 * totalSelfEnergy sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ := by
    rw [hYPairEq, one_smul]
    have ha := MetricCone.normOf_nonneg ((shearedFamily e gradedFamilies u).Y X)
    have hb := MetricCone.normOf_nonneg (partitionValue w.A.toEquivariantModel B')
    have hle : norm2 ((shearedFamily e gradedFamilies u).Y X ⊞₂ partitionValue w.A.toEquivariantModel B') ≤
        norm2 ((shearedFamily e gradedFamilies u).Y X) + norm2 (partitionValue w.A.toEquivariantModel B') := by
      have h := dist_box_eq_of_compatible ((shearedFamily e gradedFamilies u).Y X) (partitionValue w.A.toEquivariantModel B') 0 0
      rw [box_zero] at h
      exact h
    have hs : norm2 ((shearedFamily e gradedFamilies u).Y X ⊞₂ partitionValue w.A.toEquivariantModel B') ^ 2 ≤
        (norm2 ((shearedFamily e gradedFamilies u).Y X) + norm2 (partitionValue w.A.toEquivariantModel B')) ^ 2 :=
      pow_le_pow_left₀ (MetricCone.normOf_nonneg _) hle 2
    nlinarith [sq_nonneg (norm2 ((shearedFamily e gradedFamilies u).Y X) - norm2 (partitionValue w.A.toEquivariantModel B'))]
  have hShiftedPairDetermined : ∀ v : ℤ, determinedBy (pair2 (shearedUpper e v Z) (shearedUpper e v B')) (pair2 B' Z) := fun v o o' h => by
    have hB : B' o = B' o' := congrArg Prod.fst h
    have hZEq : Z o = Z o' := congrArg Prod.snd h
    show (shearedUpper e v Z o, shearedUpper e v B' o) = (shearedUpper e v Z o', shearedUpper e v B' o')
    unfold shearedUpper
    rw [hB, hZEq]
  exact ⟨h1, h2, partition_norm_sq_le_two_sum_log hC w hUniformPair (hShiftedPairDetermined 0), partition_norm_sq_le_two_sum_log hC w hUniformPair (hShiftedPairDetermined 1)⟩

theorem profile_gram_sum_le_card_mul_depth {σ : Type} [Fintype σ] {n m : ℕ} {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, IsDecreasingProfile m (st α))
    (hle : ∀ α j μ, st α j μ ≤ 1) {lo hi : ℝ} (hlo : 0 < lo) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) : totalSelfEnergy n st ≤ Fintype.card σ * m := by
  have hIntegralLeOne : ∀ α j, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ ≤ 1 := by
    intro α j
    set hi' := max lo hi with hMuLower
    have hLoLeHiMax : lo ≤ hi' := le_max_left _ _
    have hg : Integrable ((Set.Icc lo hi').indicator fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi') =>
        (ne_of_gt (hlo.trans_le hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi').indicator (fun μ : ℝ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (st α j μ).2 (st α j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : st α j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hlo.le.trans hx.1)) μ
            · have hs := hsupp α j μ h
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi' from ⟨hs.1, hs.2.trans (le_max_right _ _)⟩)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have hStLeOne : (st α j μ : ℝ) ≤ 1 := by exact_mod_cast hle α j μ
              have ha0 : (0 : ℝ) ≤ st α j μ := (st α j μ).2
              dsimp only
              rw [div_eq_mul_inv]
              calc (st α j μ : ℝ) * st α j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi' / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_right.2 (show Set.Icc lo hi' ⊆ Set.Ioi 0 from fun x hx => hlo.trans_le hx.1),
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLoLeHiMax,
            integral_inv_of_pos hlo (hlo.trans_le hLoLeHiMax)]
      _ ≤ hi' / lo - 1 := Real.log_le_sub_one_of_pos (div_pos (hlo.trans_le hLoLeHiMax) hlo)
      _ ≤ 1 := by
          have hHiMaxBound : hi' ≤ 19 / 10 * lo := max_le (by linarith) hhi
          have : hi' / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
          linarith
  have hTailIntegralZero : ∀ α j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ = 0 := by
    intro α j hj
    simp [(hst α).2.2.2 j hj]
  have hα : ∀ α, crossEnergy n (st α) (st α) ≤ m := by
    intro α
    unfold crossEnergy
    calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∑ j ∈ Finset.range n, (if j < m then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · exact hIntegralLeOne α j
          · rw [hTailIntegralZero α j (not_lt.1 h)]
      _ = (((Finset.range n).filter (· < m)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ m := by
          have : ((Finset.range n).filter (· < m)) ⊆ Finset.range m := fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2
          exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range m).le
  unfold totalSelfEnergy
  calc ∑ α, crossEnergy n (st α) (st α) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => hα α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem shifted_pair_partition_path_approx :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
    ∀ lam : ℝ≥0,
      lam • partitionValue w.A.toEquivariantModel (shearedUpper e v Z) ⊞₂ lam • partitionValue w.A.toEquivariantModel (shearedUpper e v B') =
          lam • partitionValue w.A.toEquivariantModel (pair2 (shearedUpper e v Z) (shearedUpper e v B')) ∧
        w.PathApproximation (partitionValue w.A.toEquivariantModel (pair2 (shearedUpper e v Z) (shearedUpper e v B'))) (sc.G / 2) (sc.G ^ 20) (sc.G ^ 4)⁻¹ := by
  refine ⟨30, ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC B' Z hUniformPair v _ lam
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hR.2.2.2.1
  have hTPowThirtyLeG : sc.T ^ 30 ≤ sc.G := by
    calc sc.T ^ 30 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT hc
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hOneLeBeta) c
      _ ≤ sc.G := hG
  obtain ⟨-, -, hPairAux⟩ := nondegenerate_pair_iff.1 hUniformPair
  have hgV : determinedBy (shearedUpper e v Z) Z := fun o o' h => by
    show shearedUpper e v Z o = shearedUpper e v Z o'
    unfold shearedUpper
    rw [h]
  have hShiftBDetermined : determinedBy (shearedUpper e v B') B' := fun o o' h => by
    show shearedUpper e v B' o = shearedUpper e v B' o'
    unfold shearedUpper
    rw [h]
  have hShiftZDeterminedByPair : determinedBy (shearedUpper e v Z) (pair2 B' Z) := fun o o' h => hgV o o' (congrArg Prod.snd h)
  have hShiftBDeterminedByPair : determinedBy (shearedUpper e v B') (pair2 B' Z) := fun o o' h => hShiftBDetermined o o' (congrArg Prod.fst h)
  have hind : Indep (shearedUpper e v Z) (shearedUpper e v B') := hPairAux.symm.mono hgV hShiftBDetermined
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hSumLogQBound : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 / 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.hLogQLe6 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ sc.T ^ 2 / 2 := by nlinarith
  have hHPairLeTSq : H (pair2 B' Z) ≤ sc.T ^ 2 := by
    rw [hUniformPair.H, log_card_box_prod_eq_sum]
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => log_small_modulus_le_log_large hC α
    linarith
  have hA := ZetaTheory.IsAdmissibleZeta.WittInputsSetup.partition_pair_add_and_approx w (shearedUpper e v Z) (shearedUpper e v B') (hUniformPair.1.of_determined hShiftZDeterminedByPair)
    (hUniformPair.1.of_determined hShiftBDeterminedByPair) hind hT hTPowThirtyLeG ((entropy_le_of_measurable hUniformPair.1 hShiftZDeterminedByPair).trans hHPairLeTSq) ((entropy_le_of_measurable hUniformPair.1 hShiftBDeterminedByPair).trans hHPairLeTSq) 0
    (by simp only [NNReal.coe_zero]; exact pow_nonneg (by linarith [sc.threshold_le_half]) 3)
  refine ⟨?_, hA.2⟩
  rw [(partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hind).1, smul_box]

end ZetaTheory.IsAdmissibleZeta.PairedBoxPartitionBounds
