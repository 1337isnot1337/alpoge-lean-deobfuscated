/- Reading edition
Decomposes partition pairings over independent split coordinates, computes the norm of a
nondegenerate box partition, and establishes numerical estimates for accumulated errors.
-/

module
public import P.Zeta.P.PairedBoxSplittingAndShears
public import P.Zeta.I.IndependentSumGram
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFamilyTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

section Laws

variable {w : ZeroEstimates.Setup2}

theorem dist_finset_box_sum_le_sum_dist12 {κ : Type} [Fintype κ] {Γ : κ → Type} {inputFamily : ∀ k, SampleDomain → Γ k} (hX : mutuallyIndep inputFamily)
    {x x' : κ → w.A.M.F} (hx : ∀ k, Invariant2 (inputFamily k) (x k) ∧ (x k).mean2 = 0)
    (hx' : ∀ k, Invariant2 (inputFamily k) (x' k) ∧ (x' k).mean2 = 0) :
    dist (coneSum Finset.univ x) (coneSum Finset.univ x') ≤ ∑ k, dist (x k) (x' k) := by
  obtain ⟨-, hd, -, -⟩ := indep_sum_with_extra_factor (W := w.A.toEquivariantModel) (Z' := fun _ : SampleDomain => ()) hX
    (FiniteProbability.indep_const_unit (Loc.stack hX.1)) (fun k => tangent_realization_stabilizer_slice w.A (inputFamily k))
    (fun k y hy => ⟨polar_of_firstMoment_eq_zero hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (ImportedChain.fixedByStabilizer_zero (X := w.A.M.F) _)
    (ImportedChain.fixedByStabilizer_zero (X := w.A.M.F) _)
  have h2 : dist (coneSum Finset.univ x) (coneSum Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
    simpa using hd
  have hS : 0 ≤ ∑ k, dist (x k) (x' k) := Finset.sum_nonneg fun k _ => dist_nonneg
  have hsq : ∑ k, dist (x k) (x' k) ^ 2 ≤ (∑ k, dist (x k) (x' k)) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => dist (x j) (x' j)) (fun j _ => dist_nonneg) (Finset.mem_univ k))
      dist_nonneg
  have h0 := dist_nonneg (x := coneSum Finset.univ x) (y := coneSum Finset.univ x')
  nlinarith [sq_nonneg (dist (coneSum Finset.univ x) (coneSum Finset.univ x') - ∑ k, dist (x k) (x' k))]

variable {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ Rest)] (e : PairDecomposition Pl Rest σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)]

theorem gram_boxSum_partition_eq_split_sum (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N) (hNondegPair11 : Uniform2 (pair2 B' Z)) (d : Pl ⊕ Rest → w.A.M.F)
    (hd : ∀ x, Invariant2 (fun o => split e Q (liftAdd (B' o) (Z o)) x) (d x) ∧ (d x).mean2 = 0) :
    pairing2 (coneSum Finset.univ d) (partitionValue w.A.toEquivariantModel B') =
      ∑ x, pairing2 (d x) (partitionValue w.A.toEquivariantModel fun o => split e Q (B' o) x) := by
  set pairMap : ∀ x : Pl ⊕ Rest, SampleDomain → SplitFactor e Q x × SplitFactor e N x :=
    fun x o => (split e Q (B' o) x, split e N (Z o) x) with hWProduct
  have hΦ : Function.Bijective fun V : Box Q × Box N =>
      (Equiv.arrowProdEquivProdArrow _ _ _).symm (Prod.map (split e Q) (split e N) V) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.bijective.comp ((split_bijective e Q).prodMap (split_bijective e N))
  have hShiftNondeg : Uniform2 fun o x => pairMap x o :=
    TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (Equiv.ofBijective _ hΦ)) _ hNondegPair11
  obtain ⟨-, hIndep⟩ := nondegenerate_family_iff.mp hShiftNondeg
  obtain ⟨hBNondeg, -, -⟩ := nondegenerate_pair_iff.mp hNondegPair11
  have hsB : Uniform2 fun o => split e Q (B' o) := nondegenerate_split_family e Q hBNondeg
  obtain ⟨hSplitNondeg, hSplitIndep2⟩ := nondegenerate_family_iff (E := fun x o => split e Q (B' o) x) |>.mp hsB
  have hPartitionEqSplit : partitionValue w.A.toEquivariantModel B' = partitionValue w.A.toEquivariantModel (fun o => split e Q (B' o)) := by
    have hMeasurable : determinedBy (fun o => split e Q (B' o)) B' := fun ω ω' h => by simp only [h]
    have h := dist_sq_partitionElement_of_coarser (W := w.A.toEquivariantModel) hBNondeg.1 hMeasurable
    rw [Uniform2.H hBNondeg, Uniform2.H hsB, Fintype.card_of_bijective (split_bijective e Q), sub_self] at h
    exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  have hSplitPartitionEq : partitionValue w.A.toEquivariantModel (fun o => split e Q (B' o)) =
      coneSum Finset.univ fun x => partitionValue w.A.toEquivariantModel fun o => split e Q (B' o) x :=
    (ZeroEstimates.finset_box_sum_partition_eq_joint w.A hSplitIndep2 (fun x => (hSplitNondeg x).1)).symm
  rw [hPartitionEqSplit, hSplitPartitionEq]
  apply ZetaTheory.PrimePowerApproximation.IndependentSums.gram_boxSum_of_indep hIndep
  · intro x
    refine ⟨ZetaTheory.PrimePowerApproximation.IndependentSums.fixed_by_stabilizer_of_determined_by ?_ (hd x).1, (hd x).2⟩
    intro ω ω' h
    simp only [hWProduct, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    cases x with
    | inl π =>
      simp only [split] at h1 h2 ⊢
      funext i
      have a := congrFun h1 i
      have b := congrFun h2 i
      simp only [liftAdd]
      rw [a, b]
    | inr i =>
      simp only [split] at h1 h2 ⊢
      simp only [liftAdd]
      rw [h1, h2]
  · intro x
    refine ⟨ZetaTheory.PrimePowerApproximation.IndependentSums.fixed_by_stabilizer_of_determined_by ?_ (partitionElement_fixedByStabilizer (hSplitNondeg x).1), TransferCertificate.partitionElement_firstMoment_zero _ (hSplitNondeg x).1⟩
    intro ω ω' h
    exact congrArg Prod.fst h

theorem norm_partition_box_eq_sqrt_log_sum (B : SampleDomain → Box Q) (hB : Uniform2 B) :
    norm2 (partitionValue w.A.toEquivariantModel B) = √(∑ α, Real.log (Q α)) := by
  have h1 := normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) hB.1
  rw [Uniform2.H hB, Fintype.card_pi] at h1
  simp only [ZMod.card] at h1
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α))] at h1
  rw [← h1, Real.sqrt_sq (normOf_nonneg _)]

end Laws

section BoundLemmas

theorem twice_scale_le_nat_div {T G t : ℝ} {R n : ℕ} (hT : 100 ≤ T) (hTLeG : T ≤ G) (ht : 1 ≤ t) (hn : 1 ≤ n)
    (hNLeT3 : (n : ℝ) ≤ T) (hR : t * G ^ 5 + 2 ≤ R) : 2 * (t * G + 2) ≤ ((R / n : ℕ) : ℝ) := by
  have hNPos : 0 < n := hn
  have hlt : R < R / n * n + n := Nat.lt_div_mul_add hNPos
  have hRLt : (R : ℝ) < ((R / n : ℕ) : ℝ) * n + n := by exact_mod_cast hlt
  have hG : 100 ≤ G := le_trans hT hTLeG
  have hNLeG : (n : ℝ) ≤ G := le_trans hNLeT3 hTLeG
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hGNonneg : 0 ≤ G := by linarith
  have hScalarCondition : 0 ≤ t := by linarith
  have hGSqLeGFifth : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hHundredG : 100 * G ≤ G ^ 2 := by nlinarith
  have key : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ R := by
    have h1 : (n : ℝ) * (2 * (t * G + 2) + 1) ≤ G * (2 * (t * G + 2) + 1) :=
      mul_le_mul_of_nonneg_right hNLeG (by positivity)
    have h2 : G * (2 * (t * G + 2) + 1) ≤ t * G ^ 5 := by
      have h3 : G * (2 * (t * G + 2) + 1) = 2 * t * G ^ 2 + 5 * G := by ring
      rw [h3]
      have h4 : 5 * G ≤ 5 * t * G := by nlinarith
      have h5 : t * G ^ 2 * 7 ≤ t * G ^ 5 := by
        have : 7 * G ^ 2 ≤ G ^ 5 := by
          have h6 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
          have h7 : 7 ≤ G ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hG 3]
          rw [h6]; nlinarith [sq_nonneg G]
        nlinarith
      have hTermLe : 5 * t * G ≤ 5 * t * G ^ 2 := by
        have : G ≤ G ^ 2 := by nlinarith
        nlinarith
      nlinarith
    linarith
  by_contra hZeroCase2
  have hcon := not_le.mp hZeroCase2
  have : (R : ℝ) < (2 * (t * G + 2) + 1) * n := by nlinarith
  nlinarith

theorem graded_piece_map_le {T t o nu6 : ℝ} {p i M c c₁ : ℕ} (hT : 100 ≤ T) (ht : 1 ≤ t) (ho : 0 ≤ o)
    (hoLeInvPow : o ≤ 2 * (T ^ c)⁻¹) (hc : c₁ + 10 ≤ c) (hM : M = 2 * p + i) (hMLeT3 : (M : ℝ) ≤ T ^ ((1 : ℝ) / 100))
    (hNuNonneg7 : 0 ≤ nu6) (hPartNormSqLe : nu6 ^ 2 ≤ M * T) :
    i * (T ^ (c₁ + 2))⁻¹ + nu6 * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) ≤
      (T ^ c₁)⁻¹ + 60 * M * nu6 / t := by
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hTPos : 0 < T := by linarith
  have hScalarCondition : 0 < t := by linarith
  have hMLeT2 : (M : ℝ) ≤ T := by
    have h := Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have hPLeM : (p : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i), (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have hiLeM : (i : ℝ) ≤ M := by rw [hM]; push_cast; linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have hMEq : (M : ℝ) = 2 * p + i := by rw [hM]; push_cast; ring
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hINonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hSplitLeT : nu6 ≤ T := by
    have h1 : nu6 ^ 2 ≤ T ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ hNuNonneg7 hTPos.le (by norm_num)).mp h1
  have hsplit : nu6 * ((2 * o + 22 / t) * (p + i) + (p * (4 * o + 4 / t) + i * (2 * o + 22 / t))) =
      nu6 * o * (6 * p + 4 * i) + nu6 / t * (26 * p + 44 * i) := by
    field_simp
    ring
  rw [hsplit]
  have hA : nu6 / t * (26 * p + 44 * i) ≤ 60 * M * nu6 / t := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hScalarCondition, hMEq]
    nlinarith
  set u : ℝ := (T ^ c₁)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have hpow2 : (T ^ (c₁ + 2))⁻¹ = u / T ^ 2 := by
    rw [hu, pow_add, mul_inv, div_eq_mul_inv]
  have hInvTPowLe : (T ^ c)⁻¹ ≤ u / T ^ 10 := by
    have h1 : T ^ (c₁ + 10) ≤ T ^ c := pow_le_pow_right₀ hOneLeT hc
    have h2 : (T ^ c)⁻¹ ≤ (T ^ (c₁ + 10))⁻¹ := inv_anti₀ (by positivity) h1
    rw [pow_add, mul_inv] at h2
    rw [hu, div_eq_mul_inv]
    exact h2
  have hB : (i : ℝ) * (T ^ (c₁ + 2))⁻¹ ≤ u / 100 := by
    rw [hpow2]
    have h1 : (i : ℝ) * (u / T ^ 2) ≤ T * (u / T ^ 2) := mul_le_mul_of_nonneg_right (le_trans hiLeM hMLeT2) (by positivity)
    have h2 : T * (u / T ^ 2) = u / T := by field_simp
    have h3 : u / T ≤ u / 100 := div_le_div_of_nonneg_left hu0.le (by norm_num) hT
    linarith
  have hC : nu6 * o * (6 * p + 4 * i) ≤ u / 100 := by
    have h6 : 6 * (p : ℝ) + 4 * i ≤ 4 * M := by rw [hMEq]; linarith
    have h1 : nu6 * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
      have hOLe : o ≤ 2 * (u / T ^ 10) := le_trans hoLeInvPow (by linarith)
      have hpos : 0 ≤ 6 * (p : ℝ) + 4 * i := by positivity
      calc nu6 * o * (6 * p + 4 * i) ≤ T * (2 * (u / T ^ 10)) * (6 * p + 4 * i) := by
            apply mul_le_mul_of_nonneg_right _ hpos
            exact mul_le_mul hSplitLeT hOLe ho hTPos.le
        _ ≤ T * (2 * (u / T ^ 10)) * (4 * T) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : T * (2 * (u / T ^ 10)) * (4 * T) = 8 * u / T ^ 8 := by field_simp; ring
    have h3 : 8 * u / T ^ 8 ≤ u / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h4 : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
      nlinarith
    linarith
  linarith

end BoundLemmas

end ZetaTheory.GradedFamilyTransfer
