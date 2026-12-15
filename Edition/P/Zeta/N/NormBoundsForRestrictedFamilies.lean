/- Reading edition
Proves a modular subtraction identity, an elementary square-root bound, and an energy
bound on stacked approximant norms. Combines these into a norm bound for restricted
families in terms of energies and error terms.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.N.NormAndRestrictionBasics

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.WideExpansionSupport

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem sub_digit_eq_add_sub {q modulus9 q' : ℕ} [NeZero q] [NeZero modulus9] [NeZero q'] (hQPrimeLe3 : q' ≤ modulus9) (a : ZMod q)
    (x : ZMod q') (d : ZMod modulus9) (hxd : x.val ≤ d.val) :
    a - (((d - ((x.val : ℕ) : ZMod modulus9)).val : ℕ) : ZMod q) = a + ((x.val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q) := by
  have hValLtBound : x.val < modulus9 := lt_of_lt_of_le (ZMod.val_lt x) hQPrimeLe3
  have hWitness : (((x.val : ℕ) : ZMod modulus9)).val = x.val := ZMod.val_natCast_of_lt hValLtBound
  have hle : (((x.val : ℕ) : ZMod modulus9)).val ≤ d.val := by rw [hWitness]; exact hxd
  rw [ZMod.val_sub hle, hWitness, Nat.cast_sub hxd]
  ring

private theorem prob_val_lt_le_of_nondegenerate {modulus9 : ℕ} [NeZero modulus9] (b : ℕ) {E : SampleDomain → ZMod modulus9} (hE : Uniform2 E) :
    prob (fun o => (E o).val < b) ≤ (b : ℝ) / modulus9 := by
  rw [prob_uniform_pred hE (fun d : ZMod modulus9 => d.val < b)]
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hinj : Set.InjOn (fun d : ZMod modulus9 => d.val) (Finset.univ.filter fun d : ZMod modulus9 => d.val < b) :=
    fun x _ y _ h => ZMod.val_injective modulus9 h
  have h := Finset.card_le_card_of_injOn (fun d : ZMod modulus9 => d.val) (t := Finset.range b)
    (fun d hd => by simpa using (Finset.mem_filter.1 hd).2) hinj
  have h' : (Finset.univ.filter fun d : ZMod modulus9 => d.val < b).card ≤ b := by simpa using h
  have h'' := (Nat.cast_le (α := ℝ)).2 h'
  convert h'' using 3
  ext d
  simp

private theorem le_sqrt_add_of_sq_le2 {sc : InfiniteDepthScaling} (hT : isAdmissible2 sc) {G n x : ℝ} (hn : 0 ≤ n)
    (hx : x ^ 2 ≤ G + n * (1 / sc.T)) : x ≤ √G + thirdOrderTolerance sc / 2 * √n := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hc0 : 0 ≤ thirdOrderTolerance sc := by
    unfold thirdOrderTolerance lowDigitSum
    exact Real.rpow_nonneg hTPos4.le _
  have hSqEq : thirdOrderTolerance sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold thirdOrderTolerance lowDigitSum
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
  have hFifthRootLower : (84 : ℝ) ≤ sc.T ^ (1 / 5 : ℝ) := by
    have h5 : (84 : ℝ) ^ (5 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (10 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 5 : ℝ) ≤ sc.T ^ (25 / 27 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ (-1 : ℝ) * sc.T ^ (25 / 27 : ℝ) := by
    rw [← Real.rpow_add hTPos4]; norm_num
  have hinv : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have hInvPowNonneg : 0 ≤ sc.T ^ (-1 : ℝ) := Real.rpow_nonneg hTPos4.le _
  have hInvTLeHalfSq : 1 / sc.T ≤ (thirdOrderTolerance sc / 2) ^ 2 := by
    rw [div_pow, hSqEq, hsplit, hinv]
    have h := mul_le_mul_of_nonneg_left (hFifthRootLower.trans hb) hInvPowNonneg
    linarith
  set c := thirdOrderTolerance sc / 2 with hc
  have hCNonneg : 0 ≤ c := by rw [hc]; positivity
  have hsn := Real.sq_sqrt hn
  have hSqrtNonneg3 := Real.sqrt_nonneg n
  have hSqrtGNonneg := Real.sqrt_nonneg G
  have hGLeSqrtSq : G ≤ √G ^ 2 := by
    rcases le_or_gt 0 G with hGSign | hGSign
    · rw [Real.sq_sqrt hGSign]
    · rw [Real.sqrt_eq_zero_of_nonpos hGSign.le]; nlinarith
  have h1 : n * (1 / sc.T) ≤ n * c ^ 2 := mul_le_mul_of_nonneg_left hInvTLeHalfSq hn
  have h2 : 0 ≤ √G * (c * √n) := mul_nonneg hSqrtGNonneg (mul_nonneg hCNonneg hSqrtNonneg3)
  have hSqrtSumSq : (√G + c * √n) ^ 2 = √G ^ 2 + 2 * (√G * (c * √n)) + c ^ 2 * √n ^ 2 := by ring
  have hXSqLeSqrtSumSq : x ^ 2 ≤ (√G + c * √n) ^ 2 := by
    rw [hSqrtSumSq, hsn]
    nlinarith
  exact abs_le_of_sq_le_sq' hXSqLeSqrtSumSq (by positivity) |>.2

private theorem norm_sq_stack_le_energy {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {modulus9 : σ → ℕ} [∀ α, NeZero (modulus9 α)]
    {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, CellStableFamily w sc (modulus9 α) (p' α)} (hζ : ∀ α, CellApproximationBounds (ζ α))
    {E : SampleDomain → ∀ α, ZMod (modulus9 α)} (hE : Uniform2 E) :
    norm2 ((StructuralData.stack fun α => (ζ α).toStructuralData).Y E) ^ 2 ≤
      ∑ α, crossEnergy sc.n (p' α) (p' α) + Fintype.card σ * (1 / sc.T) := by
  have hDs := (nondegenerate_family_iff (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ stabilizerSlice w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).toStructuralData.fix _ (hDs.1 α), (ζ α).toStructuralData.mean _ (hDs.1 α)⟩
  have hZ2 : norm2 ((StructuralData.stack fun α => (ζ α).toStructuralData).Y E) ^ 2 = ∑ α, norm2 ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← inner_self]
    simp only [← inner_self]
    exact IndependentSums.gram_boxSum_of_indep hDs.2 mZ mZ
  have hYNormSqBound : ∀ α, norm2 ((ζ α).Y fun o => E o α) ^ 2 ≤ crossEnergy sc.n (p' α) (p' α) + 1 / sc.T := fun α => by
    have h := (hζ α).norm_sq_eq_weighted_step_sum _ (hDs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  rw [hZ2]
  refine (Finset.sum_le_sum fun α _ => hYNormSqBound α).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem norm_restrict_le_sqrt_energy (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {scaledRoot : ℝ} (hOneLeLevel : 1 ≤ scaledRoot)
    (hNormLe19 : scaledRoot ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] {p' : σ → ℕ → ℝ → ℝ≥0} {δ' S Λ e₀ : ℝ}
    (hFamilyBound3 : ∀ α, crossEnergy sc.n (p' α) (p' α) ≤ scaledRoot ^ 2)
    (hQPrimeLe3 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (hDTpowLeQ : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (v : StructuralData w (∀ α, ZMod (q α)))
    (hNormYLe3 : ∀ X : SampleDomain → ∀ α, ZMod (q α), Uniform2 X → norm2 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {models : ∀ α, CellStableFamily w sc (D α) (p' α)} (hvBound3 : ∀ α, CellApproximationBounds (models α))
    (hle : Le liftAdd v (StructuralData.stack fun α => (models α).toStructuralData) (δ' * √(Fintype.card σ))) (hLiftComparison : AsympMonotone v S Λ e₀)
    {X : SampleDomain → ∀ α, ZMod (q' α)} (hX : Uniform2 X) :
    norm2 ((restrict2 1 q' v).Y X) ≤ √(∑ α, crossEnergy sc.n (p' α) (p' α)) +
      ((δ' + thirdOrderTolerance sc / 2) * √(Fintype.card σ) + e₀ + Λ * hKBound6 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
  classical
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hT4Ge : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT5
  have hQPrimeLeD : ∀ α, q' α ≤ D α := fun α => by
    have h1 := hQPrimeLe3 α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) hT4Ge
    exact_mod_cast h3.trans h1
  obtain ⟨auxResidues, hResiduesNondegenerate, hDX⟩ := exists_nondegenerate_indep (∀ α, ZMod (D α)) hX.1
  obtain ⟨A₁, hA₁, hIndepA⟩ := exists_nondegenerate_indep (∀ α, ZMod (q α)) (Loc.pair2 hX.1 hResiduesNondegenerate.1)
  have hXAPairNondegenerate : Uniform2 (pair2 X A₁) :=
    nondegenerate_pair_iff.2 ⟨hX, hA₁, (Indep.mono hIndepA (factors_through_self A₁) (fst_factors_through_pair X auxResidues)).symm⟩
  have hAXResiduesNondegenerate : Uniform2 (pair2 A₁ (pair2 X auxResidues)) := nondegenerate_pair_iff.2 ⟨hA₁, nondegenerate_pair_iff.2 ⟨hX, hResiduesNondegenerate, hDX.symm⟩, hIndepA⟩
  set combinedResidues : SampleDomain → ∀ α, ZMod (q α) := fun o => liftAdd (A₁ o) (X o) with hShiftDef2
  have hShear := Indep.shearMatrix hA₁ hIndepA
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) => Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)))
  have hAa : Uniform2 combinedResidues := hShear.1
  have hIndepShift3 : Indep combinedResidues auxResidues := Indep.mono hShear.2 (factors_through_self _) (snd_factors_through_pair X auxResidues)
  have hPairShiftNondeg : Uniform2 (fun o => (combinedResidues o, auxResidues o)) := nondegenerate_pair_iff.2 ⟨hAa, hResiduesNondegenerate, hIndepShift3⟩
  set F' : w.A.M.F := (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel A₁ with hF'
  set u : w.A.M.F := (restrict2 1 q' v).Y X with huDef
  have hWitness : u = stabilizerProj X (v.Y combinedResidues ⊞₂ F') := by
    show (push (swapLiftModulusFamily 1 q' v)).Y X = _
    rw [push_apply_of_nondegenerate_pair _ X A₁ hXAPairNondegenerate]
    rfl
  have hUFixedPolar : InFixedPolar u := polar_of_firstMoment_eq_zero ((restrict2 1 q' v).mean X hX)
  have huF : Invariant2 X u := (restrict2 1 q' v).fix X hX
  have hcone := stabilizer_fixed_closed_subcone (X := w.A.M.F) X
  have hsq : pairing2 (v.Y combinedResidues ⊞₂ F') u = norm2 u ^ 2 := by
    rw [hWitness]
    exact (inner_proj_cone (IsBoxCone.closed_convex_nonempty hcone.1 hcone.2) hcone.1.smul _).1
  set fStack : w.A.M.F := (StructuralData.stack fun α => (models α).toStructuralData).Y auxResidues with hFDef4
  have hStackFixedPolar : InFixedPolar fStack := polar_of_firstMoment_eq_zero ((StructuralData.stack fun α => (models α).toStructuralData).mean auxResidues hResiduesNondegenerate)
  have hStackFixed : Invariant2 auxResidues fStack := (StructuralData.stack fun α => (models α).toStructuralData).fix auxResidues hResiduesNondegenerate
  have hGramUStackZero : pairing2 u fStack = 0 := gram_eq_zero_of_indep hDX.symm hUFixedPolar huF hStackFixed
  have hUNormSqLeGram : norm2 u ^ 2 ≤ pairing2 u ((v.Y combinedResidues ⊞₂ F') ⊞₂ fStack) := by
    have h := inner_box_left_of_compatible u (v.Y combinedResidues ⊞₂ F') fStack
    rw [hGramUStackZero, inner_comm, hsq] at h
    linarith
  have hIndepD3 : Indep auxResidues (pair2 A₁ X) :=
    ((Indep.box_assoc2 hIndepA hDX.symm).1).symm
  have hFixedY : Invariant2 (pair2 A₁ X) (v.Y combinedResidues) :=
    (v.fix combinedResidues hAa).mono (determined_comp (pair2 A₁ X) fun p => liftAdd p.1 p.2)
  have hFixedF : Invariant2 (pair2 A₁ X) F' :=
    EquivariantPartitions.fixed_smul ((partitionElement_fixedByStabilizer hA₁.1).mono (fst_factors_through_pair A₁ X)) 1
  have hBoxSwap : (v.Y combinedResidues ⊞₂ F') ⊞₂ fStack = (v.Y combinedResidues ⊞₂ fStack) ⊞₂ F' := by
    have h := (dist_box_and_assoc_of_indep hIndepD3 hStackFixedPolar hStackFixed hFixedY hFixedF).2
    rw [box_comm, h, box_comm fStack]
  set act' : (∀ α, ZMod (q α)) → (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) :=
    fun a d α => a α - (((d α).val : ℕ) : ZMod (q α)) with hActBound
  have hle' : Le act' v (StructuralData.stack fun α => (models α).toStructuralData) (δ' * √(Fintype.card σ)) :=
    le_inverse_action hle (fun a d => by funext α; simp [act', liftAdd]) (fun a d => by funext α; simp [act', liftAdd])
  set X₁ : SampleDomain → ∀ α, ZMod (q α) := fun o => act' (combinedResidues o) (auxResidues o) with hX1Def
  have hStackDistBound : dist (v.Y combinedResidues ⊞₂ fStack) (v.Y X₁ ⊞₂ fStack) ≤ δ' * √(Fintype.card σ) := hle'.2 combinedResidues auxResidues hPairShiftNondeg
  have hXOneNondegenerate : Uniform2 X₁ := by
    have h := (Indep.shearMatrix hA₁ hIndepA (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)) - (((p.2 α).val : ℕ) : ZMod (q α)))).1
    have he : X₁ = fun o => (Equiv.addRight fun α => (((X o α).val : ℕ) : ZMod (q α)) -
        (((auxResidues o α).val : ℕ) : ZMod (q α))) (A₁ o) := by
      funext o α
      simp only [X₁, act', combinedResidues, liftAdd, Equiv.coe_addRight, Pi.add_apply]
      ring
    rw [he]
    exact h
  set diffD : SampleDomain → ∀ α, ZMod (D α) := fun o α => auxResidues o α - (((X o α).val : ℕ) : ZMod (D α)) with hDiffDef
  have hShearPairNondegenerate : Uniform2 (pair2 diffD X) :=
    Uniform2.shearMatrix (nondegenerate_pair_iff.2 ⟨hResiduesNondegenerate, hX, hDX⟩) (fun x : ∀ α, ZMod (q' α) =>
      Equiv.subRight fun α => (((x α).val : ℕ) : ZMod (D α)))
  have hXIndepShear : Indep X diffD := (nondegenerate_pair_iff.1 hShearPairNondegenerate).2.2.symm
  have hIndepAXDiff : Indep A₁ (pair2 X diffD) :=
    Indep.mono hIndepA (factors_through_self A₁) (determined_comp (pair2 X auxResidues) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      (p.1, fun α => p.2 α - (((p.1 α).val : ℕ) : ZMod (D α))))
  have hIndepXADiff : Indep X (pair2 A₁ diffD) := (Indep.box_assoc2 hIndepAXDiff hXIndepShear).2
  set X₂ : SampleDomain → ∀ α, ZMod (q α) := fun o => act' (A₁ o) (diffD o) with hX2Def
  have hXTwoNondegenerate : Uniform2 X₂ :=
    (Indep.shearMatrix hA₁ hIndepAXDiff (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.subRight fun α => (((p.2 α).val : ℕ) : ZMod (q α)))).1
  have hCoordNondegenerate : ∀ α, Uniform2 fun o => auxResidues o α := ((nondegenerate_family_iff (E := fun α o => auxResidues o α)).1 hResiduesNondegenerate).1
  have hsub : {o | X₁ o ≠ X₂ o} ⊆ ⋃ α, {o | (auxResidues o α).val < q' α} := by
    intro o ho
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hno
    apply ho
    funext α
    have hxd : (X o α).val ≤ (auxResidues o α).val := ((ZMod.val_lt (X o α)).le).trans (hno α)
    simp only [X₁, X₂, act', combinedResidues, diffD, liftAdd]
    rw [sub_digit_eq_add_sub (hQPrimeLeD α) (A₁ o α) (X o α) (auxResidues o α) hxd]
  have hτ : ∀ α, (q' α : ℝ) / D α ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hD0 : (0 : ℝ) < D α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ hD0, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact hQPrimeLe3 α
  have hpr : prob (fun o => X₁ o ≠ X₂ o) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by
    calc prob (fun o => X₁ o ≠ X₂ o) ≤ pairConsistencyIndicator.real (⋃ α, {o | (auxResidues o α).val < q' α}) :=
          measureReal_mono hsub
      _ ≤ ∑ α, pairConsistencyIndicator.real {o | (auxResidues o α).val < q' α} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _α : σ, (sc.T ^ 4)⁻¹ := Finset.sum_le_sum fun α _ =>
          (prob_val_lt_le_of_nondegenerate (q' α) (hCoordNondegenerate α)).trans (hτ α)
      _ = Fintype.card σ * (sc.T ^ 4)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hσ.trans h4
  have hXOneXTwoEstimate := hLiftComparison X₁ X₂ hXOneNondegenerate hXTwoNondegenerate _ (by positivity) hτ1 hpr
  have hFixedYDiff : Invariant2 (pair2 A₁ diffD) (v.Y X₂) :=
    (v.fix X₂ hXTwoNondegenerate).mono (determined_comp (pair2 A₁ diffD) fun p => act' p.1 p.2)
  have hFixedFDiff : Invariant2 (pair2 A₁ diffD) F' :=
    EquivariantPartitions.fixed_smul ((partitionElement_fixedByStabilizer hA₁.1).mono (fst_factors_through_pair A₁ diffD)) 1
  have hGramUXTwoBoxZero : pairing2 u (v.Y X₂ ⊞₂ F') = 0 := gram_eq_zero_of_indep hIndepXADiff hUFixedPolar huF (EquivariantPartitions.fixed_box hFixedYDiff hFixedFDiff)
  have hBoxDistToXOne : dist ((v.Y combinedResidues ⊞₂ fStack) ⊞₂ F') ((v.Y X₁ ⊞₂ fStack) ⊞₂ F') ≤ δ' * √(Fintype.card σ) := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact hStackDistBound
  have hBoxDistXOneXTwo : dist ((v.Y X₁ ⊞₂ fStack) ⊞₂ F') ((v.Y X₂ ⊞₂ fStack) ⊞₂ F') ≤
      e₀ + Λ * hKBound6 (Fintype.card σ * (sc.T ^ 4)⁻¹) S := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact hXOneXTwoEstimate
  have hDistLeStackNorm : dist ((v.Y X₂ ⊞₂ fStack) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ norm2 fStack := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm, dist_self_box]
  have hdist : dist ((v.Y combinedResidues ⊞₂ fStack) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ δ' * √(Fintype.card σ) +
      (e₀ + Λ * hKBound6 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + norm2 fStack :=
    (dist_triangle _ _ _).trans (add_le_add ((dist_triangle _ _ _).trans (add_le_add hBoxDistToXOne hBoxDistXOneXTwo)) hDistLeStackNorm)
  have hlip := inner_sub_le_norm_mul_dist u ((v.Y combinedResidues ⊞₂ fStack) ⊞₂ F') (v.Y X₂ ⊞₂ F')
  rw [hGramUXTwoBoxZero, sub_zero] at hlip
  rw [hBoxSwap] at hUNormSqLeGram
  have hStackNormBound : norm2 fStack ≤ √(∑ α, crossEnergy sc.n (p' α) (p' α)) + thirdOrderTolerance sc / 2 * √(Fintype.card σ) := by
    exact le_sqrt_add_of_sq_le2 hT (Nat.cast_nonneg _) (norm_sq_stack_le_energy hvBound3 hResiduesNondegenerate)
  set R := δ' * √(Fintype.card σ) + (e₀ + Λ * hKBound6 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + norm2 fStack with hR
  have hRNonneg : 0 ≤ R := dist_nonneg.trans hdist
  have hu0 := normOf_nonneg u
  have hUNormLeR : norm2 u ≤ R := by
    have h2 : norm2 u ^ 2 ≤ norm2 u * R :=
      hUNormSqLeGram.trans (hlip.trans (mul_le_mul_of_nonneg_left hdist hu0))
    nlinarith
  have hfin : R ≤ √(∑ α, crossEnergy sc.n (p' α) (p' α)) +
      ((δ' + thirdOrderTolerance sc / 2) * √(Fintype.card σ) + e₀ + Λ * hKBound6 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
    rw [hR]
    nlinarith [hStackNormBound]
  exact hUNormLeR.trans hfin

end ZetaTheory.PrimePowerApproximation.WideExpansionSupport
