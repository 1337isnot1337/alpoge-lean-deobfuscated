/- Reading edition
Proves equivariance, orthogonality, commutativity, and translation-isometry lemmas for
independent fixed elements, then relates shifted core distances to mixed rows and bounds
the coupled quotient-variable approximation error by 1/T.
-/

module
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.E.EquivariantApproxSingleWitness
public import P.ZeroEstimates.I.IndependentPartitionRowMixtures
public import P.ZeroEstimates.S.SplitVariableCongruenceBounds
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.U.UniqueFiltrationFramesByLineExtension
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.Auxiliary.C.ConeMetricMidpointGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.PartitionPath
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace ZetaTheory.Full2

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem eqv_scaled_partition_box_add {K : Type} [Field K] {W : EquivariantModel K} {m : ℕ} [NeZero m] (θ : ℝ≥0)
    {yp : (SampleDomain → σ → ZMod m) → W.M.F} (hy : Eqv yp) :
    Eqv fun E : SampleDomain → σ → ZMod m => coneSum Finset.univ (fun α => θ • partitionValue W fun o => E o α) ⊞₂ yp E := by
  intro g E hE
  simp only
  rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_add, ← EquivariantModel.smul_eq_actOn, ← EquivariantModel.smul_eq_actOn, smul_finset_box_sum,
    hy g E hE]
  congr 1
  refine finsetBoxSum_congr fun α _ => ?_
  rw [smul_comm, smul_partitionElement g (Loc.of_determined hE.1 fun o o' h => by rw [h])]
  rfl

private theorem gram_eq_zero_of_indep_fixed {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Γ Δ : Type} {Z : SampleDomain → Γ}
    {Z' : SampleDomain → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : InFixedPolar N) (hFixed49 : Invariant2 Z N) (hu : Invariant2 Z' u) : pairing2 N u = 0 := by
  have e := DigitPartitionGeometry.gram_box_of_indep h hN hFixed49 (ImportedChain.fixedByStabilizer_zero Z') hu
  rwa [box_zero, gram_zero_left4] at e

private theorem box_add_comm_indep_fixed {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Γ Δ : Type} {Z : SampleDomain → Γ}
    {Z' : SampleDomain → Δ} (h : Indep Z Z') {N a M y : W.M.F} (hN : InFixedPolar N) (hFixed49 : Invariant2 Z N) (ha : Invariant2 Z' a)
    (hM : Invariant2 Z' M) (hy : Invariant2 Z' y) : a ⊞₂ ((M ⊞₂ N) ⊞₂ y) = N ⊞₂ (a ⊞₂ (M ⊞₂ y)) := by
  have hz : Invariant2 Z' (M ⊞₂ y) := TowerApproximation.fixed_box hM hy
  have s1 : (M ⊞₂ N) ⊞₂ y = N ⊞₂ (M ⊞₂ y) := by
    have c1 : pairing2 y (N ⊞₂ M) ≤ pairing2 y N + pairing2 y M := by
      rw [inner_comm y (N ⊞₂ M), DigitPartitionGeometry.gram_box_of_indep h hN hFixed49 hM hy, inner_comm y N,
        gram_eq_zero_of_indep_fixed h hN hFixed49 hy, inner_comm M y]
      linarith
    have c2 : pairing2 N (y ⊞₂ M) ≤ pairing2 N y + pairing2 N M := by
      rw [gram_eq_zero_of_indep_fixed h hN hFixed49 (TowerApproximation.fixed_box hy hM), gram_eq_zero_of_indep_fixed h hN hFixed49 hy,
        gram_eq_zero_of_indep_fixed h hN hFixed49 hM]
      norm_num
    calc (M ⊞₂ N) ⊞₂ y = y ⊞₂ (N ⊞₂ M) := by rw [box_comm, box_comm M N]
      _ = N ⊞₂ (y ⊞₂ M) := Top.box_left_comm_of_gram_le c1     c2
      _ = N ⊞₂ (M ⊞₂ y) := by rw [box_comm y M]
  rw [s1]
  have c1 : pairing2 a (N ⊞₂ (M ⊞₂ y)) ≤ pairing2 a N + pairing2 a (M ⊞₂ y) := by
    rw [inner_comm a (N ⊞₂ _), DigitPartitionGeometry.gram_box_of_indep h hN hFixed49 hz ha, inner_comm a N,
      gram_eq_zero_of_indep_fixed h hN hFixed49 ha, inner_comm (M ⊞₂ y) a]
    linarith
  have c2 : pairing2 N (a ⊞₂ (M ⊞₂ y)) ≤ pairing2 N a + pairing2 N (M ⊞₂ y) := by
    rw [gram_eq_zero_of_indep_fixed h hN hFixed49 (TowerApproximation.fixed_box ha hz), gram_eq_zero_of_indep_fixed h hN hFixed49 ha, gram_eq_zero_of_indep_fixed h hN hFixed49 hz]
    norm_num
  exact Top.box_left_comm_of_gram_le c1 c2

private theorem dist_box_add_left_indep {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Γ Δ : Type} {Z : SampleDomain → Γ}
    {Z' : SampleDomain → Δ} (h : Indep Z Z') {N u v : W.M.F} (hN : InFixedPolar N) (hFixed49 : Invariant2 Z N) (hu : Invariant2 Z' u)
    (hWitness : Invariant2 Z' v) : dist (N ⊞₂ u) (N ⊞₂ v) = dist u v := by
  rw [box_comm N u, box_comm N v]
  refine dist_add_add_of_gram_additive ?_
  rw [gram_eq_zero_of_indep_fixed h hN hFixed49 (TowerApproximation.fixed_box hu hWitness), gram_eq_zero_of_indep_fixed h hN hFixed49 hu, gram_eq_zero_of_indep_fixed h hN hFixed49 hWitness]
  norm_num

private theorem mixRows_const_eq_smul_partition {K : Type} [Field K] (W : EquivariantModel K) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Z : SampleDomain → ∀ α, Γ α} (hDataZ : Uniform2 Z) (θ : ℝ≥0) :
    mixRows W (fun α o => Z o α) (fun _ => θ) = θ • partitionValue W Z := by
  have hI := (nondegenerate_family_iff (E := fun α o => Z o α)).1 hDataZ
  have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
  rw [e1, mix_rows_smul, mix_rows_one_eq_partition_element W hI.2 fun α => (hI.1 α).1]

theorem dist_core_shift_mixRows_eq {K : Type} [Field K] {W : EquivariantModel K} (hExistsElem2 : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (c : Core W)
    {m : ℕ} [NeZero m] {lift12 residue5 : SampleDomain → σ → ZMod m} {T : SampleDomain → ∀ α, Fin (q α / m)}
    (hE : Uniform2 (fun o => (lift12 o, residue5 o))) (hIndep58 : Indep (fun o => (lift12 o, residue5 o)) T) (hNondegYT : Uniform2 (pair2 residue5 T))
    {x y : (SampleDomain → σ → ZMod m) → c.W'.M.F} (hx : Eqv x) (hy : Eqv y) (θ : ℝ≥0) :
    dist (x (fun o => lift12 o + residue5 o) ⊞₂ (coneSum Finset.univ (fun α => θ • partitionValue c.W' fun o => residue5 o α) ⊞₂ y residue5))
        (x lift12 ⊞₂ (coneSum Finset.univ (fun α => θ • partitionValue c.W' fun o => residue5 o α) ⊞₂ y residue5)) =
      dist (c.shiftIncrement (x (fun o => lift12 o + residue5 o)) ⊞₂
          (mixRows W (fun α => pair2 (fun o => residue5 o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.shiftIncrement (y residue5)))
        (c.shiftIncrement (x lift12) ⊞₂ (mixRows W (fun α => pair2 (fun o => residue5 o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.shiftIncrement (y residue5))) := by
  classical
  obtain ⟨hNondegLeft2, hEPow, -⟩ := nondegenerate_pair_iff.1 hE
  obtain ⟨-, hTEq11, hTAux⟩ := nondegenerate_pair_iff.1 hNondegYT
  set Z' : SampleDomain → (σ → ZMod m) × (σ → ZMod m) := fun o => (lift12 o, residue5 o) with hZ'
  have hind : Indep T Z' := hIndep58.symm
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : Uniform2 fun ω α => pair2 (fun o => residue5 o α) (fun o => T o α) ω := Locality.nondegenerate_comp_equiv hNondegYT e
  have hPairIff := (nondegenerate_family_iff (E := fun α => pair2 (fun o => residue5 o α) (fun o => T o α))).1 hP
  have hM : coneSum Finset.univ (fun α => θ • partitionValue c.W' fun o => residue5 o α) = θ • partitionValue c.W' residue5 :=
    mixRows_const_eq_smul_partition c.W' hEPow θ
  have hPairEval : mixRows c.W' (fun α => pair2 (fun o => residue5 o α) (fun o => T o α)) (fun _ => θ) =
      θ • partitionValue c.W' residue5 ⊞₂ θ • partitionValue c.W' T := by
    have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
    rw [e1, mix_rows_smul, mix_rows_one_eq_partition_element c.W' hPairIff.2 fun α => (hPairIff.1 α).1]
    have e2 : partitionValue c.W' (fun ω α => pair2 (fun o => residue5 o α) (fun o => T o α) ω) = partitionValue c.W' (pair2 residue5 T) :=
      partitionElement_eq_of_refines (determined_comp (pair2 residue5 T) fun p α => (p.1 α, p.2 α))
        (determined_comp (fun ω α => pair2 (fun o => residue5 o α) (fun o => T o α) ω) fun f => (fun α => (f α).1, fun α => (f α).2))
    rw [e2, (partitionElement_pair_of_indep hTAux).1, smul_box]
  have hPolarSmul : InFixedPolar (θ • partitionValue c.W' T) := InFixedPolar.smul (polar_partitionElement hTEq11.1) θ
  have hFixed49 : Invariant2 T (θ • partitionValue c.W' T) := TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer hTEq11.1) θ
  have hMf : Invariant2 Z' (θ • partitionValue c.W' residue5) :=
    Invariant2.mono (TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer hEPow.1) θ) (determined_comp Z' Prod.snd)
  have hyf : Invariant2 Z' (y residue5) := Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion hy hEPow) (determined_comp Z' Prod.snd)
  have hx0 : Invariant2 Z' (x lift12) := Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion hx hNondegLeft2) (determined_comp Z' Prod.fst)
  have hx1 : Invariant2 Z' (x fun o => lift12 o + residue5 o) :=
    Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion hx (NondegeneratePair.nondegenerate_pair_add_left hE)) (determined_comp Z' fun p => p.1 + p.2)
  have hLP : ∀ α, Loc (pair2 (fun o => residue5 o α) (fun o => T o α)) := fun α => (hPairIff.1 α).1
  rw [← shift_increment_mix_rows W c hLP, ← c.pushforward_add, ← c.pushforward_add, ← c.pushforward_add, c.isometry_pushforward.dist_eq, hPairEval, hM,
    box_add_comm_indep_fixed hind hPolarSmul hFixed49 hx1 hMf hyf, box_add_comm_indep_fixed hind hPolarSmul hFixed49 hx0 hMf hyf,
    dist_box_add_left_indep hind hPolarSmul hFixed49 (TowerApproximation.fixed_box hx1 (TowerApproximation.fixed_box hMf hyf))
      (TowerApproximation.fixed_box hx0 (TowerApproximation.fixed_box hMf hyf))]

theorem dist_mixRows_coupled_quotient_le {K : Type} [Field K] (W : EquivariantModel K) (hExistsElem2 : ∃ a : K, a ≠ 0 ∧ a ≠ 1) {m : ℕ} [NeZero m]
    {X : SampleDomain → ∀ α, ZMod (q α)} {residue5 : SampleDomain → σ → ZMod m} {T : SampleDomain → ∀ α, Fin (q α / m)} (hX : Uniform2 X)
    (hNondegYT : Uniform2 (pair2 residue5 T))
    (hTripleFamily : mutuallyIndep (fun α => pair2 (fun o => X o α) (pair2 (fun o => residue5 o α) (fun o => T o α))))
    (hc : ∀ α, prob (fun o => lift2 (fun o => X o α) o ≠ lift2 (fun o => residue5 o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (hMLe14 : ∀ α, m ≤ q α) (θ : ℝ≥0) :
    dist (mixRows W (fun α o => X o α) (fun _ => θ)) (mixRows W (fun α => pair2 (fun o => residue5 o α) (fun o => T o α)) (fun _ => θ)) ≤
      θ * ∑ α, 2 * hKBound6 ((m : ℝ) / q α) (Real.log (q α)) := by
  classical
  have hNondegX : ∀ α, Uniform2 fun o => X o α := ((nondegenerate_family_iff (E := fun α o => X o α)).1 hX).1
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : Uniform2 fun ω α => pair2 (fun o => residue5 o α) (fun o => T o α) ω := Locality.nondegenerate_comp_equiv hNondegYT e
  have hPα := ((nondegenerate_family_iff (E := fun α => pair2 (fun o => residue5 o α) (fun o => T o α))).1 hP).1
  have hd : ∀ α, dist (partitionValue W fun o => X o α) (partitionValue W (pair2 (fun o => residue5 o α) (fun o => T o α))) ≤
      2 * hKBound6 ((m : ℝ) / q α) (Real.log (q α)) := by
    intro α
    have hXNondeg : Uniform2 (fun o (_ : Unit) => X o α) :=
      Locality.nondegenerate_comp_equiv (hNondegX α) (Equiv.funUnique Unit (ZMod (q α))).symm
    have hPairNondeg : Uniform2 (pair2 (fun o (_ : Unit) => residue5 o α) (fun o (_ : Unit) => T o α)) :=
      Locality.nondegenerate_comp_equiv (hPα α)
        ((Equiv.funUnique Unit (ZMod m)).symm.prodCongr (Equiv.funUnique Unit (Fin (q α / m))).symm)
    have h1 : ∑ _a : Unit, (m : ℝ) / q α ≤ 1 := by
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact div_le_one_of_le₀ (by exact_mod_cast hMLe14 α) (by positivity)
    have h := ZeroEstimates.Split2.dist_partition_element_pair_le (σ := Unit) (q := fun _ => q α) W hXNondeg (m := m) hPairNondeg (fun _ => hc α) h1
    have e1 : partitionValue W (fun o (_ : Unit) => X o α) = partitionValue W fun o => X o α :=
      partitionElement_eq_of_refines (determined_comp (fun o => X o α) fun a (_ : Unit) => a) (determined_comp (fun o (_ : Unit) => X o α) fun f => f ())
    have e2 : partitionValue W (pair2 (fun o (_ : Unit) => residue5 o α) (fun o (_ : Unit) => T o α)) =
        partitionValue W (pair2 (fun o => residue5 o α) (fun o => T o α)) :=
      partitionElement_eq_of_refines (determined_comp (pair2 (fun o => residue5 o α) (fun o => T o α)) fun p => (fun _ : Unit => p.1, fun _ : Unit => p.2))
        (determined_comp (pair2 (fun o (_ : Unit) => residue5 o α) (fun o (_ : Unit) => T o α)) fun p => (p.1 (), p.2 ()))
    rw [e1, e2] at h
    simpa [Finset.univ_unique, Fintype.card_fun, ZMod.card] using h
  calc dist (mixRows W (fun α o => X o α) (fun _ => θ)) (mixRows W (fun α => pair2 (fun o => residue5 o α) (fun o => T o α)) (fun _ => θ))
      ≤ ∑ α, dist (θ • partitionValue W fun o => X o α) (θ • partitionValue W (pair2 (fun o => residue5 o α) (fun o => T o α))) := dist_finset_box_sum_le_sum_dist _ _ _
    _ = ∑ α, (θ : ℝ) * dist (partitionValue W fun o => X o α) (partitionValue W (pair2 (fun o => residue5 o α) (fun o => T o α))) :=
        Finset.sum_congr rfl fun α _ => dist_smul_smul2 _ _ _
    _ ≤ ∑ α, (θ : ℝ) * (2 * hKBound6 ((m : ℝ) / q α) (Real.log (q α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hd α) θ.2
    _ = θ * ∑ α, 2 * hKBound6 ((m : ℝ) / q α) (Real.log (q α)) := by rw [Finset.mul_sum]

theorem scaled_sum_approxError_le_inv_T {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {m : ℕ}
    (hCardSigmaBound : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hm : ∀ α, (m : ℝ) / q α ≤ sc.τ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    θ * ∑ α, 2 * hKBound6 ((m : ℝ) / q α) (Real.log (q α)) ≤ 1 / sc.T := by
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  set u := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hHundredLeT
  have hTEq11 : sc.T = 1 / u := by rw [hu, one_div_one_div]
  have he : sc.e ≤ u ^ 20 := by
    have h := hT.2.2
    have e : sc.T ^ (-20 : ℝ) = u ^ 20 := by
      rw [Real.rpow_neg hTPos.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hu, div_pow,
        one_pow, one_div]
    linarith
  have hτ : sc.τ ≤ u ^ 84 := by
    have h2 : sc.e / sc.T ≤ u ^ 21 := by
      rw [div_eq_mul_one_div, ← hu, pow_succ]
      exact mul_le_mul_of_nonneg_right he hu0.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (u ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos.le) h2 4
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tauBound2
      _ ≤ (u ^ 21) ^ 4 := h3
      _ = u ^ 84 := by ring
  have hTRootLe : sc.T ^ (1 / 1000 : ℝ) ≤ 1 / u := by
    rw [← hTEq11]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hk : ∀ α, hKBound6 ((m : ℝ) / q α) (Real.log (q α)) ≤ u ^ 31 := by
    intro α
    have hRatioNonneg : 0 ≤ (m : ℝ) / q α := by positivity
    have ht : (m : ℝ) / q α ≤ u ^ 84 := (hm α).trans hτ
    have hOneLeQ : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have hLogQNonneg : 0 ≤ Real.log (q α) := Real.log_nonneg hOneLeQ
    have hh : Real.log (q α) ≤ 1 / u := (hlq α).trans hTRootLe
    have hRatioPowLe : ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ u ^ 63 := by
      calc ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ (u ^ 84) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hRatioNonneg ht (by norm_num)
        _ = u ^ 63 := by
          rw [← Real.rpow_natCast u 84, ← Real.rpow_mul hu0.le,
            show ((84 : ℕ) : ℝ) * (3 / 4) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hRatioLogLe : (m : ℝ) / q α * Real.log (q α) ≤ u ^ 84 * (1 / u) := mul_le_mul ht hh hLogQNonneg (by positivity)
    have hUPowDiv : u ^ 84 * (1 / u) = u ^ 83 := by field_simp
    have hPowMono : u ^ 83 ≤ u ^ 63 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h4 : 4 * u ^ 63 ≤ u ^ 62 := by
      have e : u ^ 63 = u * u ^ 62 := by ring
      rw [e]
      nlinarith [pow_pos hu0 62]
    have hSumLeSq : 3 * ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) + (m : ℝ) / q α * Real.log (q α) ≤ (u ^ 31) ^ 2 := by
      have e : (u ^ 31) ^ 2 = u ^ 62 := by ring
      rw [e]
      linarith
    unfold hKBound6
    calc Real.sqrt _ ≤ Real.sqrt ((u ^ 31) ^ 2) := Real.sqrt_le_sqrt hSumLeSq
      _ = u ^ 31 := Real.sqrt_sq (by positivity)
  have hsum : ∑ α, 2 * hKBound6 ((m : ℝ) / q α) (Real.log (q α)) ≤ (Fintype.card σ : ℝ) * (2 * u ^ 31) := by
    calc ∑ α, 2 * hKBound6 ((m : ℝ) / q α) (Real.log (q α)) ≤ ∑ _α : σ, 2 * u ^ 31 :=
          Finset.sum_le_sum fun α _ => by linarith [hk α]
      _ = (Fintype.card σ : ℝ) * (2 * u ^ 31) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) ≤ 1 / u := hCardSigmaBound.trans hTRootLe
  have hThetaLe : (θ : ℝ) ≤ 1 / u := hθ.trans hTRootLe
  have hs0 : 0 ≤ ∑ α, 2 * hKBound6 ((m : ℝ) / q α) (Real.log (q α)) :=
    Finset.sum_nonneg fun α _ => by unfold hKBound6; positivity
  have hPowLeU : u ^ 28 ≤ u := by
    calc u ^ 28 ≤ u ^ 1 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      _ = u := pow_one u
  calc (θ : ℝ) * ∑ α, 2 * hKBound6 ((m : ℝ) / q α) (Real.log (q α))
      ≤ (1 / u) * ((1 / u) * (2 * u ^ 31)) :=
        mul_le_mul hThetaLe (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) hs0 (by positivity)
    _ = 2 * u ^ 29 := by field_simp
    _ ≤ u := by
        have e : 2 * u ^ 29 = u * (2 * u ^ 28) := by ring
        rw [e]
        nlinarith

end ZetaTheory.PartitionPath
