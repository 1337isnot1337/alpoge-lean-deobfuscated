/- Reading edition
Proves that for sufficiently large parameters, every local component and bucket family of
a realization satisfies the flatness predicate with ceiling complexity bound x^(a + 3).
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.Zeta.S.StepFunctionJumpLocalization

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.RegimeChecks

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem flat :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      (∀ p : R.supp, ∀ b : Fin Support2.I,
        (R.L' p).AdmissibleSplitting Support2.a₀ (fun k : {k : R.ComponentIndex2 // R.pieceBlock k = b} => R.S k.1) Support2.sc.n ⌈Support2.x ^ (a + 3)⌉₊) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun bound5 _ windowProfileFamily2 upperExponent c B => ?_⟩
  refine ⟨max 8 (15 + 3 * ((a + 12) * cH + 10 * (a + 8))), fun Support2 R hx p b => ?_⟩
  have hEightLeX : 8 ≤ Support2.x := le_trans (le_max_left _ _) hx
  have hxC : 15 + 3 * ((a + 12) * cH + 10 * (a + 8)) ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < Support2.x := by linarith
  have hx1 : 1 ≤ Support2.x := by linarith
  have ha := R.ha0_2
  have hOneLeCH2 : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
  have hOneLeExponent : 1 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by nlinarith
  have hη : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4
  have hEtaPos := Support2.etaLe
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.hMZeroPos
  have hStepPos : 0 < R.agreeOn := div_pos hη (by linarith)
  have hEtaLeOriginal : R.agreeOn ≤ Support2.η := div_le_self hη.le hM
  have hEtaLeTenth : R.agreeOn ≤ 1 / 10 := by linarith
  have hXLeQZero : Support2.x ≤ (R.q₀ : ℝ) := by
    have h1 : Support2.x ≤ Support2.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 hOneLeExponent
    exact h1.trans R.hqZeroLower
  have hQZeroPos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.hqZeroPrime.pos
  have hLogXLeLogQZero : Real.log Support2.x ≤ R.logBaseModulus := Real.log_le_log hx0 hXLeQZero
  have hL2 : 2 ≤ R.logBaseModulus := by
    have he : Real.exp 2 ≤ 8 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.exp 2 ≤ R.q₀ := by linarith
    have h2 := Real.log_le_log (Real.exp_pos 2) this
    rw [Real.log_exp] at h2
    exact h2
  have hT : (1 : ℝ) ≤ Support2.sc.T ^ c := one_le_pow₀ (by linarith [Support2.sc.hundred_le_T])
  have hh : 1 ≤ Support2.h := hT.trans Support2.hSieve2.hPowLeH
  have ha₀ : 0 < Support2.a₀ := mul_pos (by linarith) hx0
  have hn : Support2.x ≤ (Support2.sc.n : ℝ) := by rw [Support2.hSieve2.n_eq]; exact Nat.le_ceil _
  have hnm : ∀ ν τ u, shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u ≠ 0 →
      (Support2.start ν : ℝ) * Support2.η ≤ u ∧ u < Support2.start ν * Support2.η + β₀ ∧ ∃ j, Support2.ψ ν τ j ≠ 0 :=
    fun ν τ u h => JumpCount.first_variable_coeff_ne_zero_imp hη (fun j hj => Support2.ψ_zero ν τ j hj) h
  have hPsiSupport : ∀ ν τ u, shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u ≠ 0 →
      0 ≤ u ∧ u < Real.log Support2.x := by
    intro ν τ u h
    obtain ⟨h1, h2, -⟩ := hnm ν τ u h
    have := Support2.hStartLe ν
    exact ⟨le_trans (by positivity) h1, by linarith⟩
  have hnd : ∀ ν ν' τ u, ν ≠ ν' → Support2.matrixBlock ν = Support2.matrixBlock ν' →
      shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u ≠ 0 →
      shiftedStepFunction Support2.η (fun j => (Support2.ψ ν' τ j : ℝ)) (Support2.start ν') u ≠ 0 → False := by
    intro ν ν' τ u hNonzero hb h h'
    obtain ⟨h1, h2, h3⟩ := hnm ν τ u h
    obtain ⟨hNuPrimeFirst, h2', hNuPrimeLast⟩ := hnm ν' τ u h'
    rcases Support2.pairwise_first_rows_independent ν ν' hNonzero hb τ h3 hNuPrimeLast with hc | hc <;> linarith
  have hCountNonneg : ∀ b' τ u, 0 ≤ Support2.stepFiber b' τ u := by
    intro b' τ u; unfold ZeroDensityData.stepFiber bucketWeight
    exact Finset.sum_nonneg fun ν _ => JumpCount.map_vector_nonneg _ _ _ _
  have hCountNat : ∀ b' τ u, ∃ m : ℕ, Support2.stepFiber b' τ u = m := by
    intro b' τ u; unfold ZeroDensityData.stepFiber bucketWeight
    refine Finset.sum_induction _ (fun r : ℝ => ∃ m : ℕ, r = m) ?_ ⟨0, by simp⟩
      fun ν _ => JumpCount.exists_nat_eq_step _ _ _ _
    rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩; exact ⟨m + m', by push_cast; ring⟩
  have hCountLeN : ∀ b' τ u, Support2.stepFiber b' τ u ≤ Support2.sc.n := by
    intro b' τ u; unfold ZeroDensityData.stepFiber bucketWeight
    by_cases h : ∃ ν, Support2.matrixBlock ν = b' ∧ shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u ≠ 0
    · obtain ⟨ν, hNuMem, hν⟩ := h
      rw [Finset.sum_eq_single_of_mem ν (by simp [hNuMem]) ?_]
      · have := Support2.num_le ν
        exact (JumpCount.image_le_of_bound (M := Support2.num ν) (fun j => Support2.psi_le_num ν τ j) u).trans (by linarith)
      · intro ν' hν' hNonzero; by_contra hc
        exact hnd ν' ν τ u hNonzero ((Finset.mem_filter.1 hν').2.trans hNuMem.symm) hc hν
    · push Not at h
      rw [Finset.sum_eq_zero fun ν hν => h ν (Finset.mem_filter.1 hν).2]; positivity
  have hBlockSupport : ∀ b' (i : ℕ) τ u, complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b') i τ u ≠ 0 →
      R.logBaseModulus ≤ u ∧ u < 2 * R.logBaseModulus := by
    intro b' i τ u h
    have hp : gridWindowComplement R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b') τ u ≠ 0 := by
      unfold complementBlock at h; split_ifs at h
      · exact h
      · exact absurd rfl h
    constructor
    · by_contra hc; push Not at hc
      exact hp (complement_eq_zero_outside hStepPos τ (Or.inl hc))
    · by_contra hc; push Not at hc
      exact hp (complement_eq_zero_outside hStepPos τ (Or.inr hc))
  have hpc : ∀ b' (i : ℕ) τ u, complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b') i τ u = 0 ∨
      complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b') i τ u = gridWindowComplement R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b') τ u := by
    intro b' i τ u; unfold complementBlock; split_ifs <;> simp
  have hS0 : ∀ k τ u, 0 ≤ R.S k τ u := by
    intro k τ u; cases k with
    | inl ν => exact JumpCount.map_vector_nonneg _ _ _ _
    | inr bi =>
      show 0 ≤ complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber bi.1) bi.2 τ u
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      exact complement_nonneg (hCountLeN bi.1) τ u
  have hSNat : ∀ k τ u, ∃ m : ℕ, R.S k τ u = m := by
    intro k τ u; cases k with
    | inl ν => exact JumpCount.exists_nat_eq_step _ _ _ _
    | inr bi =>
      show ∃ m : ℕ, complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber bi.1) bi.2 τ u = m
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · exact ⟨0, by simp⟩
      · exact complement_nat_valued (hCountNonneg bi.1) (hCountLeN bi.1) (hCountNat bi.1) τ u
  have hSLeN : ∀ k τ u, R.S k τ u ≤ Support2.sc.n := by
    intro k τ u; cases k with
    | inl ν =>
      have := Support2.num_le ν
      exact (JumpCount.image_le_of_bound (M := Support2.num ν) (fun j => Support2.psi_le_num ν τ j) u).trans (by linarith)
    | inr bi =>
      show complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber bi.1) bi.2 τ u ≤ Support2.sc.n
      rcases hpc bi.1 bi.2 τ u with h | h <;> rw [h]
      · positivity
      · exact complement_le (hCountNonneg bi.1) τ u
  have hSSupport : ∀ k τ u, R.S k τ u ≠ 0 → 0 ≤ u ∧ u < 2 * R.logBaseModulus := by
    intro k τ u h; cases k with
    | inl ν => have := hPsiSupport ν τ u h; exact ⟨this.1, by linarith⟩
    | inr bi => have := hBlockSupport bi.1 bi.2 τ u h; exact ⟨by linarith, this.2⟩
  have hSDisjoint : ∀ k k' τ u, R.pieceBlock k = R.pieceBlock k' → k ≠ k' → R.S k τ u = 0 ∨ R.S k' τ u = 0 := by
    intro k k' τ u hb hNonzero
    by_contra hc; push Not at hc; obtain ⟨h, h'⟩ := hc
    cases k with
    | inl ν => cases k' with
      | inl ν' => exact hnd ν ν' τ u (fun e => hNonzero (by rw [e])) hb h h'
      | inr bi' => have := hPsiSupport ν τ u h; have := (hBlockSupport bi'.1 bi'.2 τ u h').1; linarith
    | inr bi => cases k' with
      | inl ν' => have := hPsiSupport ν' τ u h'; have := (hBlockSupport bi.1 bi.2 τ u h).1; linarith
      | inr bi' =>
        obtain ⟨b1, i⟩ := bi; obtain ⟨bPrime, i'⟩ := bi'
        have hb' : b1 = bPrime := hb
        subst hb'
        have hii : (i : ℕ) ≠ i' := fun e => hNonzero (by rw [Fin.ext e])
        rcases blocks_disjoint (η' := R.agreeOn) (L := R.logBaseModulus) (n := Support2.sc.n) (F := Support2.stepFiber b1) hii τ u with e | e
        · exact h e
        · exact h' e
  refine
    { haZeroPos2 := ha₀
      nonneg := fun k τ u => hS0 k.1 τ u
      nat := fun k τ u => hSNat k.1 τ u
      sum_le := ?_
      hDisjoint7 := fun k k' τ u hNonzero => hSDisjoint k.1 k'.1 τ u (k.2.trans k'.2.symm) (fun e => hNonzero (Subtype.ext e))
      joinShiftedUnit := ?_
      supp := ?_
      boundedBreakpoints := ?_ }
  · intro τ u
    by_cases h : ∃ k : {k : R.ComponentIndex2 // R.pieceBlock k = b}, R.S k.1 τ u ≠ 0
    · obtain ⟨activeIndex, hActiveIndex⟩ := h
      rw [Finset.sum_eq_single activeIndex (fun k _ hNonzero => (hSDisjoint k.1 activeIndex.1 τ u (k.2.trans activeIndex.2.symm)
        (fun e => hNonzero (Subtype.ext e))).resolve_right hActiveIndex) (by simp)]
      exact hSLeN activeIndex.1 τ u
    · push Not at h; rw [Finset.sum_eq_zero fun k _ => h k]; positivity
  · rintro ⟨k, hk⟩
    have hTenthLeLogTwo : (1 : ℝ) / 10 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    cases k with
    | inl ν =>
      refine ⟨Support2.start ν * Support2.η, fun τ u h => ?_⟩
      obtain ⟨h1, h2, -⟩ := hnm ν τ u h
      have := R.hBetaLe11
      exact ⟨h1, by linarith⟩
    | inr bi =>
      obtain ⟨hW, hWidthBound⟩ := blockLength_pos_and_le hStepPos hEtaLeTenth
      refine ⟨(((⌈R.logBaseModulus / R.agreeOn⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (blockLength R.agreeOn : ℝ)) * R.agreeOn,
        fun τ u h => ?_⟩
      have hz : u < (((⌈R.logBaseModulus / R.agreeOn⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (blockLength R.agreeOn : ℝ)) * R.agreeOn ∨
          (((⌈R.logBaseModulus / R.agreeOn⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (blockLength R.agreeOn : ℝ)) * R.agreeOn ≤ u →
          complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber bi.1) bi.2 τ u = 0 := fun hWitness =>
        block_eq_zero_outside hStepPos hEtaLeTenth _ τ (by exact_mod_cast hWitness)
      have h' : ¬ _ := fun hWitness => h (hz hWitness)
      push Not at h'
      have hNextEndpointEq : (((⌈R.logBaseModulus / R.agreeOn⌉ : ℤ) : ℝ) + (((bi.2 : ℕ) : ℝ) + 1) * (blockLength R.agreeOn : ℝ)) * R.agreeOn =
          (((⌈R.logBaseModulus / R.agreeOn⌉ : ℤ) : ℝ) + ((bi.2 : ℕ) : ℝ) * (blockLength R.agreeOn : ℝ)) * R.agreeOn +
            R.agreeOn * (blockLength R.agreeOn : ℝ) := by ring
      exact ⟨h'.1, by linarith [h'.2]⟩
  · rintro ⟨k, hk⟩ τ u h
    obtain ⟨hu0, hu2⟩ := hSSupport k τ u h
    have hβ : (R.L' p).g.β = R.β := R.hPlanBetaEq p.1 p.2
    have h3 : Real.exp (3 * R.logBaseModulus) = (R.q₀ : ℝ) ^ 3 := by
      unfold RefinedSetup.logBaseModulus
      rw [show 3 * Real.log R.q₀ = ((3 : ℕ) : ℝ) * Real.log R.q₀ by norm_num, Real.exp_nat_mul,
        Real.exp_log hQZeroPos]
    constructor
    · rw [hβ, R.β_eq, ← h3, Real.exp_neg]
      show Support2.h * Support2.x / _ < Support2.h * Support2.x * _
      rw [← div_eq_mul_inv]
      exact div_lt_div_of_pos_left ha₀ (Real.exp_pos _) (Real.exp_lt_exp.2 (by linarith))
    · have htop := R.hExpThreshold p.1 p.2
      have hExpNegULeOne : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc Support2.a₀ * Real.exp (-u) ≤ Support2.a₀ := mul_le_of_le_one_right ha₀.le hExpNegULeOne
        _ ≤ _ := by
          show Support2.h * Support2.x ≤ (R.pl p.1 p.2).g.β * Real.exp ((((R.pl p.1 p.2).index7 - (R.pl p.1 p.2).m₁ : ℕ) : ℝ) *
            (R.pl p.1 p.2).N₁ * (R.pl p.1 p.2).g.η)
          rw [Nat.cast_sub (R.pl p.1 p.2).hFiberRange, R.hPlanBetaEq p.1 p.2]
          exact htop
  · intro τ
    set m := ⌈β₀ / Support2.η⌉₊ with hm
    have hBetaZeroLeMEta : β₀ ≤ m * Support2.η := by
      have := Nat.le_ceil (β₀ / Support2.η); rwa [div_le_iff₀ hη] at this
    set D : Finset ℝ := (Finset.univ.filter (fun ν => Support2.matrixBlock ν = b)).biUnion
      (fun ν => (Finset.range (m + 1)).image (fun j : ℕ => ((Support2.start ν : ℝ) + j) * Support2.η)) with hD
    set gridIndices : Finset ℤ := ((Finset.range (R.componentInterval + 2)).image
        (fun j : ℕ => ⌈R.logBaseModulus / R.agreeOn⌉ + (j : ℤ) * (blockLength R.agreeOn : ℤ))) ∪ {⌊2 * R.logBaseModulus / R.agreeOn⌋} ∪
      D.biUnion (fun d => {⌊(d + R.logBaseModulus) / R.agreeOn⌋ - 1, ⌊(d + R.logBaseModulus) / R.agreeOn⌋, ⌊(d + R.logBaseModulus) / R.agreeOn⌋ + 1})
      with hSBasic
    have hFc : ∀ v v', v ≤ v' → (∀ d ∈ D, d < v ∨ v' < d) → Support2.stepFiber b τ v = Support2.stepFiber b τ v' := by
      intro v v' hRelation18 hd
      unfold ZeroDensityData.stepFiber bucketWeight
      refine Finset.sum_congr rfl fun ν hν =>
        JumpCount.step_eq_of_no_grid_point_between hη m hBetaZeroLeMEta (fun j hj => Support2.ψ_zero ν τ j hj) hRelation18 fun j hj => hd _ ?_
      exact Finset.mem_biUnion.2 ⟨ν, by simpa using hν, Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
    have key : ∀ (k : {k : R.ComponentIndex2 // R.pieceBlock k = b}) (v v' : ℝ), v ≤ v' →
        (∀ z ∈ D ∪ gridIndices.image (fun z : ℤ => (z : ℝ) * R.agreeOn), z < v ∨ v' < z) →
        R.S k.1 τ v = R.S k.1 τ v' := by
      rintro ⟨k, hk⟩ v v' hRelation18 hs
      have hDOutside : ∀ d ∈ D, d < v ∨ v' < d := fun d hd => hs d (Finset.mem_union_left _ hd)
      have hsS : ∀ z ∈ gridIndices, (z : ℝ) * R.agreeOn < v ∨ v' < z * R.agreeOn := fun z hz =>
        hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
      cases k with
      | inl ν =>
        have hk' : Support2.matrixBlock ν = b := hk
        refine JumpCount.step_eq_of_no_grid_point_between hη m hBetaZeroLeMEta (fun j hj => Support2.ψ_zero ν τ j hj) hRelation18 fun j hj => hDOutside _ ?_
        exact Finset.mem_biUnion.2 ⟨ν, by simpa using hk', Finset.mem_image.2 ⟨j, hj, rfl⟩⟩
      | inr bi =>
        obtain ⟨b1, i⟩ := bi
        have hb1 : b1 = b := hk
        subst b1
        obtain ⟨hW, -⟩ := blockLength_pos_and_le hStepPos hEtaLeTenth
        have hWidthIntPos : (0 : ℤ) < (blockLength R.agreeOn : ℤ) := by exact_mod_cast hW
        have hILtComponentInterval : (i : ℕ) < R.componentInterval := i.2
        show complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b) i τ v = complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b) i τ v'
        rw [JumpCount.complement_block_eq_cell_floor, JumpCount.complement_block_eq_cell_floor]
        refine JumpCount.eq_of_floor_step_eq hStepPos _ hRelation18 fun z hz hz' => ?_
        obtain ⟨hZLower, hz2⟩ := JumpCount.grid_point_mem_Ioc_of_floor_lt hStepPos hz hz'
        have hnot : z + 1 ∉ gridIndices := by
          intro hm'
          rcases hsS _ hm' with h | h <;> push_cast at h <;> linarith
        have hcol : ∀ j : ℕ, j < R.componentInterval + 2 → ⌈R.logBaseModulus / R.agreeOn⌉ + (j : ℤ) * (blockLength R.agreeOn : ℤ) ∈ gridIndices :=
          fun j hj => Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
        have hDz : ∀ d ∈ D, d < (z : ℝ) * R.agreeOn - R.logBaseModulus ∨ ((z : ℝ) + 2) * R.agreeOn - R.logBaseModulus < d := by
          intro d hd
          by_contra hc; push Not at hc
          have he1 : z ≤ ⌊(d + R.logBaseModulus) / R.agreeOn⌋ := Int.le_floor.2 (by rw [le_div_iff₀ hStepPos]; linarith)
          have hFloorLtZAddThree : ⌊(d + R.logBaseModulus) / R.agreeOn⌋ < z + 3 :=
            Int.floor_lt.2 (by push_cast; rw [div_lt_iff₀ hStepPos]; nlinarith)
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨d, hd, ?_⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have hGridValueEqNext : Support2.stepFiber b τ ((z : ℝ) * R.agreeOn - R.logBaseModulus) = Support2.stepFiber b τ (((z : ℝ) + 1) * R.agreeOn - R.logBaseModulus) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp id fun h => by nlinarith
        have hNextGridValueEq : Support2.stepFiber b τ (((z : ℝ) + 1) * R.agreeOn - R.logBaseModulus) =
            Support2.stepFiber b τ (((z : ℝ) + 2) * R.agreeOn - R.logBaseModulus) :=
          hFc _ _ (by nlinarith) fun d hd => (hDz d hd).imp (fun h => by nlinarith) id
        refine JumpCount.complement_cell_eq_succ hStepPos hWidthIntPos ?_ ?_ ?_ ?_ hGridValueEqNext hNextGridValueEq
        · intro e; apply hnot; rw [e]; exact hcol i (by omega)
        · intro e; apply hnot; rw [e]
          have := hcol (i + 1) (by omega); push_cast at this; exact this
        · intro e; apply hnot; rw [e]
          have := hcol 0 (by omega); simpa using this
        · intro e; apply hnot; rw [e]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    refine ⟨D ∪ gridIndices.image (fun z : ℤ => (z : ℝ) * R.agreeOn), ?_, ?_⟩
    · have hCardDBound : (D.card : ℝ) ≤ Support2.x * (m + 1) := by
        have h1 : D.card ≤ (Finset.univ.filter (fun ν => Support2.matrixBlock ν = b)).card * (m + 1) := by
          refine Finset.card_biUnion_le.trans ?_
          refine (Finset.sum_le_sum (g := fun _ => m + 1) fun ν _ => Finset.card_image_le.trans (by simp)).trans ?_
          simp
        have h2 := Support2.card_fiber_le b
        calc (D.card : ℝ) ≤ (((Finset.univ.filter (fun ν => Support2.matrixBlock ν = b)).card * (m + 1) : ℕ) : ℝ) := by
              exact_mod_cast h1
          _ ≤ Support2.x * (m + 1) := by push_cast; gcongr
      have hCardTripleBound : gridIndices.card ≤ (R.componentInterval + 2) + 1 + 3 * D.card := by
        refine (Finset.card_union_le _ _).trans ?_
        refine add_le_add ((Finset.card_union_le _ _).trans
          (add_le_add (Finset.card_image_le.trans (by simp)) (by simp))) ?_
        refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_sum fun d _ => Finset.card_le_three).trans ?_
        simp [mul_comm]
      have hCardUnionLeSum : (D ∪ gridIndices.image (fun z : ℤ => (z : ℝ) * R.agreeOn)).card ≤ D.card + gridIndices.card :=
        (Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_image_le)
      have hExponentNonneg : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) := by linarith
      have hP : (R.componentInterval : ℝ) ≤ 3 + 3 * ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Support2.x := by
        have h1 : (R.componentInterval : ℝ) ≤ 3 * R.logBaseModulus := blockCount_le hStepPos hEtaLeTenth hL2
        have h2 : R.logBaseModulus ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log Support2.x := by
          unfold RefinedSetup.logBaseModulus
          have hq := R.hLogQBound5
          calc Real.log R.q₀ ≤ Real.log (2 * Support2.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8))) :=
                Real.log_le_log hQZeroPos hq
            _ = Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log Support2.x := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0]
        have h3 : Real.log Support2.x ≤ Support2.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
        have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        have h5 := mul_le_mul_of_nonneg_left h3 hExponentNonneg
        linarith
      have hcard : ((D ∪ gridIndices.image (fun z : ℤ => (z : ℝ) * R.agreeOn)).card : ℝ) ≤ Support2.x ^ (a + 3) :=
        (Nat.cast_le.2 hCardUnionLeSum).trans (JumpCount.sum_counts_le_rpow hx1 hxC hExponentNonneg ha R.hBeta0Pos R.hBetaLe11 Support2.hEtaLower4 hη hCardDBound hP
          (by omega))
      exact Nat.cast_le.1 (hcard.trans (Nat.le_ceil _))
    · intro k u u' hs
      rcases le_total u u' with h | h
      · exact key k u u' h fun z hz => by
          have := hs z hz; rwa [min_eq_left h, max_eq_right h] at this
      · exact (key k u' u h fun z hz => by
          have := hs z hz; rwa [min_eq_right h, max_eq_left h] at this).symm

end ZetaTheory.RegimeChecks
