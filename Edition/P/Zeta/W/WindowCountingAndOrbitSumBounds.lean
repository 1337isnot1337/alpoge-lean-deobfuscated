/- Reading edition
Proves arithmetic-progression window sum bounds, step-function support and subgrid
constancy properties, and bucket decompositions into base and complement sums, then
derives explicit upper bounds on realization orbit sums.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.M.ModulusAdmissibilityAndProfiles
public import P.Zeta.F.FrobeniusPowersAndReductionKernels

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.RegimeChecks.Local5

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem card_progression_in_window_le_ceil (u s a l : ℝ) (hs : 0 < s) (K : ℕ) :
    ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card ≤ ⌈l / s⌉₊ := by
  classical
  rcases ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).eq_empty_or_nonempty
    with h | h
  · rw [h]; simp
  · have hi₀ := Finset.min'_mem _ h
    have hsub : (Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l) ⊆
        Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊) := by
      intro i hi
      have h1 := Finset.min'_le _ i hi
      have hi' := (Finset.mem_filter.1 hi).2
      have hFilterPred := (Finset.mem_filter.1 hi₀).2
      rw [Finset.mem_Ico]
      refine ⟨h1, ?_⟩
      have he : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s = (u + i * s) - (u + (Finset.min' _ h : ℕ) * s) := by ring
      have h2 : ((i : ℝ) - (Finset.min' _ h : ℕ)) * s < l := by rw [he]; linarith [hi'.2, hFilterPred.1]
      have h3 : (i : ℝ) - (Finset.min' _ h : ℕ) < l / s := by rw [lt_div_iff₀ hs]; linarith
      have h4 : (i : ℝ) < (Finset.min' _ h : ℕ) + (⌈l / s⌉₊ : ℕ) := by linarith [Nat.le_ceil (l / s)]
      exact_mod_cast h4
    calc _ ≤ (Finset.Ico (Finset.min' _ h) (Finset.min' _ h + ⌈l / s⌉₊)).card := Finset.card_le_card hsub
      _ = ⌈l / s⌉₊ := by simp

theorem sum_window_support_le_ceil_mul (u s a l M : ℝ) (hs : 0 < s) (K : ℕ) (f : ℕ → ℝ) (hM : 0 ≤ M)
    (hf : ∀ i, f i ≤ M) (hz : ∀ i : ℕ, ¬ (a ≤ u + i * s ∧ u + i * s < a + l) → f i = 0) :
    ∑ i ∈ Finset.range K, f i ≤ ⌈l / s⌉₊ * M := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)
    (fun i _ hi => by by_contra h; exact hi (hz i h))]
  calc _ ≤ ((Finset.range K).filter (fun i : ℕ => a ≤ u + i * s ∧ u + i * s < a + l)).card • M :=
        Finset.sum_le_card_nsmul _ _ _ (fun i _ => hf i)
    _ ≤ ⌈l / s⌉₊ * M := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_progression_in_window_le_ceil u s a l hs K) hM

theorem sum_le_of_at_most_one_nonzero {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hle : ∀ i ∈ s, f i ≤ M) (hBase4 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → f j = 0) : ∑ i ∈ s, f i ≤ M := by
  classical
  by_cases imported_bound_spec : ∀ i ∈ s, f i = 0
  · rw [Finset.sum_eq_zero imported_bound_spec]; exact hM
  · push_neg at imported_bound_spec
    obtain ⟨i, hi, hNonzero⟩ := imported_bound_spec
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => hBase4 i hi j hj (Ne.symm hji) hNonzero)]
    exact hle i hi

theorem first_variable_coeff_refined_grid (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) (v : ℝ) :
    shiftedStepFunction η ψ s v = if ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ then
      ψ ((⌊v / (η / M₀)⌋.toNat - s * M₀) / M₀) else 0 := by
  have hM' : (0 : ℝ) < M₀ := by exact_mod_cast hM
  have hDivEtaRatio : v / (η / M₀) = v * M₀ / η := by field_simp
  unfold shiftedStepFunction
  have hiff : (s : ℝ) * η ≤ v ↔ ((s * M₀ : ℕ) : ℤ) ≤ ⌊v / (η / M₀)⌋ := by
    rw [Int.le_floor, hDivEtaRatio, le_div_iff₀ hη]; push_cast
    constructor <;> intro h <;> nlinarith
  by_cases h : (s : ℝ) * η ≤ v
  · rw [if_pos h, if_pos (hiff.1 h)]
    congr 1
    have h1 : (v - s * η) / η = (v / (η / M₀) - ((s * M₀ : ℕ) : ℝ)) / (M₀ : ℝ) := by
      push_cast; field_simp
    rw [h1, Nat.floor_div_natCast, ← Int.floor_toNat, Int.floor_sub_natCast]
    congr 1
    generalize s * M₀ = k
    omega
  · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

theorem step_fn_cell_const_subgrid (η : ℝ) (ψ : ℕ → ℝ) (s M₀ : ℕ) (hη : 0 < η) (hM : 0 < M₀) :
    IsStepConstant (η / M₀) (shiftedStepFunction η ψ s) := by
  intro u
  have he : 0 < η / M₀ := div_pos hη (by exact_mod_cast hM)
  rw [first_variable_coeff_refined_grid η ψ s M₀ hη hM u, first_variable_coeff_refined_grid η ψ s M₀ hη hM, mul_div_cancel_left₀ _ he.ne',
    Int.floor_intCast]

theorem step_support_bounds (η β₀ : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (hη : 0 < η)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) (u : ℝ) (h : shiftedStepFunction η ψ s u ≠ 0) :
    (s : ℝ) * η ≤ u ∧ u < s * η + β₀ ∧ ∃ j, ψ j ≠ 0 := by
  unfold shiftedStepFunction at h
  split_ifs at h with hs
  swap
  · exact absurd rfl h
  refine ⟨hs, ?_, ⟨_, h⟩⟩
  have h1 : ¬ β₀ < ((⌊(u - s * η) / η⌋₊ : ℕ) + 1) * η := fun h' => h (hz _ h')
  have h2 := Nat.lt_floor_add_one ((u - s * η) / η)
  rw [div_lt_iff₀ hη] at h2
  push_neg at h1
  linarith

section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}

theorem bucket_sum_nonneg (Support2 : ZeroDensityData L β₀ A a c B) (b : Fin Support2.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) : 0 ≤ Support2.stepFiber b τ u := by
  unfold ZeroDensityData.stepFiber bucketWeight
  refine Finset.sum_nonneg fun ν _ => ?_
  unfold shiftedStepFunction; split_ifs <;> positivity

theorem bucket_sum_eq_zero_outside (Support2 : ZeroDensityData L β₀ A a c B) (hη : 0 < Support2.η) (b : Fin Support2.I) (τ : L ≃ₐ[ℚ] L) {u : ℝ}
    (hu : u < 0 ∨ Real.log Support2.x ≤ u) : Support2.stepFiber b τ u = 0 := by
  unfold ZeroDensityData.stepFiber bucketWeight
  refine Finset.sum_eq_zero fun ν _ => ?_
  by_contra h
  obtain ⟨h1, h2, -⟩ := step_support_bounds Support2.η β₀ _ _ hη (fun j hj => by simp [Support2.ψ_zero ν τ j hj]) u h
  have h3 := Support2.hStartLe ν
  have h4 : (0 : ℝ) ≤ (Support2.start ν : ℝ) * Support2.η := by positivity
  rcases hu with hu | hu <;> linarith

theorem bucket_sum_le_x (Support2 : ZeroDensityData L β₀ A a c B) (hη : 0 < Support2.η) (hx : 0 ≤ Support2.x) (b : Fin Support2.I) (τ : L ≃ₐ[ℚ] L)
    (u : ℝ) : Support2.stepFiber b τ u ≤ Support2.x := by
  unfold ZeroDensityData.stepFiber bucketWeight
  refine sum_le_of_at_most_one_nonzero _ _ _ hx (fun ν _ => ?_) (fun ν hν ν' hν' hNonzero h0 => ?_)
  · unfold shiftedStepFunction; split_ifs
    · exact le_trans (Nat.cast_le.2 (Support2.psi_le_num ν τ _)) (Support2.num_le ν)
    · exact hx
  · by_contra h1
    obtain ⟨a1, a2, a3⟩ := step_support_bounds Support2.η β₀ _ _ hη (fun j hj => by simp [Support2.ψ_zero ν τ j hj]) u h0
    obtain ⟨witness, hWitnessBound, hWitnessSpec⟩ := step_support_bounds Support2.η β₀ _ _ hη (fun j hj => by simp [Support2.ψ_zero ν' τ j hj]) u h1
    have hb : Support2.matrixBlock ν = Support2.matrixBlock ν' := by rw [(Finset.mem_filter.1 hν).2, (Finset.mem_filter.1 hν').2]
    obtain ⟨j, hj⟩ := a3
    obtain ⟨j', hj'⟩ := hWitnessSpec
    rcases Support2.pairwise_first_rows_independent ν ν' hNonzero hb τ ⟨j, fun h => hj (by simp [h])⟩ ⟨j', fun h => hj' (by simp [h])⟩ with h | h <;>
      linarith

theorem bucket_sum_cell_const_subgrid (Support2 : ZeroDensityData L β₀ A a c B) (hη : 0 < Support2.η) (M₀ : ℕ) (hM : 0 < M₀) (b : Fin Support2.I)
    (τ : L ≃ₐ[ℚ] L) : IsStepConstant (Support2.η / M₀) (Support2.stepFiber b τ) := by
  intro u
  unfold ZeroDensityData.stepFiber bucketWeight
  exact Finset.sum_congr rfl fun ν _ => step_fn_cell_const_subgrid Support2.η _ _ M₀ hη hM u

theorem bucket_S_sum_eq_add_complement {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ} {Support2 : ZeroDensityData L β₀ A a c B} (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)
    (hη : 0 < R.agreeOn) (hEtaLe : R.agreeOn ≤ 1 / 10) (hL : 0 ≤ R.logBaseModulus) (b : Fin Support2.I) (τ : L ≃ₐ[ℚ] L) (v : ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b), R.S k τ v =
      Support2.stepFiber b τ v + gridWindowComplement R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b) τ v := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold ZeroDensityData.stepFiber bucketWeight
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : Support2.matrixBlock ν = b <;> simp [h, RefinedSetup.pieceBlock, RefinedSetup.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [RefinedSetup.pieceBlock, hb'])
      (by simp)]
    simp only [RefinedSetup.pieceBlock, RefinedSetup.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b) i τ v) R.componentInterval]
    exact sum_blocks_eq hη hEtaLe hL τ v

end Block

section Sieve

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {β₀ A a : ℝ} {c : ℕ} {B : ℝ}
  {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ} {Support2 : ZeroDensityData L β₀ A a c B}

theorem imp_of_card_ratio_eq_one {X : Type*} (S T : X → Prop)
    (h : (Nat.card {x // S x ∧ T x} : ℝ) / Nat.card {x // S x} = 1) (x : X) (hx : S x) : T x := by
  have hden : Nat.card {x // S x} ≠ 0 := by
    intro h0; rw [h0] at h; simp at h
  have heq : Nat.card {x // S x ∧ T x} = Nat.card {x // S x} := by
    have h1 := (div_eq_one_iff_eq (by exact_mod_cast hden)).1 h
    exact_mod_cast h1
  haveI : Finite {x // S x} := Nat.finite_of_card_ne_zero hden
  have hinj : Function.Injective (fun y : {x // S x ∧ T x} => (⟨y.1, y.2.1⟩ : {x // S x})) :=
    fun y z hyz => Subtype.ext (congrArg (fun w : {x // S x} => w.1) hyz)
  obtain ⟨y, hy⟩ := (hinj.bijective_of_nat_card_le heq.ge).2 ⟨x, hx⟩
  have : y.1 = x := congrArg Subtype.val hy
  exact this ▸ y.2.2

theorem local_aut_eq_one_at_q0 (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent) (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) :
    (R.L' p).Frame2 = 1 := by
  have : Fact ((p.1.1.P : ℕ)).Prime := ⟨p.1.1.P.2⟩
  have hs := R.hValOne12
  rw [← hp] at hs
  unfold frobeniusShare at hs
  split_ifs at hs with hc
  swap
  · norm_num at hs
  have hKerSpec2 := ker_isMaximal_and_liesOver_prime (p.1.1.P : ℕ) p.1.1.ι
  have hKerSpec := imp_of_card_ratio_eq_one _ _ hs (RingHom.ker p.1.1.ι) ⟨hKerSpec2.1.isPrime, hKerSpec2.2⟩
  have h1 := (frob_action_iff_isArithFrobAt (p.1.1.P : ℕ) p.1.1.ι 1).2 hKerSpec
  obtain ⟨σ, -, huniq⟩ := existsUnique_frobenius_galois (L := L) (p.1.1.P : ℕ) hc.2 p.1.1.ι
  rw [huniq _ (R.L' p).frob, huniq 1 h1]

theorem orbit_sum_le_half_bound (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ Support2.x)
    (p : R.supp) (b : Fin Support2.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).index7 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b),
      R.S k ((R.L' p).Frame2 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (Support2.exponentBound : ℝ) / 2 := by
  set E' := (|a| + 12) * (cH : ℝ) + 10 * (|a| + 8) with hRenamed
  have hEPrimeNonneg : 0 ≤ E' := by positivity
  have hx1 : 1 ≤ Support2.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < Support2.x := by linarith
  have ht : 12 + 4 * E' ≤ Real.log Support2.x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hη : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.hMZeroPos
  have hWidthPos3 : 0 < R.agreeOn := div_pos hη (by linarith)
  have hComparison10 : R.agreeOn ≤ 1 / 10 := by
    have : R.agreeOn ≤ Support2.η := div_le_self hη.le hM
    linarith [Support2.etaLe]
  have hq₀ : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.two_le
  have hShiftLift2 : 0 ≤ R.logBaseModulus := Real.log_nonneg (by linarith)
  have hFiveLeP : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (R.pl p.1 p.2).primeBound
  have hOneLtLogFive : 1 < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
  set s := Real.log ((R.L' p).P : ℝ) with hs
  have hs1 : 1 < s := lt_of_lt_of_le hOneLtLogFive (Real.log_le_log (by norm_num) hFiveLeP)
  have hs0 : 0 < s := by linarith
  rw [Finset.sum_congr rfl (fun i _ => bucket_S_sum_eq_add_complement R hWidthPos3 hComparison10 hShiftLift2 b _ _), Finset.sum_add_distrib]
  have hA := sum_window_support_le_ceil_mul u s 0 (Real.log Support2.x) Support2.x hs0 ((R.L' p).index7 + 1)
    (fun i => Support2.stepFiber b ((R.L' p).Frame2 ^ i * τ) (u + i * s)) hx0.le
    (fun i => bucket_sum_le_x Support2 hη hx0.le b _ _)
    (fun i hi => bucket_sum_eq_zero_outside Support2 hη b _ (by
      by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩))
  have hB := sum_window_support_le_ceil_mul u s R.logBaseModulus R.logBaseModulus (Support2.sc.n : ℝ) hs0 ((R.L' p).index7 + 1)
    (fun i => gridWindowComplement R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b) ((R.L' p).Frame2 ^ i * τ) (u + i * s)) (by positivity)
    (fun i => complement_le (fun τ u => bucket_sum_nonneg Support2 b τ u) _ _)
    (fun i hi => complement_eq_zero_outside hWidthPos3 _ (by
      by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩))
  have hceil : ∀ l : ℝ, 0 ≤ l → (⌈l / s⌉₊ : ℝ) ≤ l + 1 := fun l hl => by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg hl hs0.le)).le
    have h2 : l / s ≤ l := div_le_self hl hs1.le
    linarith
  have hLogQZeroUpper : R.logBaseModulus ≤ 1 + E' * Real.log Support2.x := by
    unfold RefinedSetup.logBaseModulus
    have h1 := R.hLogQBound5
    have hE : (a + 12) * cH + 10 * (a + 8) ≤ E' := by
      have : a ≤ |a| := le_abs_self a
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 : Support2.x ^ ((a + 12) * cH + 10 * (a + 8)) ≤ Support2.x ^ E' := Real.rpow_le_rpow_of_exponent_le hx1 hE
    have h3 : Real.log R.q₀ ≤ Real.log (2 * Support2.x ^ E') := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0] at h3
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hn : (Support2.sc.n : ℝ) ≤ Support2.x + 1 := by rw [Support2.hSieve2.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hNCastNonneg : (0 : ℝ) ≤ Support2.sc.n := Nat.cast_nonneg _
  have hm : Support2.x * Real.log Support2.x ^ 2 ≤ (Support2.exponentBound : ℝ) := Nat.le_ceil _
  have hCeilLogX := hceil (Real.log Support2.x) (by linarith)
  have hCeilLogQZero := hceil R.logBaseModulus hShiftLift2
  have hLogXNonneg : 0 ≤ Real.log Support2.x := by linarith
  have key : Real.log Support2.x + 1 + 2 * (2 + E' * Real.log Support2.x) ≤ Real.log Support2.x ^ 2 / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) hLogXNonneg, mul_nonneg hEPrimeNonneg hLogXNonneg]
  calc _ ≤ (⌈Real.log Support2.x / s⌉₊ : ℝ) * Support2.x + ⌈R.logBaseModulus / s⌉₊ * (Support2.sc.n : ℝ) := by
        simpa using add_le_add hA hB
    _ ≤ (Real.log Support2.x + 1) * Support2.x + (2 + E' * Real.log Support2.x) * (2 * Support2.x) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hCeilLogX hx0.le) ?_
        exact mul_le_mul (by linarith) (by linarith) hNCastNonneg (by positivity)
    _ ≤ Support2.x * Real.log Support2.x ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left key hx0.le]
    _ ≤ _ := by linarith

theorem orbit_sum_le_n_at_q0 (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)
    (hx : Real.exp (12 + 4 * ((|a| + 12) * cH + 10 * (|a| + 8))) ≤ Support2.x)
    (p : R.supp) (hp : (p.1.1.P : ℕ) = R.q₀) (b : Fin Support2.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ i ∈ Finset.range ((R.L' p).index7 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b),
      R.S k ((R.L' p).Frame2 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ Support2.sc.n := by
  have hx1 : 1 ≤ Support2.x := le_trans (Real.one_le_exp (by positivity)) hx
  have hx0 : 0 < Support2.x := by linarith
  have hη : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4
  have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.hMZeroPos
  have hWidthPos3 : 0 < R.agreeOn := div_pos hη (by linarith)
  have hComparison10 : R.agreeOn ≤ 1 / 10 := by
    have : R.agreeOn ≤ Support2.η := div_le_self hη.le hM
    linarith [Support2.etaLe]
  have hq₀ : (1 : ℝ) < R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt
  have hShiftLift2 : 0 ≤ R.logBaseModulus := Real.log_nonneg hq₀.le
  have hLogQZeroPos : 0 < R.logBaseModulus := Real.log_pos hq₀
  have hxq : Support2.x ≤ R.q₀ := by
    have ha := R.ha0_2
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ cH := Nat.cast_nonneg _
      nlinarith
    have h2 := Real.rpow_le_rpow_of_exponent_le hx1 hE
    rw [Real.rpow_one] at h2
    exact h2.trans R.hqZeroLower
  have hLogXLeLogQZero : Real.log Support2.x ≤ R.logBaseModulus := Real.log_le_log hx0 hxq
  have hxn : Support2.x ≤ Support2.sc.n := by rw [Support2.hSieve2.n_eq]; exact Nat.le_ceil _
  have hFn : ∀ τ u, Support2.stepFiber b τ u ≤ Support2.sc.n := fun τ u => (bucket_sum_le_x Support2 hη hx0.le b τ u).trans hxn
  have hPrimeSpec := local_aut_eq_one_at_q0 R p hp
  have hPL : Real.log ((R.L' p).P : ℝ) = R.logBaseModulus := by
    rw [show (R.L' p).P = R.q₀ from hp]; rfl
  rw [hPrimeSpec, hPL]
  simp only [one_pow, one_mul]
  rw [Finset.sum_congr rfl (fun i _ => bucket_S_sum_eq_add_complement R hWidthPos3 hComparison10 hShiftLift2 b _ _), Finset.sum_add_distrib]
  have hg := sum_window_support_le_ceil_mul (u - R.logBaseModulus) R.logBaseModulus 0 R.logBaseModulus (Support2.sc.n : ℝ) hLogQZeroPos ((R.L' p).index7 + 2)
    (fun i => Support2.stepFiber b τ (u - R.logBaseModulus + i * R.logBaseModulus) +
      gridWindowComplement R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b) τ (u - R.logBaseModulus + i * R.logBaseModulus + R.logBaseModulus)) (by positivity)
    (fun i => add_complement_shift_le hWidthPos3 hFn (fun τ => bucket_sum_cell_const_subgrid Support2 hη R.M₀ R.hMZeroPos b τ) τ _)
    (fun i hi => by
      have h1 : Support2.stepFiber b τ (u - R.logBaseModulus + i * R.logBaseModulus) = 0 := bucket_sum_eq_zero_outside Support2 hη b τ (by
        by_contra h; push_neg at h; exact hi ⟨h.1, by linarith [h.2]⟩)
      have h2 : gridWindowComplement R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b) τ (u - R.logBaseModulus + i * R.logBaseModulus + R.logBaseModulus) = 0 :=
        complement_eq_zero_outside hWidthPos3 τ (by
          by_contra h; push_neg at h; exact hi ⟨by linarith [h.1], by linarith [h.2]⟩)
      simp only [h1, h2, add_zero])
  rw [div_self hLogQZeroPos.ne', Nat.ceil_one, Nat.cast_one, one_mul, Finset.sum_add_distrib] at hg
  have hA : ∑ i ∈ Finset.range ((R.L' p).index7 + 1), Support2.stepFiber b τ (u + i * R.logBaseModulus) ≤
      ∑ i ∈ Finset.range ((R.L' p).index7 + 2), Support2.stepFiber b τ (u - R.logBaseModulus + i * R.logBaseModulus) := by
    rw [Finset.sum_range_succ' (fun i : ℕ => Support2.stepFiber b τ (u - R.logBaseModulus + i * R.logBaseModulus))]
    have e : ∀ i : ℕ, u - R.logBaseModulus + ((i + 1 : ℕ) : ℝ) * R.logBaseModulus = u + i * R.logBaseModulus := fun i => by push_cast; ring
    simp only [e]
    linarith [bucket_sum_nonneg Support2 b τ (u - R.logBaseModulus + ((0 : ℕ) : ℝ) * R.logBaseModulus)]
  have hB : ∑ i ∈ Finset.range ((R.L' p).index7 + 1), gridWindowComplement R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b) τ (u + i * R.logBaseModulus) ≤
      ∑ i ∈ Finset.range ((R.L' p).index7 + 2),
        gridWindowComplement R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b) τ (u - R.logBaseModulus + i * R.logBaseModulus + R.logBaseModulus) := by
    rw [Finset.sum_range_succ _ ((R.L' p).index7 + 1)]
    have e : ∀ i : ℕ, u - R.logBaseModulus + (i : ℝ) * R.logBaseModulus + R.logBaseModulus = u + i * R.logBaseModulus := fun i => by ring
    simp only [e]
    linarith [complement_nonneg (η' := R.agreeOn) (L := R.logBaseModulus) hFn τ (u + (((R.L' p).index7 + 1 : ℕ) : ℝ) * R.logBaseModulus)]
  linarith

end Sieve

end ZetaTheory.RegimeChecks.Local5
