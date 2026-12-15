import EffectiveSubspace.Basic
import EffectiveSubspace.SubspaceWittSetup
import EffectiveSubspace.SubspaceBranchA
import EffectiveSubspace.SubspaceBranchB
import EffectiveSubspace.SpineA
import EffectiveSubspace.SpineB
import EffectiveSubspace.SubspaceFiltrationCore
import EffectiveSubspace.SubspaceSeparation
import EffectiveSubspace.Reduction
import Mathlib.Computability.Partrec

/-!
# Cross-Spine Helpers for Effective Subspace

Reading edition of project 11:
- `P.M40306` (lines 8–38): binary logarithm primitive recursion and computability
- `P.M81703` (lines 13–50): wedge height bound and unit-equation assembly statements
- `P.M03942` (lines 12–540): multi-unit archimedean existence construction
- `P.M32913` (lines 7–60): uniform subspace and unit-equation bounds from wedge height bounds
- `P.M37149` (lines 11–107): multi-unit integral normal height bound assembly
- `P.M55346` (lines 10–76): computable uniform subspace bounds
- `P.M80373` (lines 8–12): multi-unit explicit cutoff computability statement
- `P.M89876` (lines 14–277): signed maximal minor house bounds and multi-unit minor existence
- `P.M98533` (lines 9–184): computability of multi-unit frame constants and cutoff
- `P.M11485` (lines 14–443): Minkowski integral vector scaling (`integralPointScalingBound`)
-/

open scoped BigOperators NNReal ENNReal nonZeroDivisors Classical
open MvPolynomial Matrix Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open RationalAbcReading RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Shared Helpers from `P.M55077` & `P.M59609` -/

section SharedHelpers

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M55077 · lines 19–252 (supporting helpers for M89876, M05043, M57086)
omit [NumberField K] in
private theorem cs_infiniteNorm_nonneg (w : InfinitePlace K) (x : Fin n → K) :
    0 ≤ infiniteNorm w x :=
  Real.iSup_nonneg fun i => apply_nonneg w (x i)

private theorem cs_finiteNorm_nonneg (v : FinitePlace K) (x : Fin n → K) :
    0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun i => apply_nonneg v (x i)

omit [NumberField K] in
private theorem cs_le_infiniteNorm (w : InfinitePlace K) (x : Fin n → K) (i : Fin n) :
    w (x i) ≤ infiniteNorm w x :=
  le_ciSup (Finite.bddAbove_range fun i => w (x i)) i

private theorem cs_le_finiteNorm (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ finiteNorm v x :=
  le_ciSup (Finite.bddAbove_range fun i => v (x i)) i

omit [NumberField K] in
private theorem cs_infiniteNorm_smul (w : InfinitePlace K) (x : Fin n → K) (μ : K) :
    infiniteNorm w (μ • x) = w μ * infiniteNorm w x := by
  unfold infiniteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg w μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

private theorem cs_finiteNorm_smul (v : FinitePlace K) (x : Fin n → K) (μ : K) :
    finiteNorm v (μ • x) = v μ * finiteNorm v x := by
  unfold finiteNorm
  rw [Real.mul_iSup_of_nonneg (apply_nonneg v μ)]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]

omit [NumberField K] in
private theorem cs_infiniteNorm_pos (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi) (cs_le_infiniteNorm w x i)

private theorem cs_finiteNorm_pos (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finiteNorm v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi) (cs_le_finiteNorm v x i)

private theorem cs_hasFiniteMulSupport_finiteNorm {x : Fin n → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hS : (⋃ i ∈ {i : Fin n | x i ≠ 0},
      Function.mulSupport fun v : FinitePlace K => v (x i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hS.subset ?_
  intro v hv
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Function.mem_mulSupport, not_exists, not_not] at h
  apply hv
  refine le_antisymm (Real.iSup_le (fun i => ?_) zero_le_one)
    ((h i₀ hi₀).symm.le.trans (cs_le_finiteNorm v x i₀))
  by_cases hi : x i = 0
  · simp [hi]
  · exact (h i hi).le

private theorem cs_relativeLogHeight_smul {x : Fin n → K} {μ : K} (hμ : μ ≠ 0) (hx : x ≠ 0) :
    relativeLogHeight (μ • x) = relativeLogHeight x := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm w (μ • x) = w μ * infiniteNorm w x :=
    fun w => cs_infiniteNorm_smul w x μ
  have hF : ∀ v : FinitePlace K, finiteNorm v (μ • x) = v μ * finiteNorm v x :=
    fun v => cs_finiteNorm_smul v x μ
  unfold relativeLogHeight
  simp_rw [hI, hF, mul_pow, Finset.prod_mul_distrib]
  rw [finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hμ)
    (cs_hasFiniteMulSupport_finiteNorm hx)]
  have hP := prod_abs_eq_one hμ
  calc _ = ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) *
        ((∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) *
          ∏ᶠ v : FinitePlace K, finiteNorm v x) := by ring
    _ = _ := by rw [hP, one_mul]

private theorem cs_affineHeight_smul (x : Fin n → K) {μ : K} (hμ : μ ≠ 0) :
    affineHeight (μ • x) = affineHeight x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  · unfold affineHeight
    rw [cs_relativeLogHeight_smul hμ hx]

private theorem cs_one_le_relativeLogHeight (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) :
    1 ≤ relativeLogHeight x := by
  unfold relativeLogHeight
  have hI : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm w x := fun w => by
    simpa [h1] using cs_le_infiniteNorm w x i₀
  have hF : ∀ v : FinitePlace K, 1 ≤ finiteNorm v x := fun v => by
    simpa [h1] using cs_le_finiteNorm v x i₀
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

private theorem cs_affineHeight_nonneg {x : Fin n → K} (hx : x ≠ 0) : 0 ≤ affineHeight x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rw [← cs_affineHeight_smul x (inv_ne_zero hi₀)]
  unfold affineHeight
  refine div_nonneg (Real.log_nonneg (cs_one_le_relativeLogHeight _ i₀ ?_)) (Nat.cast_nonneg _)
  exact inv_mul_cancel₀ hi₀

private theorem cs_affineHeight_le_of_integral_house {x : Fin n → K} {h : ℝ} (hx : x ≠ 0)
    (hint : ∀ j, IsIntegral ℤ (x j)) (hh : ∀ j, house (x j) ≤ Real.exp h) :
    affineHeight x ≤ h := by
  have hI : ∀ w : InfinitePlace K, infiniteNorm w x ≤ Real.exp h := fun w =>
    Real.iSup_le (fun i => ((InfinitePlace.norm_embedding_eq w (x i)).symm.le.trans
      (norm_embedding_le_house (x i) w.embedding)).trans (hh i)) (Real.exp_pos h).le
  have hF : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v => by
    refine Real.iSup_le (fun i => ?_) zero_le_one
    let a : 𝓞 K := ⟨x i, hint i⟩
    have ha : v (a : K) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one K v.maximalIdeal a
    exact ha
  have hd : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : relativeLogHeight x ≤ Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
    unfold relativeLogHeight
    have h1 : ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ 1 :=
      (finprod_induction (fun t : ℝ => 0 ≤ t ∧ t ≤ 1) ⟨zero_le_one, le_rfl⟩
        (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
        fun v => ⟨cs_finiteNorm_nonneg v x, hF v⟩).2
    have h2 : ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤
        ∏ w : InfinitePlace K, Real.exp h ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ => pow_nonneg (cs_infiniteNorm_nonneg w x) _)
        fun w _ => pow_le_pow_left₀ (cs_infiniteNorm_nonneg w x) (hI w) _
    have h3 : ∏ w : InfinitePlace K, Real.exp h ^ w.mult =
        Real.exp ((Module.finrank ℚ K : ℝ) * h) := by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.exp_nat_mul]
    calc _ ≤ (∏ w : InfinitePlace K, Real.exp h ^ w.mult) * 1 :=
          mul_le_mul h2 h1 (finprod_nonneg fun v => cs_finiteNorm_nonneg v x)
            (Finset.prod_nonneg fun w _ => pow_nonneg (Real.exp_pos h).le _)
      _ = _ := by rw [mul_one, h3]
  unfold affineHeight
  rw [div_le_iff₀ hd]
  have := (Real.log_le_iff_le_exp (relativeLogHeight_pos hx)).mpr hR
  linarith

private theorem cs_log_abs_discr_nonneg : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

end SharedHelpers

-- Cross-spine visibility helpers mirroring `SubspaceBranchA`'s private `P.M59609` lemmas
private theorem cs_evalWitt_liftForm_X {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ}
    (ζ : WittFamily p ι K) (x : ι) :
    evalWitt K (fun _ : ι => m + 1) ζ (liftForm p (fun _ : ι => m + 1) K (X x)) =
      (ζ x).coeff 0 ^ p ^ m := by
  have h0 : (wittVariables p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [wittVariables, WittVector.coeff_mk]
  rw [liftForm, aeval_X, h0, map_pow]
  exact congrArg (· ^ p ^ m) (evalWitt_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

private theorem cs_coeff_zero_ne_zero_of_prod_eq_intCast {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {d : ℕ} {a : Fin d → WittVector p K} {N : ℤ}
    (h : ∏ i, a i = (N : WittVector p K)) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) :
    (a i).coeff 0 ≠ 0 := by
  have h1 := congrArg (WittVector.constantCoeff (p := p) (R := K)) h
  rw [map_prod, map_intCast] at h1
  have h2 : (N : K) ≠ 0 := mt (CharP.intCast_eq_zero_iff K p _).1 hN
  rw [← h1] at h2
  exact Finset.prod_ne_zero_iff.1 h2 i (Finset.mem_univ i)

-- Cross-spine visibility helpers mirroring `SpineB`'s private `P.M19983` computability helpers
private theorem cs_computable_nat_add {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem cs_computable_nat_mul {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem cs_computable_nat_pow {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem cs_computable_nat_const {α : Type} [Primcodable α] (c : ℕ) :
    Computable fun _ : α => c :=
  Computable.const c

-- Internal shared helper (also used by `CrossSpineReductions` for `P.M55077` conjuncts)
theorem crossSpine_affineHeight_smul {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) {μ : K} (hμ : μ ≠ 0) : affineHeight (μ • x) = affineHeight x :=
  cs_affineHeight_smul x hμ

theorem crossSpine_relativeLogHeight_smul {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} {μ : K} (hμ : μ ≠ 0) (hx : x ≠ 0) :
    relativeLogHeight (μ • x) = relativeLogHeight x :=
  cs_relativeLogHeight_smul hμ hx

theorem crossSpine_affineHeight_nonneg {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} (hx : x ≠ 0) : 0 ≤ affineHeight x :=
  cs_affineHeight_nonneg hx

theorem crossSpine_affineHeight_le_of_integral_house {K : Type} [Field K] [NumberField K] {n : ℕ}
    {x : Fin n → K} {h : ℝ} (hx : x ≠ 0) (hint : ∀ j, IsIntegral ℤ (x j))
    (hh : ∀ j, house (x j) ≤ Real.exp h) : affineHeight x ≤ h :=
  cs_affineHeight_le_of_integral_house hx hint hh

theorem crossSpine_log_abs_discr_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  cs_log_abs_discr_nonneg

/-! ## Binary Logarithm Primitive Recursion (`P.M40306`) -/

-- Project 11 · P.M40306 · lines 8–19
theorem log_two_succ (m : ℕ) : Nat.log 2 (m + 1) =
    if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ Nat.log 2 m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.pow_log_le_self 2 hm.ne').trans (Nat.le_succ m)
  split_ifs with h
  · refine Nat.log_eq_of_pow_le_of_lt_pow h ?_
    have e : m + 1 = 2 ^ (Nat.log 2 m + 1) := le_antisymm (by omega) h
    rw [e, pow_succ 2 (Nat.log 2 m + 1)]
    have : 0 < 2 ^ (Nat.log 2 m + 1) := by positivity
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

-- Project 11 · P.M40306 · lines 21–32
theorem primrec_log_two : Primrec (Nat.log 2) := by
  have hPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hs : Primrec₂ fun (m acc : ℕ) => if 2 ^ (acc + 1) ≤ m + 1 then acc + 1 else acc :=
    Primrec.ite (Primrec.nat_le.comp
        (hPow.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) Primrec.snd
  refine Primrec.of_eq (Primrec.nat_rec₁ 0 hs) fun m => ?_
  induction m with
  | zero => simp
  | succ m ih => rw [log_two_succ, ← ih]

-- Project 11 · P.M40306 · lines 34–35
theorem computable_log_two : Computable (Nat.log 2) :=
  primrec_log_two.to_comp

/-! ## Wedge Height Bound and Subspace Assembly Statements (`P.M81703`) -/

-- Project 11 · P.M81703 · lines 13–25
def WedgeHeightBound (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IntegralBoundedForms L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
      (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ),
      SuccessiveMinimaBasis (AdelicFrame.ofLinearForms L T fI fF) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (placeNormProduct T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (fieldHeightOverhead K h₁ + S₀) ≤ h →
      affineHeight (pluckerCoords (prefixVectors x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

-- Project 11 · P.M81703 · lines 27–30
def WedgeHeightBoundAssembly : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₄ : ℕ → ℕ → ℕ → ℕ),
    ExcessIntegralOrthogonalBound G → SuccessiveMinimaProductBound C₃ →
    PerturbedBasisBound C₄ → CompoundMatrixCauchyBinet → DetMinRowColBound →
    UltrametricDetBound → PluckerDualBasisExists → WedgeHeightBound (gapHeightConst G C₃ C₄)

-- Project 11 · P.M81703 · lines 32–32
def rigidExponentConstant (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

-- Project 11 · P.M81703 · lines 34–38
def SubspaceExponentStatement : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ),
    SuccessiveMinimaExists → SuccessiveMinimaProductBound C₃ → ExceptionalGapCriterion C₇ →
    ExceptionalSubspaceListHeightBound → SubspaceOrthogonalVectorBound →
    ClearFormDenominatorsBound Cₛ → IntegralPointScalingBound Cₚ →
    WedgeHeightBound G → SubspaceLogDecoupledBound (subspaceBoundFn G C₃ C₇ Cₛ Cₚ) rigidExponentConstant

-- Project 11 · P.M81703 · lines 40–43
def RigidNoVanishingSubsum : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    IsExceptionalSubspace (unitSumForms (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ NoVanishingSubsum x

-- Project 11 · P.M81703 · lines 45–49
def UnitEquationReduction : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ),
    SuccessiveMinimaExists → SuccessiveMinimaProductBound C₃ → ExceptionalGapCriterion C₇ →
    IntegralPointScalingBound Cₚ → WedgeHeightBound G → RigidNoVanishingSubsum →
    UnitSumLogExplicitBound fun n d t => subspaceBoundFn G C₃ C₇ (fun _ _ _ => 0) Cₚ n (n + 1) d t

/-! ## Uniform Subspace and Unit-Equation Bounds (`P.M32913`) -/

-- Project 11 · P.M32913 · lines 7–8
def reducedSubspaceBound (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₄ C₇ : ℕ → ℕ → ℕ → ℕ)
    (Cₚ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => subspaceBoundFn (gapHeightConst G C₃ C₄) C₃ C₇ (fun _ _ _ => 0) Cₚ n (n + 1) d t

-- Project 11 · P.M32913 · lines 10–19
theorem subspaceLogDecoupledBound_composed {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    {C₃ C₄ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {Cₚ : ℕ → ℕ}
    (hH : ExcessIntegralOrthogonalBound G) (hG : WedgeHeightBoundAssembly)
    (hE : SubspaceExponentStatement) (h1 : SuccessiveMinimaExists)
    (h3 : SuccessiveMinimaProductBound C₃) (he : PerturbedBasisBound C₄)
    (hcb : CompoundMatrixCauchyBinet) (hdm : DetMinRowColBound)
    (hdu : UltrametricDetBound) (hw : PluckerDualBasisExists)
    (h7 : ExceptionalGapCriterion C₇) (hExc : ExceptionalSubspaceListHeightBound)
    (hn : SubspaceOrthogonalVectorBound) (hs : ClearFormDenominatorsBound Cₛ)
    (hp : IntegralPointScalingBound Cₚ) :
    SubspaceLogDecoupledBound (composedSubspaceBound G C₃ C₄ C₇ Cₛ Cₚ) rigidExponentConstant :=
  hE _ C₃ C₇ Cₛ Cₚ h1 h3 h7 hExc hn hs hp (hG G C₃ C₄ hH h3 he hcb hdm hdu hw)

-- Project 11 · P.M32913 · lines 21–38
theorem subspaceLogBound_max_of_decoupled {A : ℕ → ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ}
    (h : SubspaceLogDecoupledBound A B) (hF : HeightAndMinimaProperties) :
    SubspaceLogExplicitBound fun n R d t => max (A n R d t) (B n) := by
  intro n R d t hn K _ _ hd L x hx hy hA T fI fF hFrames
  beta_reduce at hy hA
  have hD0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := (hF.2.2.2.2.2.2.1 K n R L ∅).1
  have hList0 : 0 ≤ listHeight L := (hF.2.2.2.2.2.2.1 K n R L ∅).2.2.1
  have hA_le : ((A n R d t : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_max_left _ _)
  have hB_le : ((B n : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_max_right _ _)
  have hB0 : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
  have hh : 1 + listHeight L ≤ archimedeanOverhead L := by unfold archimedeanOverhead; linarith
  have hOver0 : 0 ≤ archimedeanOverhead L := by linarith
  refine h n R d t hn K hd L x hx (fun y hy0 hy_le => hy y hy0 ?_) ?_ T fI fF hFrames
  · calc affineHeight y ≤ (B n : ℝ) * (1 + listHeight L) := hy_le
      _ ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) * archimedeanOverhead L :=
        mul_le_mul hB_le hh (by linarith) (hB0.trans hB_le)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hA_le hOver0) hA

-- Project 11 · P.M32913 · lines 40–49
theorem subspaceLogBound_composed_max {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    {C₃ C₄ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {Cₚ : ℕ → ℕ}
    (hH : ExcessIntegralOrthogonalBound G) (hG : WedgeHeightBoundAssembly)
    (hE : SubspaceExponentStatement) (h1 : SuccessiveMinimaExists)
    (h3 : SuccessiveMinimaProductBound C₃) (he : PerturbedBasisBound C₄)
    (hcb : CompoundMatrixCauchyBinet) (hdm : DetMinRowColBound)
    (hdu : UltrametricDetBound) (hw : PluckerDualBasisExists)
    (h7 : ExceptionalGapCriterion C₇) (hExc : ExceptionalSubspaceListHeightBound)
    (hn : SubspaceOrthogonalVectorBound) (hs : ClearFormDenominatorsBound Cₛ)
    (hp : IntegralPointScalingBound Cₚ) (hF : HeightAndMinimaProperties) :
    SubspaceLogExplicitBound fun n R d t => max (composedSubspaceBound G C₃ C₄ C₇ Cₛ Cₚ n R d t) (rigidExponentConstant n) :=
  subspaceLogBound_max_of_decoupled
    (subspaceLogDecoupledBound_composed hH hG hE h1 h3 he hcb hdm hdu hw h7 hExc hn hs hp) hF

-- Project 11 · P.M32913 · lines 51–58
theorem unitSumLogBound_reduced {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    {C₃ C₄ C₇ : ℕ → ℕ → ℕ → ℕ} {Cₚ : ℕ → ℕ}
    (hH : ExcessIntegralOrthogonalBound G) (hG : WedgeHeightBoundAssembly)
    (hE : UnitEquationReduction) (h1 : SuccessiveMinimaExists)
    (h3 : SuccessiveMinimaProductBound C₃) (he : PerturbedBasisBound C₄)
    (hcb : CompoundMatrixCauchyBinet) (hdm : DetMinRowColBound)
    (hdu : UltrametricDetBound) (hw : PluckerDualBasisExists)
    (h7 : ExceptionalGapCriterion C₇) (hp : IntegralPointScalingBound Cₚ)
    (hsub : RigidNoVanishingSubsum) :
    UnitSumLogExplicitBound (reducedSubspaceBound G C₃ C₄ C₇ Cₚ) :=
  hE _ C₃ C₇ Cₚ h1 h3 h7 hp (hG G C₃ C₄ hH h3 he hcb hdm hdu hw) hsub

/-! ## Multi-Unit Integral Normal Height Bound Assembly (`P.M37149`) -/

-- Project 11 · P.M37149 · lines 11–12
def multiUnitCombinedCutoff (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * framePrimeCutoff N q d t u ^ 2) + 1) * (cF N q d t u + 1)

-- Project 11 · P.M37149 · lines 14–84
theorem volumeFilteredNormalized_of_multiUnit_nf_bound {B cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ N q d t u, 2 ≤ N → 1 ≤ d →
      NumberFieldPrimeSelection d (MultiUnitElimVar N q d (frameMaxExponent N t))
        (MultiUnitElimEqIdx N q d (frameMaxExponent N t))
        (frameWittDepth N q t + 1) (d + 1) (5 * framePrimeCutoff N q d t u ^ 2)
        (B N q d t u) (B N q d t u))
    (hW : NFPrimeDegreeRelaxation) (hP : MultiUnitParamBounds) (hD : IntegralOverheadLowerBound)
    (hF : MultiUnitWitnessExistence cF) (hA : MultiUnitAlgebraicMembership) :
    NormalizedExcessIntegralOrthogonalBound fun N q d t u => (B N q d t u + 1) * (cF N q d t u + 1) := by
  intro N q d t u hN F _ _ hd Bmat hB T fI fF y hy c a J hc hFloor hFormNe hGe2 hLogNorm hTotalSum
    hw hv hvol hJ ξ hξ hDot
  by_contra hcon
  push Not at hcon
  have hdPos : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨hCardVar, hCardEq, hDegSucc, hDepthSucc, hExpLe, hTotalDeg⟩ := hP N q d t u hN hdPos
  obtain ⟨hD0, hD1⟩ := hD F q N Bmat
  have hCutPos : 0 < framePrimeCutoff N q d t u := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B N q d t u := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * integralMatrixOverhead Bmat := ⟨_, rfl⟩
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have hOverGe1 : (1 : ℝ) ≤ integralMatrixOverhead Bmat := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * integralMatrixOverhead Bmat ≤ J := by
    simp only [← hQ] at hJ
    push_cast at hJ
    exact hJ
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * integralMatrixOverhead Bmat =
      Q * o + Q * integralMatrixOverhead Bmat + o + integralMatrixOverhead Bmat := by rw [ho]; ring
  have hoNonneg : 0 ≤ o := by rw [ho]; positivity
  have hQLe : (Q : ℝ) ≤ Q * integralMatrixOverhead Bmat := le_mul_of_one_le_right hQNonneg hOverGe1
  have hQDiscr : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * integralMatrixOverhead Bmat :=
    mul_le_mul_of_nonneg_left hD1 hQNonneg
  have hsum : (Q : ℝ) * o + Q * integralMatrixOverhead Bmat + o + integralMatrixOverhead Bmat ≤ J :=
    e1 ▸ hJ'
  have hQOverNonneg : 0 ≤ (Q : ℝ) * integralMatrixOverhead Bmat :=
    mul_nonneg hQNonneg (by linarith only [hOverGe1])
  have hQoNonneg : 0 ≤ (Q : ℝ) * o := mul_nonneg hQNonneg hoNonneg
  have hQoLeJ : (Q : ℝ) * o ≤ J := by linarith only [hsum, hQOverNonneg, hoNonneg, hOverGe1]
  have hQLeJ : (Q : ℝ) ≤ J := by linarith only [hsum, hQLe, hQoNonneg, hoNonneg, hOverGe1]
  have hQDiscrLeJ : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    linarith only [hsum, hQDiscr, hQoNonneg, hoNonneg, hOverGe1]
  have hoLeJ : o ≤ J := by linarith only [hsum, hQoNonneg, hQOverNonneg, hOverGe1]
  obtain ⟨z, frameSel, M, M₀, s, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd Bmat hB T fI fF y hy c a J hc hFloor hFormNe hGe2 hLogNorm hTotalSum hw hv hvol
      (ho ▸ hoLeJ) ξ hξ hDot hcon
  rw [← ho] at fd
  have hON := hO N q d t u hN hdPos
  rw [← hQ] at hON
  obtain ⟨p, hp, σ, hpDet, hkp, hσ, hNull⟩ :=
    hW d (MultiUnitElimVar N q d (frameMaxExponent N t))
      (MultiUnitElimEqIdx N q d (frameMaxExponent N t)) (frameWittDepth N q t + 1) (d + 1)
      (framePrimeCutoff N q d t u) Q Q hCutPos hON F hd J z
      (multiUnitSystem N q d t (𝓞 F) Bmat frameSel M M₀ s j₁ j₂) multiUnitElimTargetVar
      (frameStageExponent N q d t u) (frameVarWeight N q d t c' h')
      (frameStageTargetWeight N q d t u h') (multiUnitDeterminantProd z Bmat M M₀)
      hQLeJ hQDiscrLeJ (fun l => ⟨fd.size l, fd.weight l⟩)
      (fun i => ⟨hTotalDeg _ _ _ _ _ _ _ _ i,
        fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) hQNonneg).trans hQoLeJ, fd.rel i⟩)
      (fun j hj => ⟨hExpLe j (by omega), (fd.normTargetBounds j (by omega)).1,
        (fd.normTargetBounds j (by omega)).2.1, (fd.normTargetBounds j (by omega)).2.2⟩)
      fd.ne fd.small
  have hNotDvdDet : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ multiUnitDeterminantProd z Bmat M M₀) → False :=
    fun h1 h2 => hpDet (h1.trans h2)
  have hNotDvdM : ¬ (p : ℤ) ∣ M := fun h => hNotDvdDet h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have hNotDvdM₀ : ¬ (p : ℤ) ∣ M₀ := fun h => hNotDvdDet h ((dvd_mul_left _ _).mul_right _)
  have hBDet : ∀ i f, (σ i (Bmat f).det).coeff 0 ≠ 0 := fun i f =>
    cs_coeff_zero_ne_zero_of_prod_eq_intCast (hσ (Bmat f).det)
      (fun h => hNotDvdDet h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN hdPos p hkp
    (𝓞 F) σ Bmat frameSel M M₀ s j₁ j₂ fd.shiftLe fd.jNe hNotDvdM hNotDvdM₀ hBDet
    c' h' fd.cBounds fd.hNonneg
  have hz := hNull _ hmem
  have hPowScale := cs_coeff_zero_ne_zero_of_prod_eq_intCast (hσ (z MultiUnitElimVar.powScale))
    (fun h => hNotDvdDet h (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have hGcd := cs_coeff_zero_ne_zero_of_prod_eq_intCast (hσ (z MultiUnitElimVar.gcdVal))
    (fun h => hNotDvdDet h (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have hDetTwo := cs_coeff_zero_ne_zero_of_prod_eq_intCast (hσ (z MultiUnitElimVar.detTwo))
    (fun h => hNotDvdDet h ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, cs_evalWitt_liftForm_X] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (hPowScale i)))
      (pow_ne_zero _ (pow_ne_zero _ (hGcd i)))) (pow_ne_zero _ (pow_ne_zero _ (hDetTwo i)))) hz

-- Project 11 · P.M37149 · lines 86–94
theorem volumeFilteredNormalized_of_multiUnit_specs {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : UniformNFPrimeSelection B) (hW : NFPrimeDegreeRelaxation) (hP : MultiUnitParamBounds)
    (hD : IntegralOverheadLowerBound) (hF : MultiUnitWitnessExistence cF)
    (hA : MultiUnitAlgebraicMembership) :
    NormalizedExcessIntegralOrthogonalBound (multiUnitCombinedCutoff B cF) := by
  refine volumeFilteredNormalized_of_multiUnit_nf_bound (fun N q d t u hN hd => ?_) hW hP hD hF hA
  obtain ⟨hL, hR, hdk, hm, -⟩ := hP N q d t u hN hd
  have h : framePrimeCutoff N q d t u ≤ 5 * framePrimeCutoff N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  exact hO d _ _ _ _ _ (hL.trans h) (hR.trans h) (by omega) (Nat.succ_pos _) (hm.trans h) (hdk.trans h)

-- Project 11 · P.M37149 · lines 96–99
theorem volumeFilteredExcess_of_multiUnit_specs {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : UniformNFPrimeSelection B) (hW : NFPrimeDegreeRelaxation) (hP : MultiUnitParamBounds)
    (hD : IntegralOverheadLowerBound) (hF : MultiUnitWitnessExistence cF)
    (hA : MultiUnitAlgebraicMembership) (hR : NormalizedToExcessReduction) :
    ExcessIntegralOrthogonalBound (excessBoundShift (multiUnitCombinedCutoff B cF)) :=
  hR _ (volumeFilteredNormalized_of_multiUnit_specs hO hW hP hD hF hA)

-- Project 11 · P.M37149 · lines 101–105
theorem volumeFilteredExcess_of_multiUnit_prime_specs {B shift : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hB : UniformPrimeSelectionBound B) (hO : PrimeDegreeShiftBound shift)
    (hS : UniformNFPrimeSelectionReduction) (hW : NFPrimeDegreeRelaxation) (hP : MultiUnitParamBounds)
    (hD : IntegralOverheadLowerBound) (hF : MultiUnitWitnessExistence cF)
    (hA : MultiUnitAlgebraicMembership) (hR : NormalizedToExcessReduction) :
    ExcessIntegralOrthogonalBound
      (excessBoundShift (multiUnitCombinedCutoff (combinedPrimeBound B shift) cF)) :=
  volumeFilteredExcess_of_multiUnit_specs (hS B shift hB hO) hW hP hD hF hA hR

/-! ## Computable Uniform Subspace Bounds (`P.M55346`) -/

-- Project 11 · P.M55346 · lines 10–14
def MultiUnitCutoffComputable : Prop :=
  ∀ (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), Computable B →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      excessBoundShift (multiUnitCombinedCutoff B cF) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

-- Project 11 · P.M55346 · lines 16–18
theorem computable_rigidExponentConstant : Computable rigidExponentConstant :=
  show Computable fun n : ℕ => 4 ^ n * n * (n + 1) from
    cs_computable_nat_mul
      (cs_computable_nat_mul (cs_computable_nat_pow (cs_computable_nat_const 4) Computable.id) Computable.id)
      (cs_computable_nat_add Computable.id (cs_computable_nat_const 1))

-- Project 11 · P.M55346 · lines 20–36
theorem subspaceLogDecoupledComputable_of_specs
    {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ C₄ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {Cₚ : ℕ → ℕ}
    (hGComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => G p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (hc₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hc₄ : Computable fun p : ℕ × ℕ × ℕ => C₄ p.1 p.2.1 p.2.2)
    (hc₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hcₛ : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2)
    (hcₚ : Computable Cₚ)
    (hH : ExcessIntegralOrthogonalBound G) (hG : WedgeHeightBoundAssembly)
    (hE : SubspaceExponentStatement) (h1 : SuccessiveMinimaExists)
    (h3 : SuccessiveMinimaProductBound C₃) (he : PerturbedBasisBound C₄)
    (hcb : CompoundMatrixCauchyBinet) (hdm : DetMinRowColBound)
    (hdu : UltrametricDetBound) (hw : PluckerDualBasisExists)
    (h7 : ExceptionalGapCriterion C₇) (hExc : ExceptionalSubspaceListHeightBound)
    (hn : SubspaceOrthogonalVectorBound) (hs : ClearFormDenominatorsBound Cₛ)
    (hp : IntegralPointScalingBound Cₚ) : SubspaceLogDecoupledComputableBound :=
  ⟨fun p => composedSubspaceBound G C₃ C₄ C₇ Cₛ Cₚ p.1 p.2.1 p.2.2.1 p.2.2.2,
    rigidExponentConstant,
    computable_composedSubspaceBound hGComp hc₃ hc₄ hc₇ hcₛ hcₚ Computable.fst
      (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    computable_rigidExponentConstant,
    subspaceLogDecoupledBound_composed hH hG hE h1 h3 he hcb hdm hdu hw h7 hExc hn hs hp⟩

-- Project 11 · P.M55346 · lines 38–57
theorem subspaceLogComputable_of_specs
    {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ C₄ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {Cₚ : ℕ → ℕ}
    (hGComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => G p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (hc₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hc₄ : Computable fun p : ℕ × ℕ × ℕ => C₄ p.1 p.2.1 p.2.2)
    (hc₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hcₛ : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2)
    (hcₚ : Computable Cₚ)
    (hH : ExcessIntegralOrthogonalBound G) (hG : WedgeHeightBoundAssembly)
    (hE : SubspaceExponentStatement) (h1 : SuccessiveMinimaExists)
    (h3 : SuccessiveMinimaProductBound C₃) (he : PerturbedBasisBound C₄)
    (hcb : CompoundMatrixCauchyBinet) (hdm : DetMinRowColBound)
    (hdu : UltrametricDetBound) (hw : PluckerDualBasisExists)
    (h7 : ExceptionalGapCriterion C₇) (hExc : ExceptionalSubspaceListHeightBound)
    (hn : SubspaceOrthogonalVectorBound) (hs : ClearFormDenominatorsBound Cₛ)
    (hp : IntegralPointScalingBound Cₚ) (hF : HeightAndMinimaProperties) :
    SubspaceLogComputableBound :=
  ⟨fun p => max (composedSubspaceBound G C₃ C₄ C₇ Cₛ Cₚ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (rigidExponentConstant p.1),
    Primrec.nat_max.to_comp.comp
      (computable_composedSubspaceBound hGComp hc₃ hc₄ hc₇ hcₛ hcₚ Computable.fst
        (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (computable_rigidExponentConstant.comp Computable.fst),
    subspaceLogBound_composed_max hH hG hE h1 h3 he hcb hdm hdu hw h7 hExc hn hs hp hF⟩

-- Project 11 · P.M55346 · lines 59–74
theorem unitSumLogComputable_of_specs
    {G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ C₄ C₇ : ℕ → ℕ → ℕ → ℕ} {Cₚ : ℕ → ℕ}
    (hGComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => G p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (hc₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hc₄ : Computable fun p : ℕ × ℕ × ℕ => C₄ p.1 p.2.1 p.2.2)
    (hc₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hcₚ : Computable Cₚ)
    (hH : ExcessIntegralOrthogonalBound G) (hG : WedgeHeightBoundAssembly)
    (hE : UnitEquationReduction) (h1 : SuccessiveMinimaExists)
    (h3 : SuccessiveMinimaProductBound C₃) (he : PerturbedBasisBound C₄)
    (hcb : CompoundMatrixCauchyBinet) (hdm : DetMinRowColBound)
    (hdu : UltrametricDetBound) (hw : PluckerDualBasisExists)
    (h7 : ExceptionalGapCriterion C₇) (hp : IntegralPointScalingBound Cₚ)
    (hsub : RigidNoVanishingSubsum) : UnitSumLogComputableBound :=
  ⟨fun p => reducedSubspaceBound G C₃ C₄ C₇ Cₚ p.1 p.2.1 p.2.2,
    computable_composedSubspaceBound (Cₛ := fun _ _ _ => 0) hGComp hc₃ hc₄ hc₇ (Computable.const 0)
      hcₚ Computable.fst
      (cs_computable_nat_add Computable.fst (cs_computable_nat_const 1))
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd),
    unitSumLogBound_reduced hH hG hE h1 h3 he hcb hdm hdu hw h7 hp hsub⟩

/-! ## Computability of Multi-Unit Frame Constants (`P.M98533`) -/

section ComputableFrameConstants

variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

-- Project 11 · P.M98533 · lines 12–108
theorem computable_frameScaleFactor (hN : Computable N) (ht : Computable t) :
    Computable fun a => frameScaleFactor (N a) (t a) :=
  (cs_computable_nat_mul
    (cs_computable_nat_mul
      (cs_computable_nat_mul (cs_computable_nat_const 24) hN)
      (cs_computable_nat_add hN (cs_computable_nat_const 1)))
    (cs_computable_nat_add ht (cs_computable_nat_const 1))).of_eq fun _ => rfl

theorem computable_frameMaxExponent (hN : Computable N) (ht : Computable t) :
    Computable fun a => frameMaxExponent (N a) (t a) :=
  (cs_computable_nat_pow (computable_frameScaleFactor hN ht) (cs_computable_nat_const 2)).of_eq
    fun _ => rfl

theorem computable_frameLogParam (hN : Computable N) (hq : Computable q) :
    Computable fun a => frameLogParam (N a) (q a) :=
  (cs_computable_nat_add
    (computable_log_two.comp
      (cs_computable_nat_mul
        (cs_computable_nat_mul (cs_computable_nat_const 8)
          (cs_computable_nat_add hq (cs_computable_nat_const 1)))
        hN))
    (cs_computable_nat_const 1)).of_eq fun _ => rfl

theorem computable_frameAuxParam (hN : Computable N) (hq : Computable q) :
    Computable fun a => frameAuxParam (N a) (q a) :=
  have hb := computable_frameLogParam hN hq
  (cs_computable_nat_add
    (cs_computable_nat_add hN
      (cs_computable_nat_mul (cs_computable_nat_add hb (cs_computable_nat_const 1)) hN))
    hb).of_eq fun _ => rfl

theorem computable_frameOverheadParam (hN : Computable N) (hq : Computable q) :
    Computable fun a => frameOverheadParam (N a) (q a) :=
  (cs_computable_nat_add
    (cs_computable_nat_add (computable_frameLogParam hN hq)
      (cs_computable_nat_mul (cs_computable_nat_const 2) (computable_frameAuxParam hN hq)))
    (cs_computable_nat_const 4)).of_eq fun _ => rfl

theorem computable_frameSeriesShift (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => frameSeriesShift (N a) (q a) (t a) :=
  (cs_computable_nat_mul
    (cs_computable_nat_mul (cs_computable_nat_mul (cs_computable_nat_const 16) hN)
      (computable_frameOverheadParam hN hq))
    (cs_computable_nat_add ht (cs_computable_nat_const 1))).of_eq fun _ => rfl

theorem computable_frameWittDepth (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => frameWittDepth (N a) (q a) (t a) :=
  (computable_sub
    (cs_computable_nat_pow (cs_computable_nat_const 4)
      (computable_div
        (cs_computable_nat_add
          (cs_computable_nat_add
            (cs_computable_nat_add (computable_frameSeriesShift hN hq ht) (cs_computable_nat_const 3))
            (computable_frameLogParam hN hq))
          (cs_computable_nat_const 1))
        (cs_computable_nat_const 2)))
    (cs_computable_nat_const 1)).of_eq fun _ => rfl

theorem computable_frameHeightScale (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => frameHeightScale (N a) (q a) (d a) (t a) :=
  (cs_computable_nat_add
    (cs_computable_nat_mul
      (cs_computable_nat_mul (cs_computable_nat_mul (cs_computable_nat_const 2) hd)
        (cs_computable_nat_pow hN (cs_computable_nat_const 2)))
      (cs_computable_nat_add (computable_frameSeriesShift hN hq ht) (computable_frameOverheadParam hN hq)))
    (cs_computable_nat_const 1)).of_eq fun _ => rfl

theorem computable_frameInitialExponent (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => frameInitialExponent (N a) (q a) (d a) (t a) :=
  have hm := computable_frameWittDepth hN hq ht
  (cs_computable_nat_add
    (cs_computable_nat_add
      (cs_computable_nat_mul
        (cs_computable_nat_mul
          (cs_computable_nat_add (cs_computable_nat_mul (cs_computable_nat_const 4) hm)
            (cs_computable_nat_const 4))
          (cs_computable_nat_add hm (cs_computable_nat_const 1)))
        (cs_computable_nat_add (computable_frameMaxExponent hN ht) (cs_computable_nat_const 1)))
      (cs_computable_nat_mul (cs_computable_nat_const 8) (computable_frameHeightScale hN hq hd ht)))
    (cs_computable_nat_const 5)).of_eq fun _ => rfl

theorem computable_frameScaleExponent (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => frameScaleExponent (N a) (q a) (d a) (t a) :=
  (cs_computable_nat_mul hd
    (cs_computable_nat_add
      (cs_computable_nat_mul
        (cs_computable_nat_mul (cs_computable_nat_add (computable_frameWittDepth hN hq ht)
          (cs_computable_nat_const 1)) hN)
        (cs_computable_nat_add (computable_frameSeriesShift hN hq ht) (computable_frameOverheadParam hN hq)))
      (cs_computable_nat_const 1))).of_eq fun _ => rfl

theorem computable_framePolyDegreeBound (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => framePolyDegreeBound (N a) (q a) (d a) (t a) :=
  (cs_computable_nat_mul
    (cs_computable_nat_mul hN
      (cs_computable_nat_add (computable_frameSeriesShift hN hq ht) (computable_frameOverheadParam hN hq)))
    (computable_frameInitialExponent hN hq hd ht)).of_eq fun _ => rfl

theorem computable_frameTotalShiftBound (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => frameTotalShiftBound (N a) (q a) (t a) :=
  (cs_computable_nat_mul
    (cs_computable_nat_mul (computable_frameSeriesShift hN hq ht) hN)
    (computable_frameMaxExponent hN ht)).of_eq fun _ => rfl

theorem computable_frameMinorDegreeBound (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => frameMinorDegreeBound (N a) (q a) (d a) (t a) :=
  have hm := computable_frameWittDepth hN hq ht
  have hD := computable_framePolyDegreeBound hN hq hd ht
  (cs_computable_nat_add
    (cs_computable_nat_pow
      (cs_computable_nat_add (cs_computable_nat_add hD (cs_computable_nat_mul (cs_computable_nat_const 2) hm))
        (cs_computable_nat_const 4))
      (cs_computable_nat_add (cs_computable_nat_mul (cs_computable_nat_const 4) hm) (cs_computable_nat_const 2)))
    (cs_computable_nat_mul (cs_computable_nat_add hm (cs_computable_nat_const 1)) hD)).of_eq
    fun _ => rfl

theorem computable_frameStageWeightGap (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) (hu : Computable u) :
    Computable fun a => frameStageWeightGap (N a) (q a) (d a) (t a) (u a) :=
  have hT := computable_frameInitialExponent hN hq hd ht
  have hA := computable_frameHeightScale hN hq hd ht
  (cs_computable_nat_mul
    (cs_computable_nat_mul (cs_computable_nat_mul hd hN) (cs_computable_nat_add hu (cs_computable_nat_const 1)))
    (cs_computable_nat_add
      (cs_computable_nat_add
        (cs_computable_nat_mul
          (cs_computable_nat_mul (cs_computable_nat_const 2) hT)
          (cs_computable_nat_add
            (cs_computable_nat_mul (cs_computable_nat_mul (cs_computable_nat_const 2) hA)
              (computable_frameScaleExponent hN hq hd ht))
            (cs_computable_nat_mul (cs_computable_nat_const 2) hA)))
        hT)
      (cs_computable_nat_mul
        (cs_computable_nat_mul (cs_computable_nat_const 2) (computable_frameMinorDegreeBound hN hq hd ht))
        hN))).of_eq fun _ => rfl

theorem computable_frameUnitIndexCard (hN : Computable N) (hq : Computable q) (ht : Computable t) :
    Computable fun a => frameUnitIndexCard (N a) (q a) (t a) :=
  (cs_computable_nat_mul hq
    (cs_computable_nat_pow (cs_computable_nat_add (computable_frameMaxExponent hN ht)
      (cs_computable_nat_const 1)) hN)).of_eq fun _ => rfl

theorem computable_frameLargeWeightBound (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => frameLargeWeightBound (N a) (q a) (d a) (t a) :=
  have hA := computable_frameHeightScale hN hq hd ht
  (cs_computable_nat_add
    (cs_computable_nat_add
      (cs_computable_nat_add
        (cs_computable_nat_add
          (cs_computable_nat_mul (cs_computable_nat_mul (cs_computable_nat_const 4) hA)
            (computable_frameScaleExponent hN hq hd ht))
          (cs_computable_nat_mul (cs_computable_nat_const 4) hA))
        (cs_computable_nat_mul
          (cs_computable_nat_mul (computable_frameTotalShiftBound hN hq ht)
            (computable_frameUnitIndexCard hN hq ht))
          (cs_computable_nat_add
            (cs_computable_nat_mul (cs_computable_nat_mul (cs_computable_nat_const 8) hd) hN)
            (cs_computable_nat_const 8))))
      (cs_computable_nat_mul (cs_computable_nat_const 4) hN))
    (cs_computable_nat_const 4)).of_eq fun _ => rfl

end ComputableFrameConstants

-- Project 11 · P.M98533 · lines 112–120
theorem frameStageWeight_succ_eq_rec (N q d t u j : ℕ) :
    frameStageWeight N q d t u (j + 1) =
      Nat.rec (motive := fun _ => ℕ) (d * frameMinorDegreeBound N q d t)
        (fun _ x => x + frameMinorDegreeBound N q d t +
          (d - 1) * (4 * (x + frameMinorDegreeBound N q d t) + 2 + frameStageWeightGap N q d t u)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show frameStageWeight N q d t u (j + 1 + 1) =
      frameStageWeight N q d t u (j + 1) + frameMinorDegreeBound N q d t +
        (d - 1) * (4 * (frameStageWeight N q d t u (j + 1) + frameMinorDegreeBound N q d t) + 2 +
          frameStageWeightGap N q d t u) from rfl, ih]

section ComputableFrameDegrees

variable {α : Type} [Primcodable α] {N q d t u j : α → ℕ}

-- Project 11 · P.M98533 · lines 125–165
theorem computable_frameStageWeight (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) (hu : Computable u) (hj : Computable j) :
    Computable fun a => frameStageWeight (N a) (q a) (d a) (t a) (u a) (j a) := by
  have hK := computable_frameMinorDegreeBound hN hq hd ht
  have hC := computable_frameStageWeightGap hN hq hd ht hu
  have hstep : Computable fun x : (α × ℕ) × ℕ × ℕ =>
      x.2.2 + frameMinorDegreeBound (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) +
        (d x.1.1 - 1) *
          (4 * (x.2.2 + frameMinorDegreeBound (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1)) + 2 +
            frameStageWeightGap (N x.1.1) (q x.1.1) (d x.1.1) (t x.1.1) (u x.1.1)) :=
    have f1 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.1.1 := Computable.fst.comp Computable.fst
    have e2 : Computable fun x : (α × ℕ) × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    cs_computable_nat_add (cs_computable_nat_add e2 (hK.comp f1))
      (cs_computable_nat_mul (computable_sub (hd.comp f1) (cs_computable_nat_const 1))
        (cs_computable_nat_add
          (cs_computable_nat_add
            (cs_computable_nat_mul (cs_computable_nat_const 4)
              (cs_computable_nat_add e2 (hK.comp f1)))
            (cs_computable_nat_const 2))
          (hC.comp f1)))
  have hrec := Computable.nat_rec (σ := ℕ) Computable.snd
    (cs_computable_nat_mul (hd.comp Computable.fst) (hK.comp Computable.fst)) hstep.to₂
  refine (Computable.nat_casesOn hj (cs_computable_nat_const 0) hrec.to₂).of_eq fun a => ?_
  generalize j a = n
  cases n with
  | zero => rfl
  | succ n => exact (frameStageWeight_succ_eq_rec (N a) (q a) (d a) (t a) (u a) n).symm

theorem computable_frameStageExponentNext (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) (hu : Computable u) (hj : Computable j) :
    Computable fun a => frameStageExponentNext (N a) (q a) (d a) (t a) (u a) (j a) :=
  (cs_computable_nat_add
    (cs_computable_nat_add
      (cs_computable_nat_mul (cs_computable_nat_const 4)
        (cs_computable_nat_add
          (computable_frameStageWeight hN hq hd ht hu (computable_sub hj (cs_computable_nat_const 1)))
          (computable_frameMinorDegreeBound hN hq hd ht)))
      (cs_computable_nat_const 2))
    (computable_frameStageWeightGap hN hq hd ht hu)).of_eq fun _ => rfl

theorem computable_framePrimeCutoff (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) (hu : Computable u) :
    Computable fun a => framePrimeCutoff (N a) (q a) (d a) (t a) (u a) :=
  (cs_computable_nat_pow
    (cs_computable_nat_add
      (cs_computable_nat_add
        (cs_computable_nat_add
          (cs_computable_nat_add
            (cs_computable_nat_add
              (cs_computable_nat_add
                (cs_computable_nat_add
                  (cs_computable_nat_add
                    (cs_computable_nat_add
                      (cs_computable_nat_add
                        (cs_computable_nat_add
                          (cs_computable_nat_add
                            (cs_computable_nat_add
                              (cs_computable_nat_add
                                (cs_computable_nat_add
                                  (cs_computable_nat_add
                                    (cs_computable_nat_add
                                      (cs_computable_nat_add hN hq) hd) ht) hu)
                                  (computable_frameWittDepth hN hq ht))
                                (computable_frameMaxExponent hN ht))
                              (computable_frameHeightScale hN hq hd ht))
                            (computable_frameInitialExponent hN hq hd ht))
                          (computable_frameScaleExponent hN hq hd ht))
                        (computable_frameTotalShiftBound hN hq ht))
                      (computable_framePolyDegreeBound hN hq hd ht))
                    (computable_frameMinorDegreeBound hN hq hd ht))
                  (computable_frameStageWeightGap hN hq hd ht hu))
                (computable_frameStageWeight hN hq hd ht hu (cs_computable_nat_add hd (cs_computable_nat_const 1))))
              (computable_frameStageExponentNext hN hq hd ht hu (cs_computable_nat_add hd (cs_computable_nat_const 1))))
            (computable_frameLargeWeightBound hN hq hd ht))
          (computable_frameUnitIndexCard hN hq ht))
        (cs_computable_nat_const 10))
    (cs_computable_nat_const 8)).of_eq fun _ => rfl

end ComputableFrameDegrees

-- Project 11 · P.M98533 · lines 168–182
theorem multiUnitCutoffComputable : MultiUnitCutoffComputable := by
  intro B cF hB hcF
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hk := computable_framePrimeCutoff hN hq hd ht hu
  exact (cs_computable_nat_add
    (cs_computable_nat_add
      (cs_computable_nat_mul
        (cs_computable_nat_add
          (hB.comp (cs_computable_nat_mul (cs_computable_nat_const 5)
            (cs_computable_nat_pow hk (cs_computable_nat_const 2))))
          (cs_computable_nat_const 1))
        (cs_computable_nat_add hcF (cs_computable_nat_const 1)))
      (cs_computable_nat_add hu (cs_computable_nat_const 1)))
    (cs_computable_nat_mul
      (cs_computable_nat_mul (cs_computable_nat_const 6) (cs_computable_nat_pow hd (cs_computable_nat_const 2)))
      (cs_computable_nat_pow hN (cs_computable_nat_const 2)))).of_eq fun _ => rfl

/-! ## Multi-Unit Archimedean Existence (`P.M03942`) -/

-- Project 11 · P.M03942 · lines 12–24
private theorem exp_add_exp_le_exp_add_one {a b : ℝ} (h : b ≤ a) :
    Real.exp a + Real.exp b ≤ Real.exp (a + 1) := by
  have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem exp_sub_one_le_exp_sub_exp {a b : ℝ} (h : b ≤ a - 1) :
    Real.exp (a - 1) ≤ Real.exp a - Real.exp b := by
  have h1 : Real.exp b ≤ Real.exp (a - 1) := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (a - 1)]

section MultiUnitArchHelpers

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M03942 · lines 29–159
private theorem ringIntLogHouse_le_of_forall_infinitePlace {x : 𝓞 F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp R) : ringIntLogHouse x ≤ R := by
  have hh : house (x : F) ≤ Real.exp R := by
    show ‖canonicalEmbedding F (x : F)‖ ≤ Real.exp R
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  show Real.log (max 1 (house (x : F))) ≤ R
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hR) hh

omit [NumberField F] in
private theorem infinitePlace_coe_mul (v : InfinitePlace F) (a b : 𝓞 F) :
    v ((a * b : 𝓞 F) : F) = v (a : F) * v (b : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]

omit [NumberField F] in
private theorem infinitePlace_sub_le_add (v : InfinitePlace F) (a b : F) : v a - v b ≤ v (a + b) := by
  have h : v (a + b + -b) ≤ v (a + b) + v (-b) := v.1.add_le _ _
  have hn : v (-b) = v b := v.1.map_neg b
  rw [add_neg_cancel_right, hn] at h
  linarith

private theorem house_matrixEntry_le_matrixEntryHouse {q N : ℕ}
    (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i j : Fin N) :
    house ((B f i j : 𝓞 F) : F) ≤ matrixEntryHouse B :=
  le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) f
    (le_ciSup_of_le (Finite.bddAbove_range _) i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Finite.bddAbove_range _) j)))

omit [NumberField F] in
private theorem infinitePlace_det_le_factorial_mul_pow {N : ℕ} (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H : ℝ} (hM : ∀ i j, w (M i j : F) ≤ H) :
    w (M.det : F) ≤ (N.factorial : ℝ) * H ^ N := by
  have h := Matrix.det_le (abv := w.1) (A := (algebraMap (𝓞 F) F).mapMatrix M) (x := H)
    (fun i j => hM i j)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

omit [NumberField F] in
private theorem infinitePlace_adjugate_le_factorial_mul_pow {N : ℕ} (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H : ℝ} (hH : 1 ≤ H)
    (hM : ∀ i j, w (M i j : F) ≤ H) (i j : Fin N) :
    w (M.adjugate i j : F) ≤ (N.factorial : ℝ) * H ^ N := by
  rw [Matrix.adjugate_apply]
  refine infinitePlace_det_le_factorial_mul_pow w _ (fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using hH
    · simpa using (zero_le_one.trans hH)
  · exact hM k l

omit [NumberField F] in
private theorem infinitePlace_evalIntegralForm_le {q N : ℕ}
    (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) (i : Fin N)
    (v : InfinitePlace F) (x : Fin N → 𝓞 F) {H R : ℝ} (hH : 0 ≤ H) (hB : ∀ j, v (B f i j : F) ≤ H)
    (hx : ∀ j, v (x j : F) ≤ Real.exp R) :
    v (evalIntegralForm B f i fun j => (x j : F)) ≤ N * H * Real.exp R := by
  unfold evalIntegralForm
  calc v (∑ j : Fin N, ((B f i j : 𝓞 F) : F) * (x j : F))
      ≤ ∑ j : Fin N, v (((B f i j : 𝓞 F) : F) * (x j : F)) := v.1.sum_le _ _
    _ ≤ ∑ _j : Fin N, H * Real.exp R := Finset.sum_le_sum fun j _ => by
        rw [map_mul]
        exact mul_le_mul (hB j) (hx j) (apply_nonneg _ _) hH
    _ = N * H * Real.exp R := by simp [mul_assoc]

private theorem infinitePlace_coord_le_of_matrix_mulVec {d N : ℕ} (hd : Module.finrank ℚ F = d)
    (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞 F)) (hM : M.det ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (hEntry : ∀ (v : InfinitePlace F) i j, v (M i j : F) ≤ H) (x : Fin N → 𝓞 F) {R : ℝ}
    (hx : ∀ i, w ((∑ k, M i k * x k : 𝓞 F) : F) ≤ Real.exp R) (j : Fin N) :
    w (x j : F) ≤
      Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log ((N.factorial : ℝ) * H ^ N)) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * H ^ N := ⟨_, rfl⟩
  rw [← hP]
  have hdPos : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hN : 0 < N := Fin.pos j
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : 1 ≤ P := hP ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hDetLe : ∀ v : InfinitePlace F, v (M.det : F) ≤ Real.exp (Real.log P) := fun v => by
    rw [Real.exp_log hP0, hP]
    exact infinitePlace_det_le_factorial_mul_pow v M (hEntry v)
  have hlh : ringIntLogHouse M.det ≤ Real.log P :=
    ringIntLogHouse_le_of_forall_infinitePlace (Real.log_nonneg hP1) hDetLe
  have hDetLower := (normAndPlaceLowerBoundsSpec d F hd M.det).2 hM w
  have hDetPos : 0 < w (M.det : F) := by
    rw [InfinitePlace.pos_iff]
    exact_mod_cast hM
  have hDetExp : Real.exp (-((d : ℝ) * Real.log P)) ≤ w (M.det : F) := by
    rw [← Real.exp_log hDetPos, Real.exp_le_exp]
    have h1 : ((d : ℝ) - 1) * ringIntLogHouse M.det ≤ ((d : ℝ) - 1) * Real.log P :=
      mul_le_mul_of_nonneg_left hlh (by linarith)
    nlinarith [Real.log_nonneg hP1]
  have hCramer : M.det * x j = ∑ i, M.adjugate j i * ∑ k, M i k * x k := by
    have h : M.adjugate.mulVec (M.mulVec x) = M.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have hProdBound : w (M.det : F) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) := by
    rw [← infinitePlace_coe_mul, hCramer]
    calc w ((∑ i, M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)
        = w (∑ i, ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)) := by
          simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]
      _ ≤ ∑ i, w ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin N, P * Real.exp R := Finset.sum_le_sum fun i _ => by
          rw [infinitePlace_coe_mul, hP]
          exact mul_le_mul (infinitePlace_adjugate_le_factorial_mul_pow w M hH (hEntry w) j i) (hx i)
            (apply_nonneg _ _) (by rw [← hP]; exact hP0.le)
      _ = (N : ℝ) * (P * Real.exp R) := by simp
  have h1 : Real.exp (-((d : ℝ) * Real.log P)) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) :=
    (mul_le_mul_of_nonneg_right hDetExp (apply_nonneg _ _)).trans hProdBound
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
  calc w (x j : F) ≤ Real.exp ((d : ℝ) * Real.log P) * ((N : ℝ) * (P * Real.exp R)) := h1
    _ = Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log P) := by
      rw [show ((d : ℝ) + 1) * Real.log P = (d : ℝ) * Real.log P + Real.log P by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hP0, Real.exp_log hNR]
      ring

omit [NumberField F] in
private theorem infinitePlace_coe_pow_mul (v : InfinitePlace F) (S θ : 𝓞 F) (k : ℕ) :
    v ((S ^ k * θ : 𝓞 F) : F) = v (S : F) ^ k * v (θ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]

omit [NumberField F] in
private theorem coe_sum_ringInt {d : ℕ} (s : Fin d → 𝓞 F) :
    ((∑ ρ, s ρ : 𝓞 F) : F) = ∑ ρ, (s ρ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]

end MultiUnitArchHelpers

-- Project 11 · P.M03942 · lines 164–535
set_option maxHeartbeats 1000000 in
theorem multiUnitArchimedeanExistence_of_integerApprox (hC : IntegerApproxRealPlacesSpec) :
    MultiUnitArchimedeanExistence multiUnitArchimedeanCutoff := by
  intro N q d t u hN F _ _ hd B hB fI y _hy c J hc1 hFloor hL hJ
  classical
  have hdPos : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNPos : (0 : ℝ) < N := by linarith
  have hOneLeH : 1 ≤ matrixEntryHouse B := le_max_left _ _
  have hHPos : 0 < matrixEntryHouse B := lt_of_lt_of_le one_pos hOneLeH
  have hdisc : 1 ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hLogDiscr : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hdisc
  have hLogHNonneg : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg hOneLeH
  have hOverDef : integralMatrixOverhead B = 1 + Real.log |(discr F : ℝ)| + Real.log (matrixEntryHouse B) :=
    rfl
  have hOverGe1 : 1 ≤ integralMatrixOverhead B := by linarith
  have hDiscTermEq : discLogBound F d = 16 * ((d : ℝ) + 1) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    simp [discLogBound, discLogScale]
  have hDiscTermLe : discLogBound F d ≤ 16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B := by
    rw [hDiscTermEq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hDiscTermNonneg : 0 ≤ discLogBound F d := by rw [hDiscTermEq]; positivity
  obtain ⟨P, hPDef⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * matrixEntryHouse B ^ N := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hPDef ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hOneLeH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hNLeMul : (N : ℝ) ≤ N * integralMatrixOverhead B := le_mul_of_one_le_right hNPos.le hOverGe1
  have hdLeMul : (d : ℝ) ≤ d * integralMatrixOverhead B := le_mul_of_one_le_right (by linarith) hOverGe1
  have hLogNLe : Real.log N ≤ N * integralMatrixOverhead B := by
    have := Real.log_le_sub_one_of_pos hNPos
    linarith
  have hLogBLe : Real.log (matrixEntryHouse B) ≤ integralMatrixOverhead B := by linarith
  have pd : Real.log d ≤ d * integralMatrixOverhead B := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  have hLogPLe : Real.log P ≤ ((N : ℝ) ^ 2 + N) * integralMatrixOverhead B := by
    have hPLePow : P ≤ ((N : ℝ) * matrixEntryHouse B) ^ N := by
      rw [hPDef, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N)
        (pow_nonneg hHPos.le N)
    have h1 : Real.log P ≤ N * (Real.log N + Real.log (matrixEntryHouse B)) := by
      calc Real.log P ≤ Real.log (((N : ℝ) * matrixEntryHouse B) ^ N) := Real.log_le_log hP0 hPLePow
        _ = N * (Real.log N + Real.log (matrixEntryHouse B)) := by
          rw [Real.log_pow, Real.log_mul hNPos.ne' hHPos.ne']
    have h2 : Real.log N + Real.log (matrixEntryHouse B) ≤ N * integralMatrixOverhead B + integralMatrixOverhead B := by
      linarith
    calc Real.log P ≤ N * (Real.log N + Real.log (matrixEntryHouse B)) := h1
      _ ≤ N * (N * integralMatrixOverhead B + integralMatrixOverhead B) :=
        mul_le_mul_of_nonneg_left h2 hNPos.le
      _ = ((N : ℝ) ^ 2 + N) * integralMatrixOverhead B := by ring
  have hLogPNonneg : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hLogNNonneg : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hLogDNonneg : 0 ≤ Real.log d := Real.log_nonneg hdR
  obtain ⟨Y, hYDef⟩ : ∃ Y : ℝ, Y = Real.log N + ((d : ℝ) + 1) * Real.log P := ⟨_, rfl⟩
  have hYNonneg : 0 ≤ Y := by rw [hYDef]; positivity
  have hYLe : Y ≤ (N + ((d : ℝ) + 1) * ((N : ℝ) ^ 2 + N)) * integralMatrixOverhead B := by
    have := mul_le_mul_of_nonneg_left hLogPLe (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rw [hYDef]
    linarith
  obtain ⟨Z, hZDef⟩ : ∃ Z : ℝ, Z = (minorAuxOverhead N d : ℝ) * integralMatrixOverhead B := ⟨_, rfl⟩
  have hsum : discLogBound F d + Y + Real.log N + Real.log (matrixEntryHouse B) + Real.log d + 2 ≤ Z := by
    have hW : (minorAuxOverhead N d : ℝ) = 16 * ((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * N ^ 2 +
        ((d : ℝ) + 1) * N + 2 * N + d + 3 := by simp [minorAuxOverhead]
    rw [hZDef, hW]
    linarith
  have hZ2 : 2 ≤ Z := by linarith
  set e : ℝ := (frameScaleExponent N q d t : ℝ) with he
  have he1 : 1 ≤ e := by
    have : 1 ≤ frameScaleExponent N q d t := by
      unfold frameScaleExponent
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
    rw [he]
    exact_mod_cast this
  have hScaledZLeJ : 8 * ((N : ℝ) + 1) * (e + 1) * Z ≤ J := by
    have hc : (multiUnitArchimedeanCutoff N q d t u : ℝ) =
        8 * ((N : ℝ) + 1) * (e + 1) * (minorAuxOverhead N d : ℝ) := by
      simp [multiUnitArchimedeanCutoff, he]
    rw [hc] at hJ
    rw [hZDef]
    linarith
  have hNeZNonneg : 0 ≤ (N : ℝ) * e * Z := mul_nonneg (mul_nonneg hNPos.le (by linarith)) (by linarith)
  have heZNonneg : 0 ≤ e * Z := mul_nonneg (by linarith) (by linarith)
  have hNZNonneg : 0 ≤ (N : ℝ) * Z := mul_nonneg hNPos.le (by linarith)
  have hEightNZLeJ : 8 * (N : ℝ) * Z ≤ J := by linarith
  have hTwoEZLeJ : 2 * e * Z ≤ J := by linarith
  have hZLeJ : Z ≤ J := by linarith
  have hJNonneg : 0 ≤ J := by linarith
  have hδ : Z ≤ 1 / (2 * e) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have hInvTwoENonneg : 0 ≤ 1 / (2 * e) := div_nonneg zero_le_one (by linarith)
  have hYLeScaledJ : Y ≤ 1 / (8 * (N : ℝ)) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show Y ≤ Z by linarith) (by linarith : (0 : ℝ) ≤ 8 * N)
    linarith
  set l : ℝ := (frameSeriesShift N q t : ℝ) with hl
  set s : ℝ := (frameOverheadParam N q : ℝ) with hs
  set A : ℝ := (frameHeightScale N q d t : ℝ) with hA
  have hADef : A = 2 * d * N ^ 2 * (l + s) + 1 := by simp [hA, hl, hs, frameHeightScale]
  have hlNonneg : 0 ≤ l := Nat.cast_nonneg _
  have hsGe4 : 4 ≤ s := by
    have : (4 : ℝ) ≤ (frameOverheadParam N q : ℝ) := by
      unfold frameOverheadParam; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (frameLogParam N q), Nat.cast_nonneg (α := ℝ) (frameAuxParam N q)]
    linarith
  have hg : ∀ w, infinitePlaceWeightShift q t (c w) = l * ∑ i, c w i + N * s := fun w => rfl
  have hSumCLeN : ∀ w, ∑ i, c w i ≤ N := fun w => by
    calc ∑ i, c w i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hc1 w i
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hNegLeSumC : ∀ w, -(2 * (d : ℝ) * N * N) ≤ ∑ i, c w i := fun w => by
    calc -(2 * (d : ℝ) * N * N) = ∑ _i : Fin N, -(2 * (d : ℝ) * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i, c w i := Finset.sum_le_sum fun i _ => hFloor w i
  have fN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hNSqLeDNSq : (N : ℝ) ^ 2 ≤ d * (N : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdR
  have hN2' : (N : ℝ) ≤ 2 * d * N ^ 2 := by linarith
  have hDNSqNonneg : 0 ≤ (d : ℝ) * N ^ 2 := by positivity
  have hNMulSumLe : (N : ℝ) * (l + s) ≤ 2 * d * N ^ 2 * (l + s) := mul_le_mul_of_nonneg_right hN2' (by linarith)
  have hlNLe : l * N ≤ l * (2 * d * N ^ 2) := mul_le_mul_of_nonneg_left hN2' hlNonneg
  have hFourDNSqLe : 4 * ((d : ℝ) * N ^ 2) ≤ (d : ℝ) * N ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left hsGe4 hDNSqNonneg
    linarith
  have hDNSqLNonneg : 0 ≤ (d : ℝ) * N ^ 2 * l := mul_nonneg hDNSqNonneg hlNonneg
  have hdNLeDNSq : (d : ℝ) * N ≤ d * N ^ 2 := mul_le_mul_of_nonneg_left fN (by linarith)
  have hNSNonneg : 0 ≤ (N : ℝ) * s := mul_nonneg hNPos.le (by linarith)
  have hA1 : 1 ≤ A := by rw [hADef]; linarith
  have hOneLeASub : ∀ w, 1 ≤ A - infinitePlaceWeightShift q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (hSumCLeN w) hlNonneg
    rw [hg, hADef]
    linarith
  have G2 : ∀ w, 1 ≤ A + infinitePlaceWeightShift q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (hNegLeSumC w) hlNonneg
    rw [hg, hADef]
    linarith
  have hDiffLeTwoASub : ∀ w v,
      infinitePlaceWeightShift q t (c w) - infinitePlaceWeightShift q t (c v) ≤ 2 * A - 1 := fun w v => by
    have h1 := mul_le_mul_of_nonneg_left (hSumCLeN w) hlNonneg
    have h2 := mul_le_mul_of_nonneg_left (hNegLeSumC v) hlNonneg
    rw [hg, hg, hADef]
    linarith
  have hTwoLeTwoAAdd : ∀ w i, 2 ≤ 2 * A + c w i := fun w i => by
    have := hFloor w i
    rw [hADef]
    linarith
  have hJLeASubMulJ : ∀ w, J ≤ (A - infinitePlaceWeightShift q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (hOneLeASub w)) hJNonneg
    linarith
  have hJLeAAddMulJ : ∀ w, J ≤ (A + infinitePlaceWeightShift q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (G2 w)) hJNonneg
    linarith
  have hDiffMulJLe : ∀ w v,
      (infinitePlaceWeightShift q t (c w) - infinitePlaceWeightShift q t (c v)) * J ≤ (2 * A - 1) * J :=
    fun w v => mul_le_mul_of_nonneg_right (hDiffLeTwoASub w v) hJNonneg
  have hTwoJLeMulJ : ∀ w i, 2 * J ≤ (2 * A + c w i) * J :=
    fun w i => mul_le_mul_of_nonneg_right (hTwoLeTwoAAdd w i) hJNonneg
  have hJLeAMulJ : J ≤ A * J := le_mul_of_one_le_left hJNonneg hA1
  have hcard : Fintype.card (InfinitePlace F) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← hd, ← InfinitePlace.sum_mult_eq, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  obtain ⟨num⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨θ, hThetaSpec⟩ := hC d F hd (fun w => Real.exp ((A - infinitePlaceWeightShift q t (c w)) * J))
    (fun w => (Real.exp_pos _).le)
  have hθ : ∀ v : InfinitePlace F,
      |v (θ : F) - Real.exp ((A - infinitePlaceWeightShift q t (c v)) * J)| ≤ Real.exp (discLogBound F d) :=
    fun v => hThetaSpec v
  have hExistsEps : ∀ ρ : Fin d, ∃ x : 𝓞 F, ∀ w : InfinitePlace F,
      |w (x : F) - (if num w = ρ then Real.exp (2 * A * J) else 0)| ≤ Real.exp (discLogBound F d) :=
    fun ρ => hC d F hd _ (fun w => by split_ifs <;> positivity)
  choose epsilonChoice hExistsEps using hExistsEps
  obtain ⟨ε, hEpsDef⟩ : ∃ ε : Fin d → 𝓞 F, ε = fun ρ => if ρ ∈ Set.range num then epsilonChoice ρ else 0 :=
    ⟨_, rfl⟩
  have hEpsZeroOfNotMem : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0 := fun ρ h => by
    simp only [hEpsDef, h, ↓reduceIte]
  have hEpsApprox : ∀ v : InfinitePlace F,
      |v (ε (num v) : F) - Real.exp (2 * A * J)| ≤ Real.exp (discLogBound F d) := fun v => by
    have h := hExistsEps (num v) v
    simp only [↓reduceIte] at h
    simp only [hEpsDef, Set.mem_range_self, ↓reduceIte]
    exact h
  have hε0 : ∀ ρ (v : InfinitePlace F), num v ≠ ρ → v (ε ρ : F) ≤ Real.exp (discLogBound F d) :=
    fun ρ v h => by
    rw [hEpsDef]
    by_cases hρ : ρ ∈ Set.range num
    · simp only [hρ, ↓reduceIte]
      have h2 := hExistsEps ρ v
      simp only [h, ↓reduceIte, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at h2
      exact h2
    · simp only [hρ, ↓reduceIte, map_zero]
      exact (Real.exp_pos _).le
  have hDiscLogLeTwoAJ : discLogBound F d + Real.log d + 2 ≤ 2 * A * J := by linarith
  have hEpsDiagLe : ∀ v : InfinitePlace F, v (ε (num v) : F) ≤ Real.exp (2 * A * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (hEpsApprox v)).1
    exact (by linarith : v (ε (num v) : F) ≤ Real.exp (2 * A * J) + Real.exp (discLogBound F d)).trans
      (exp_add_exp_le_exp_add_one (by linarith))
  have hExpLeEpsDiag : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 1) ≤ v (ε (num v) : F) := fun v => by
    have h := (abs_sub_le_iff.mp (hEpsApprox v)).2
    exact (exp_sub_one_le_exp_sub_exp (b := discLogBound F d) (by linarith)).trans (by linarith)
  have hEpsLe : ∀ ρ (v : InfinitePlace F), v (ε ρ : F) ≤ Real.exp (2 * A * J + 1) := fun ρ v => by
    by_cases h : num v = ρ
    · rw [← h]; exact hEpsDiagLe v
    · exact (hε0 ρ v h).trans (Real.exp_le_exp.mpr (by linarith))
  have hThetaLe : ∀ v : InfinitePlace F,
      v (θ : F) ≤ Real.exp ((A - infinitePlaceWeightShift q t (c v)) * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).1
    exact (by linarith : v (θ : F) ≤ Real.exp ((A - infinitePlaceWeightShift q t (c v)) * J) +
        Real.exp (discLogBound F d)).trans
      (exp_add_exp_le_exp_add_one (by linarith [hJLeASubMulJ v]))
  have hExpLeTheta : ∀ v : InfinitePlace F,
      Real.exp ((A - infinitePlaceWeightShift q t (c v)) * J - 1) ≤ v (θ : F) := fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).2
    exact (exp_sub_one_le_exp_sub_exp (b := discLogBound F d) (by linarith [hJLeASubMulJ v])).trans
      (by linarith)
  have hBEntryLe : ∀ (v : InfinitePlace F) f i j, v (B f i j : F) ≤ matrixEntryHouse B :=
    fun v f i j => (infinitePlace_apply_le_house _ v).trans (house_matrixEntry_le_matrixEntryHouse B f i j)
  have hSumBCoerce : ∀ f i b,
      ((∑ k, B f i k * y b k : 𝓞 F) : F) = evalIntegralForm B f i (fun j => ((y b j : 𝓞 F) : F)) := by
    intro f i b
    simp only [evalIntegralForm, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
  have hyv : ∀ (v : InfinitePlace F) b j, v (y b j : F) ≤ Real.exp (J + Y) := fun v b j => by
    have h := infinitePlace_coord_le_of_matrix_mulVec hd v (B (fI v)) (hB (fI v)) hOneLeH
      (fun v' => hBEntryLe v' (fI v)) (y b) (R := J) (fun i => by
        rw [hSumBCoerce]
        have := mul_le_mul_of_nonneg_right (hc1 v i) hJNonneg
        exact (hL v i b).trans (Real.exp_le_exp.mpr (by linarith))) j
    rw [← hPDef] at h
    exact h.trans (Real.exp_le_exp.mpr (by rw [hYDef]; linarith))
  have hSumEpsLe : ∀ v : InfinitePlace F, v ((∑ ρ, ε ρ : 𝓞 F) : F) ≤ Real.exp (2 * A * J + 1 + Real.log d) :=
    fun v => by
    rw [coe_sum_ringInt]
    calc v (∑ ρ, (ε ρ : F)) ≤ ∑ ρ, v (ε ρ : F) := v.1.sum_le _ _
      _ ≤ ∑ _ρ : Fin d, Real.exp (2 * A * J + 1) := Finset.sum_le_sum fun ρ _ => hEpsLe ρ v
      _ = Real.exp (2 * A * J + 1 + Real.log d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.exp_add (2 * A * J + 1), Real.exp_log (by linarith)]
        ring
  have hExpLeSumEps : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 2) ≤ v ((∑ ρ, ε ρ : 𝓞 F) : F) :=
    fun v => by
    rw [coe_sum_ringInt, ← Finset.add_sum_erase _ _ (Finset.mem_univ (num v))]
    have hOffDiagSumLe : v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F)) ≤
        Real.exp (discLogBound F d + Real.log d) := by
      calc v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
          ≤ ∑ ρ ∈ Finset.univ.erase (num v), v (ε ρ : F) := v.1.sum_le _ _
        _ ≤ ∑ _ρ ∈ Finset.univ.erase (num v), Real.exp (discLogBound F d) :=
            Finset.sum_le_sum fun ρ hρ => hε0 ρ v (Finset.ne_of_mem_erase hρ).symm
        _ ≤ d * Real.exp (discLogBound F d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := num v)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ = Real.exp (discLogBound F d + Real.log d) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    have h3 := infinitePlace_sub_le_add v (ε (num v) : F) (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
    have h4 := exp_sub_one_le_exp_sub_exp (a := 2 * A * J - 1) (b := discLogBound F d + Real.log d) (by linarith)
    rw [show 2 * A * J - 1 - 1 = 2 * A * J - 2 by ring] at h4
    linarith [hExpLeEpsDiag v]
  have hProdPlaceEq : ∀ v : InfinitePlace F,
      v (((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ : 𝓞 F) : F) =
        v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ frameScaleExponent N q d t * v (θ : F) :=
    fun v => infinitePlace_coe_pow_mul v _ _ _
  have hProdPlacePos : ∀ v : InfinitePlace F,
      0 < v (((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ : 𝓞 F) : F) := fun v => by
    rw [hProdPlaceEq]
    exact mul_pos (pow_pos ((Real.exp_pos _).trans_le (hExpLeSumEps v)) _)
      ((Real.exp_pos _).trans_le (hExpLeTheta v))
  refine ⟨num, ε, θ, ⟨num.injective, hEpsZeroOfNotMem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro b i
    refine ringIntLogHouse_le_of_forall_infinitePlace (mul_nonneg (by positivity) hJNonneg)
      fun v => (hyv v b i).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  · intro ρ
    refine ringIntLogHouse_le_of_forall_infinitePlace (mul_nonneg (by linarith) hJNonneg)
      fun v => (hEpsLe ρ v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  · refine ringIntLogHouse_le_of_forall_infinitePlace (mul_nonneg (by linarith) hJNonneg)
      fun v => (hThetaLe v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith [hJLeAAddMulJ v])
  · intro w i b
    refine ringIntLogHouse_le_of_forall_infinitePlace (mul_nonneg (by linarith [hTwoLeTwoAAdd w i]) hJNonneg)
      fun v => ?_
    rw [infinitePlace_coe_mul, hSumBCoerce]
    by_cases hvw : v = w
    · subst hvw
      calc v (ε (num v) : F) * v (evalIntegralForm B (fI v) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (2 * A * J + 1) * Real.exp (c v i * J) :=
            mul_le_mul (hEpsDiagLe v) (hL v i b) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have hne : num v ≠ num w := fun h => hvw (num.injective h)
      calc v (ε (num w) : F) * v (evalIntegralForm B (fI w) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (discLogBound F d) * ((N : ℝ) * matrixEntryHouse B * Real.exp (J + Y)) :=
            mul_le_mul (hε0 _ v hne)
              (infinitePlace_evalIntegralForm_le B (fI w) i v (y b) hHPos.le
                (fun j => hBEntryLe v _ i j) (fun j => hyv v b j))
              (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (discLogBound F d + Real.log N + Real.log (matrixEntryHouse B) + (J + Y)) := by
            simp only [Real.exp_add, Real.exp_log hNPos, Real.exp_log hHPos]; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hTwoJLeMulJ w i])
  · intro w
    refine ringIntLogHouse_le_of_forall_infinitePlace (mul_nonneg (by linarith [hOneLeASub w]) hJNonneg)
      fun v => ?_
    rw [infinitePlace_coe_mul]
    by_cases hvw : v = w
    · subst hvw
      calc v (ε (num v) : F) * v (θ : F)
          ≤ Real.exp (2 * A * J + 1) * Real.exp ((A - infinitePlaceWeightShift q t (c v)) * J + 1) :=
            mul_le_mul (hEpsDiagLe v) (hThetaLe v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have hne : num v ≠ num w := fun h => hvw (num.injective h)
      calc v (ε (num w) : F) * v (θ : F)
          ≤ Real.exp (discLogBound F d) * Real.exp ((A - infinitePlaceWeightShift q t (c v)) * J + 1) :=
            mul_le_mul (hε0 _ v hne) (hThetaLe v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [hDiffMulJLe w v]
  · have hee : 1 / (2 * e) * e = 1 / 2 := by field_simp
    have hHalfJ : 1 / (2 * e) * e * J = J / 2 := by rw [hee]; ring
    have heLogLe : e * (1 + Real.log d) ≤ e * Z := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine ringIntLogHouse_le_of_forall_infinitePlace
      (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hJNonneg) fun v => ?_
    rw [hProdPlaceEq]
    have hThetaLeExpTwoAJ : v (θ : F) ≤ Real.exp (2 * A * J) :=
      (hThetaLe v).trans (Real.exp_le_exp.mpr (by linarith [hJLeAAddMulJ v]))
    calc v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ frameScaleExponent N q d t * v (θ : F)
        ≤ Real.exp (2 * A * J + 1 + Real.log d) ^ frameScaleExponent N q d t * Real.exp (2 * A * J) :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (hSumEpsLe v) _) hThetaLeExpTwoAJ
            (apply_nonneg _ _) (by positivity)
      _ = Real.exp (e * (2 * A * J + 1 + Real.log d) + 2 * A * J) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · intro h0
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hpos := hProdPlacePos v
    rw [h0] at hpos
    simp at hpos
  · have hnorm : |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ) : ℝ)| =
        ∏ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ : 𝓞 F) : F) ^ v.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]
    have hLogProdLower : ∀ v : InfinitePlace F,
        (2 * A * J - 2) * e + ((A - infinitePlaceWeightShift q t (c v)) * J - 1) ≤
          Real.log (v (((∑ ρ, ε ρ) ^ frameScaleExponent N q d t * θ : 𝓞 F) : F)) := fun v => by
      have hs0 := (Real.exp_pos _).trans_le (hExpLeSumEps v)
      have hThetaPos := (Real.exp_pos _).trans_le (hExpLeTheta v)
      rw [hProdPlaceEq, Real.log_mul (pow_pos hs0 _).ne' hThetaPos.ne', Real.log_pow, ← he]
      have h1 : 2 * A * J - 2 ≤ Real.log (v ((∑ ρ, ε ρ : 𝓞 F) : F)) :=
        (Real.le_log_iff_exp_le hs0).mpr (hExpLeSumEps v)
      have h2 : (A - infinitePlaceWeightShift q t (c v)) * J - 1 ≤ Real.log (v (θ : F)) :=
        (Real.le_log_iff_exp_le hThetaPos).mpr (hExpLeTheta v)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ e)
      linarith
    have hSumMultEqD : (∑ v : InfinitePlace F, (v.mult : ℝ)) = d := by
      rw [← hd]
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ v : InfinitePlace F,
        (v.mult : ℝ) * ((2 * A * J - 2) * e + ((A - infinitePlaceWeightShift q t (c v)) * J - 1)) =
        ((2 * A * J - 2) * e + A * J - 1 - N * s * J) * ∑ v : InfinitePlace F, (v.mult : ℝ)
          - l * J * ∑ v : InfinitePlace F, ∑ i, (v.mult : ℝ) * c v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hg]
      ring
    have hTwoEAddOneLeJ : 2 * e + 1 ≤ J := by
      have := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ 2 * e)
      linarith
    have hdTwoEAddOneLe : (d : ℝ) * (2 * e + 1) ≤ d * J :=
      mul_le_mul_of_nonneg_left hTwoEAddOneLeJ (by linarith)
    rw [hnorm, Real.log_prod (fun v _ => (pow_pos (hProdPlacePos v) _).ne')]
    simp only [Real.log_pow]
    calc _ ≤ ∑ v : InfinitePlace F,
            (v.mult : ℝ) * ((2 * A * J - 2) * e + ((A - infinitePlaceWeightShift q t (c v)) * J - 1)) := by
          rw [hsplit, hSumMultEqD]; linarith
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hLogProdLower v) (Nat.cast_nonneg _)

-- Project 11 · P.M03942 · lines 537–538
theorem multiUnitArchimedeanExistence : MultiUnitArchimedeanExistence multiUnitArchimedeanCutoff :=
  multiUnitArchimedeanExistence_of_integerApprox integerApproxRealPlacesSpec

/-! ## House Bounds for Maximal Minors and Multi-Unit Minor Existence (`P.M89876`) -/

section MinorHouseBounds

variable {F : Type} [Field F] [NumberField F]

-- Project 11 · P.M89876 · lines 14–61
theorem house_prod_le_prod_house {ι : Type*} (s : Finset ι) (f : ι → F) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem house_det_le_factorial_mul_pow {m : ℕ} (M : Matrix (Fin m) (Fin m) F) (E : ℝ)
    (hE : ∀ i j, house (M i j) ≤ E) :
    house M.det ≤ m.factorial * E ^ m := by
  rw [Matrix.det_apply']
  calc house (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin m), house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i) :=
        house_sum_le_sum_house _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), E ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hε : house ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
          rw [house_intCast]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc house (((Equiv.Perm.sign σ : ℤ) : F) * ∏ i, M (σ i) i)
            ≤ house ((Equiv.Perm.sign σ : ℤ) : F) * house (∏ i, M (σ i) i) := house_mul_le _ _
          _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact house_prod_le_prod_house _ _
          _ ≤ ∏ _i : Fin m, E := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => hE _ _
          _ = E ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = m.factorial * E ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

omit [NumberField F] in
theorem coe_signedMaximalMinor {N : ℕ} (y : Fin (N - 1) → Fin N → 𝓞 F) (j : Fin N) :
    ((signedMaximalMinor y j : 𝓞 F) : F) = signedMaximalMinor (fun b i => ((y b i : 𝓞 F) : F)) j := by
  simp only [signedMaximalMinor, RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_neg, map_one,
    RingHom.map_det]
  rfl

theorem house_signedMaximalMinor_le {N : ℕ} (y : Fin (N - 1) → Fin N → F) (E : ℝ)
    (hE : ∀ b i, house (y b i) ≤ E) (j : Fin N) :
    house (signedMaximalMinor y j) ≤ (N - 1).factorial * E ^ (N - 1) := by
  have h1 : house ((-1 : F) ^ (j : ℕ)) = 1 := by
    have : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
    rw [house_pow, this, one_pow]
  unfold signedMaximalMinor
  calc house ((-1 : F) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skipIndex j i)))
      ≤ house ((-1 : F) ^ (j : ℕ)) *
          house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skipIndex j i))) :=
        house_mul_le _ _
    _ = house (Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skipIndex j i))) := by
        rw [h1, one_mul]
    _ ≤ _ := house_det_le_factorial_mul_pow _ E fun b i => hE b _

end MinorHouseBounds

-- Project 11 · P.M89876 · lines 65–275
theorem multiUnitMinorExistence_of_specs (hMN : CofactorProportionalSpec)
    (hPair : TwoCoordHeightSpec) (hP : TwoTermGcdReductionSpec) :
    MultiUnitMinorExistence minorCutoff := by
  intro N q d t u hN F _ _ hd B y hy J hyH hJ ξ hξ hDot hXi
  have hcoe : ∀ j, ((signedMaximalMinor y j : 𝓞 F) : F) =
      signedMaximalMinor (fun b i => ((y b i : 𝓞 F) : F)) j := coe_signedMaximalMinor y
  obtain ⟨μ, hμ, hCoordScale⟩ := hMN N F hN (fun b i => ((y b i : 𝓞 F) : F)) hy ξ hξ hDot
  obtain ⟨X, hX⟩ : ∃ X : Fin N → F, X = signedMaximalMinor (fun b i => ((y b i : 𝓞 F) : F)) := ⟨_, rfl⟩
  rw [← hX] at hCoordScale
  have hCoeEqX : ∀ j, ((signedMaximalMinor y j : 𝓞 F) : F) = X j := fun j => by rw [hcoe, hX]
  have hXEqSmul : X = μ • ξ := funext fun j => by simp [hCoordScale j]
  have hXNeZero : X ≠ 0 := by rw [hXEqSmul]; exact smul_ne_zero hμ hξ
  have hHeightXEq : affineHeight X = affineHeight ξ := by
    rw [hXEqSmul]; exact cs_affineHeight_smul ξ hμ
  obtain ⟨j₁, j₂, hj, hX1, hPairProp⟩ := hPair N F hN X hXNeZero
  have hMinorNeZero : signedMaximalMinor y j₁ ≠ 0 :=
    fun h => hX1 (by simpa [h] using (hCoeEqX j₁).symm)
  obtain ⟨a, cc, g, s₀, t₀, M₀, s, hsLe, hM0NeZero, hM0Log, hr1, hRelSecond, hBezout, hcc, hPolyWitness,
      hg, hnorm⟩ :=
    hP d F hd (signedMaximalMinor y j₁) (signedMaximalMinor y j₂) hMinorNeZero
  have hPairVecEq : (![((signedMaximalMinor y j₁ : 𝓞 F) : F), ((signedMaximalMinor y j₂ : 𝓞 F) : F)] :
      Fin 2 → F) = ![X j₁, X j₂] := by
    rw [hCoeEqX, hCoeEqX]
  obtain ⟨H, hH⟩ : ∃ H, H = affineHeight (![X j₁, X j₂] : Fin 2 → F) := ⟨_, rfl⟩
  rw [hPairVecEq, ← hH] at hPolyWitness hnorm
  rw [← hH] at hPairProp
  obtain ⟨S, hS⟩ : ∃ S, S = discLogBound F d := ⟨_, rfl⟩
  rw [← hS] at hPolyWitness hnorm hg hM0Log
  have hdPos : 0 < d := by rw [← hd]; exact Module.finrank_pos
  have hdGe1 : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := cs_log_abs_discr_nonneg
  have hLogMaxNonneg : 0 ≤ Real.log (matrixEntryHouse B) := Real.log_nonneg (le_max_left _ _)
  have hOneLeOver : 1 ≤ integralMatrixOverhead B := by unfold integralMatrixOverhead; linarith
  have hA : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
  have hU : (1 : ℝ) ≤ (u : ℝ) + 1 := by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; linarith
  have hS0 : 0 ≤ S := by
    rw [hS]; unfold discLogBound; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hSUpper : S ≤ 16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B := by
    rw [hS]; unfold discLogBound discLogScale integralMatrixOverhead; push_cast
    have h0 : (0 : ℝ) ≤ 16 * ((d : ℝ) + 1) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left
      (show 1 + Real.log |(discr F : ℝ)| ≤ 1 + Real.log |(discr F : ℝ)| + Real.log (matrixEntryHouse B)
        by linarith) h0
    linarith
  have hc : ((minorCutoff N q d t u : ℕ) : ℝ) =
      2 * (N.factorial : ℝ) + 64 * (((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N) := by
    unfold minorCutoff; push_cast; ring
  rw [hc] at hJ
  obtain ⟨P, hP'⟩ : ∃ P : ℝ, P = ((d : ℝ) + 1) ^ 3 * ((u : ℝ) + 1) * N := ⟨_, rfl⟩
  rw [← hP'] at hJ
  have hfac : (1 : ℝ) ≤ N.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero N)
  have hDSuccSqLeP : ((d : ℝ) + 1) ^ 2 ≤ P := by
    rw [hP']
    have h1 : ((d : ℝ) + 1) ^ 2 * 1 ≤ ((d : ℝ) + 1) ^ 2 * (((d : ℝ) + 1) * (((u : ℝ) + 1) * N)) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hA
        (one_le_mul_of_one_le_of_one_le hU (by linarith))) (by positivity)
    calc ((d : ℝ) + 1) ^ 2 = ((d : ℝ) + 1) ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := h1
      _ = _ := by ring
  have hP0 : 0 ≤ P := le_trans (by positivity) hDSuccSqLeP
  have hJPos : 0 < J := by
    have h1 := mul_le_mul (show (2 : ℝ) ≤ 2 * N.factorial + 64 * P by linarith) hOneLeOver (by norm_num)
      (by linarith)
    linarith
  have hm1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hProductLeP : (d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ P := by
    rw [hP']
    have h1 : (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) ^ 3 :=
      calc (d : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have h2 : ((u : ℝ) + 1) * ((N : ℝ) - 1) ≤ ((u : ℝ) + 1) * N :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ ((d : ℝ) + 1) ^ 3 * (((u : ℝ) + 1) * N) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hProductLeJ : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤ J := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) ≤
        4 * d * (16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B) * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      gcongr
    have h2 : 4 * (d : ℝ) * (16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B) *
        (((u : ℝ) + 1) * ((N : ℝ) - 1)) =
        64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) * integralMatrixOverhead B := by
      ring
    have h3 : 64 * ((d : ℝ) * ((d : ℝ) + 1) ^ 2 * (((u : ℝ) + 1) * ((N : ℝ) - 1))) *
        integralMatrixOverhead B ≤ 64 * P * integralMatrixOverhead B := by gcongr
    have h4 : 0 ≤ 2 * (N.factorial : ℝ) * integralMatrixOverhead B := by positivity
    linarith
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (1 + 1 / (8 * (N : ℝ))) * J := ⟨_, rfl⟩
  have hYNonneg : 0 ≤ Y := by rw [hY]; exact mul_nonneg (by positivity) hJPos.le
  obtain ⟨logBound, hLogBoundDef⟩ :
      ∃ logBound : ℝ, logBound = Real.log ((N - 1).factorial : ℝ) + ((N - 1 : ℕ) : ℝ) * Y := ⟨_, rfl⟩
  have hOneLeFactorial : (1 : ℝ) ≤ ((N - 1).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hLogBoundNonneg : 0 ≤ logBound := by
    rw [hLogBoundDef]; exact add_nonneg (Real.log_nonneg hOneLeFactorial) (mul_nonneg (Nat.cast_nonneg _) hYNonneg)
  have hHouseYBound : ∀ b i, house (((y b i : 𝓞 F) : F)) ≤ Real.exp Y := fun b i => by
    have h1 := hyH b i
    rw [← hY] at h1
    unfold ringIntLogHouse at h1
    calc house (((y b i : 𝓞 F) : F)) ≤ max 1 (house (((y b i : 𝓞 F) : F))) := le_max_right _ _
      _ = Real.exp (Real.log (max 1 (house (((y b i : 𝓞 F) : F))))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
      _ ≤ Real.exp Y := Real.exp_le_exp.2 h1
  have hHouseXBound : ∀ j, house (X j) ≤ Real.exp logBound := fun j => by
    rw [hX]
    refine (house_signedMaximalMinor_le _ _ hHouseYBound j).trans (le_of_eq ?_)
    rw [hLogBoundDef, Real.exp_add, Real.exp_log (by linarith), ← Real.exp_nat_mul]
  have hlh : ∀ j, ringIntLogHouse (signedMaximalMinor y j) ≤ logBound := fun j => by
    unfold ringIntLogHouse
    rw [hCoeEqX]
    calc Real.log (max 1 (house (X j))) ≤ Real.log (max 1 (Real.exp logBound)) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl (hHouseXBound j))
      _ = logBound := by rw [max_eq_right (Real.one_le_exp hLogBoundNonneg), Real.log_exp]
  have hHLeLogBound : H ≤ logBound := by
    rw [hH]
    refine cs_affineHeight_le_of_integral_house (fun h => hX1 (by simpa using congrFun h 0)) ?_ ?_
    · intro k
      fin_cases k
      · show IsIntegral ℤ (X j₁)
        exact hCoeEqX j₁ ▸ RingOfIntegers.isIntegral_coe (signedMaximalMinor y j₁)
      · show IsIntegral ℤ (X j₂)
        exact hCoeEqX j₂ ▸ RingOfIntegers.isIntegral_coe (signedMaximalMinor y j₂)
    · intro k
      fin_cases k
      · exact hHouseXBound j₁
      · exact hHouseXBound j₂
  have E2 : logBound + S ≤ N * J := by
    have h1 : Real.log ((N - 1).factorial : ℝ) ≤ N.factorial := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hOneLeFactorial)
      have h2 : ((N - 1).factorial : ℝ) ≤ N.factorial := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le N 1)
      linarith
    have h2 : ((N - 1 : ℕ) : ℝ) * Y ≤ ((N : ℝ) - 7 / 8) * J := by
      rw [hY, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      have h3 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) ≤ (N : ℝ) - 7 / 8 := by
        have h4 : ((N : ℝ) - 1) / (8 * N) ≤ 1 / 8 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have h5 : ((N : ℝ) - 1) * (1 + 1 / (8 * (N : ℝ))) = (N : ℝ) - 1 + ((N : ℝ) - 1) / (8 * N) := by
          rw [mul_add, mul_one, mul_one_div]
        linarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 hJPos.le
    have h3 : (N.factorial : ℝ) + 16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B ≤ 7 / 8 * J := by
      have h4 : (N.factorial : ℝ) ≤ N.factorial * integralMatrixOverhead B :=
        le_mul_of_one_le_right (by positivity) hOneLeOver
      have h5 : 16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B ≤ 16 * P * integralMatrixOverhead B := by
        gcongr
      have hFacMulNonneg : 0 ≤ (N.factorial : ℝ) * integralMatrixOverhead B := by positivity
      have h7 : 0 ≤ P * integralMatrixOverhead B := mul_nonneg hP0 (by linarith)
      linarith
    rw [hLogBoundDef]
    linarith
  have hJStrictUpper : J < ((u : ℝ) + 1) * ((N : ℝ) - 1) * H := by
    rw [hHeightXEq.symm] at hXi
    have h1 : J / ((u : ℝ) + 1) < ((N : ℝ) - 1) * H := lt_of_lt_of_le hXi hPairProp
    rw [div_lt_iff₀ (by linarith)] at h1
    linarith
  have hFourDSLeH : 4 * d * S ≤ H := by
    have h1 : 4 * d * S * (((u : ℝ) + 1) * ((N : ℝ) - 1)) < H * (((u : ℝ) + 1) * ((N : ℝ) - 1)) := by
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_right h1 (by positivity))
  have hSLeDiv : S ≤ H / (4 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwb : (N : ℝ) + 1 ≤ frameLargeWeightBound N q d t := by
    have : N + 1 ≤ frameLargeWeightBound N q d t := by unfold frameLargeWeightBound; omega
    exact_mod_cast this
  have hDivJMulJ : H / J * J = H := div_mul_cancel₀ H hJPos.ne'
  have hsize : ∀ x ∈ [a, cc, s₀, t₀],
      ringIntLogHouse x ≤ (1 + 1 / (4 * (d : ℝ))) * (H / J) * J := fun x hx => by
    rw [mul_assoc, hDivJMulJ]
    have h1 := hPolyWitness x hx
    have h2 : (1 + 1 / (4 * (d : ℝ))) * H = H + H / (4 * d) := by ring
    linarith
  have hListHeightBound : ∀ x ∈ [a, cc, s₀, t₀],
      ringIntLogHouse x ≤ (frameLargeWeightBound N q d t : ℝ) * J := fun x hx => by
    have h1 := hPolyWitness x hx
    have h2 := mul_le_mul_of_nonneg_right hwb hJPos.le
    linarith
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hr1
    exact mul_ne_zero (Int.cast_ne_zero.2 hM0NeZero) hMinorNeZero hr1
  refine ⟨j₁, j₂, s, M₀, a, cc, g, s₀, t₀, H / J, ?_⟩
  exact
    { jNe := hj
      shiftLe := hsLe
      m0NeZero := hM0NeZero
      m0Height := by
        rw [hc, ← hP']
        have h1 : 16 * ((d : ℝ) + 1) ^ 2 * integralMatrixOverhead B ≤ 16 * P * integralMatrixOverhead B := by
          gcongr
        have h2 : 0 ≤ (N.factorial : ℝ) * integralMatrixOverhead B := by positivity
        have h3 : 0 ≤ P * integralMatrixOverhead B := mul_nonneg hP0 (by linarith)
        linarith
      firstMinorEq := hr1
      combMinorEq := hRelSecond
      bezoutEq := hBezout
      gNeZero := hg0
      ccNeZero := hcc
      h_pos := by
        rw [show ((u : ℝ) + 1) * ((N : ℝ) - 1) * (H / J) = ((u : ℝ) + 1) * ((N : ℝ) - 1) * H / J by ring,
          one_lt_div hJPos]
        exact hJStrictUpper
      h_le := by rw [div_le_iff₀ hJPos]; linarith
      aHeight := hsize a (by simp)
      ccHeight := hsize cc (by simp)
      gHeight := by
        have := max_le (hlh j₁) (hlh j₂)
        linarith
      s0Height := hListHeightBound s₀ (by simp)
      t0Height := hListHeightBound t₀ (by simp)
      norm := by
        rw [mul_assoc, hDivJMulJ]
        have := mul_le_mul_of_nonneg_right hdGe1 hS0
        linarith }

/-! ## Multi-Unit Explicit Cutoff Computability Statement (`P.M80373`) -/

-- Project 11 · P.M80373 · lines 8–11
def multiUnitExplicitCutoff : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  multiUnitWitnessCutoff multiUnitArchimedeanCutoff multiUnitFinitePlaceCutoff minorCutoff

def MultiUnitExplicitCutoffComputable : Prop :=
  Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
    multiUnitExplicitCutoff p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

/-! ## Minkowski Integral Vector Scaling (`P.M11485`) -/

namespace MinkowskiScaling

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M11485 · lines 14–47
theorem one_le_abs_discr : 1 ≤ |(discr K : ℝ)| := by
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)

def unitMinkowskiBound (K : Type) [Field K] [NumberField K] : ℝ := (minkowskiBound K 1).toReal

def minkowskiScalingFactor (K : Type) [Field K] [NumberField K] : ℝ :=
  (unitMinkowskiBound K + 1) / (convexBodyLTFactor K : ℝ)

theorem unitMinkowskiBound_eq : unitMinkowskiBound K =
    (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by
  rw [unitMinkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, Int.norm_eq_abs]

theorem unitMinkowskiBound_le : unitMinkowskiBound K ≤ 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by
  rw [unitMinkowskiBound_eq]
  have h1 : (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces K * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K
      ≤ 1 * √|(discr K : ℝ)| * 2 ^ Module.finrank ℚ K := by gcongr
    _ = 2 ^ Module.finrank ℚ K * √|(discr K : ℝ)| := by ring

theorem unitMinkowskiBound_nonneg : 0 ≤ unitMinkowskiBound K := ENNReal.toReal_nonneg

theorem convexBodyLTFactor_pos : 0 < (convexBodyLTFactor K : ℝ) := by
  have := convexBodyLTFactor_ne_zero K
  positivity

theorem minkowskiScalingFactor_pos : 0 < minkowskiScalingFactor K := by
  unfold minkowskiScalingFactor
  have := convexBodyLTFactor_pos (K := K)
  have := unitMinkowskiBound_nonneg (K := K)
  positivity

-- Project 11 · P.M11485 · lines 49–87
theorem minkowskiScalingFactor_le_exp : minkowskiScalingFactor K ≤
    Real.exp (((Module.finrank ℚ K : ℝ) + 1) * (1 + Real.log |(discr K : ℝ)|)) := by
  have hD1 := one_le_abs_discr (K := K)
  set D := |(discr K : ℝ)| with hD
  set e := Module.finrank ℚ K with he
  have hfac : (1 : ℝ) ≤ (convexBodyLTFactor K : ℝ) := by
    exact_mod_cast one_le_convexBodyLTFactor K
  have hm0 := unitMinkowskiBound_nonneg (K := K)
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hsq : √D ≤ D := by
    calc √D ≤ √(D ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = D := Real.sqrt_sq (by linarith)
  have hp : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h1 : minkowskiScalingFactor K ≤ unitMinkowskiBound K + 1 := div_le_self (by linarith) hfac
  have h2 : unitMinkowskiBound K + 1 ≤ 2 ^ (e + 1) * D := by
    have := unitMinkowskiBound_le (K := K)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 ^ e)]
  have h3 : (2 : ℝ) ^ (e + 1) ≤ Real.exp ((e : ℝ) + 1) := by
    have hTwoLeExp : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    calc (2 : ℝ) ^ (e + 1) ≤ Real.exp 1 ^ (e + 1) := pow_le_pow_left₀ (by norm_num) hTwoLeExp _
      _ = Real.exp ((e : ℝ) + 1) := by
          rw [← Real.exp_nat_mul]
          push_cast
          ring_nf
  have h4 : D ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
    calc D = Real.exp (Real.log D) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (((e : ℝ) + 1) * Real.log D) := by
          apply Real.exp_le_exp.mpr
          have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
          nlinarith
  calc minkowskiScalingFactor K ≤ 2 ^ (e + 1) * D := h1.trans h2
    _ ≤ Real.exp ((e : ℝ) + 1) * Real.exp (((e : ℝ) + 1) * Real.log D) :=
        mul_le_mul h3 h4 (by linarith) (Real.exp_pos _).le
    _ = Real.exp (((e : ℝ) + 1) * (1 + Real.log D)) := by
        rw [← Real.exp_add]
        ring_nf

-- Project 11 · P.M11485 · lines 89–189
theorem minkowskiBound_eq_absNorm_mul_one (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    minkowskiBound K I = ENNReal.ofReal
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        minkowskiBound K 1 := by
  unfold minkowskiBound
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp [mul_assoc]

theorem fractionalIdeal_absNorm_pos (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    0 < (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    (map_ne_zero _).mpr I.ne_zero
  have h2 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)
  have : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
    lt_of_le_of_ne h2 (Ne.symm h1)
  exact_mod_cast this

theorem exists_ne_zero_mem_ideal_lt_of_volume (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (f : InfinitePlace K → NNReal)
    (h : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (unitMinkowskiBound K + 1) ≤ (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      ∀ w : InfinitePlace K, w a < f w := by
  apply exists_ne_zero_mem_ideal_lt
  rw [minkowskiBound_eq_absNorm_mul_one, convexBodyLT_volume]
  have hfin : minkowskiBound K 1 = ENNReal.ofReal (unitMinkowskiBound K) :=
    (ENNReal.ofReal_toReal (minkowskiBound_lt_top K 1).ne).symm
  have hN := fractionalIdeal_absNorm_pos I
  rw [hfin, ← ENNReal.ofReal_mul hN.le]
  rw [show (convexBodyLTFactor K : ENNReal) * ((∏ w, f w ^ w.mult : NNReal) : ENNReal) =
      ENNReal.ofReal ((convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult) by
    rw [show (convexBodyLTFactor K : ℝ) * ∏ w, (f w : ℝ) ^ w.mult =
        ((convexBodyLTFactor K * ∏ w, f w ^ w.mult : NNReal) : ℝ) by push_cast; ring,
      ENNReal.ofReal_coe_nnreal]
    simp [ENNReal.coe_mul, convexBodyLTFactor]]
  have hlt : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      unitMinkowskiBound K <
      (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
        (unitMinkowskiBound K + 1) := by nlinarith
  rw [ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt' h (lt_of_le_of_lt (by
    have := unitMinkowskiBound_nonneg (K := K); positivity) hlt))]
  exact lt_of_lt_of_le hlt h

theorem exists_ne_zero_mem_ideal_weighted_lt (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ)
    (g : InfinitePlace K → ℝ) (hg : ∀ w, 0 < g w) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧ ∀ w : InfinitePlace K,
      w a * g w < (minkowskiScalingFactor K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
          ∏ w, g w ^ w.mult) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  set X := minkowskiScalingFactor K *
    (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      ∏ w, g w ^ w.mult with hX
  have hN := fractionalIdeal_absNorm_pos I
  have hK := minkowskiScalingFactor_pos (K := K)
  have hG : 0 < ∏ w, g w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hg w) _)
  have hXPos : 0 < X := mul_pos (mul_pos hK hN) hG
  set ρ := X ^ ((Module.finrank ℚ K : ℝ)⁻¹) with hρDef
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hXPos _
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hRhoPow : ρ ^ Module.finrank ℚ K = X := Real.rpow_inv_natCast_pow hXPos.le hd
  have hNormMul : (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) *
      (unitMinkowskiBound K + 1) ≤
      (convexBodyLTFactor K : ℝ) * ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult := by
    have hProdEq : ∏ w, (((ρ / g w).toNNReal : NNReal) : ℝ) ^ w.mult =
        minkowskiScalingFactor K *
          (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
      simp_rw [Real.coe_toNNReal _ (div_pos hρ (hg _)).le, div_pow]
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hRhoPow, hX]
      field_simp
    rw [hProdEq]
    apply le_of_eq
    have := convexBodyLTFactor_pos (K := K)
    unfold minkowskiScalingFactor
    field_simp
  obtain ⟨a, ha, ha0, hw⟩ := exists_ne_zero_mem_ideal_lt_of_volume I (fun w => (ρ / g w).toNNReal) hNormMul
  refine ⟨a, ha, ha0, fun w => ?_⟩
  have := hw w
  rw [Real.coe_toNNReal _ (div_pos hρ (hg w)).le] at this
  rwa [lt_div_iff₀ (hg w)] at this

theorem exists_ne_zero_mem_ideal_norm_le (I : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
    ∃ a ∈ (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K), a ≠ 0 ∧
      |((Algebra.norm ℚ a : ℚ) : ℝ)| ≤ minkowskiScalingFactor K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) := by
  obtain ⟨a, ha, ha0, hw⟩ := exists_ne_zero_mem_ideal_weighted_lt I (fun _ => 1) (fun _ => one_pos)
  refine ⟨a, ha, ha0, ?_⟩
  simp only [one_pow, Finset.prod_const_one, mul_one] at hw
  have hN := fractionalIdeal_absNorm_pos I
  have hK := minkowskiScalingFactor_pos (K := K)
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have h1 : ∏ w : InfinitePlace K, w a ^ w.mult ≤
      ∏ w : InfinitePlace K, ((minkowskiScalingFactor K *
        (FractionalIdeal.absNorm (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ)) ^
          ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w a) _)
      (fun w _ => pow_le_pow_left₀ (apply_nonneg w a) (hw w).le _)
  rw [InfinitePlace.prod_eq_abs_norm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
    Real.rpow_inv_natCast_pow (mul_pos hK hN).le hd] at h1
  rw [← Rat.cast_abs]
  exact h1

-- Project 11 · P.M11485 · lines 191–339
theorem mem_spanFinset_iff_exists_sum_smul {n : ℕ} (x : Fin n → K) (z : K) :
    z ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ↔
      ∃ c : Fin n → 𝓞 K, ∑ i, c i • x i = z := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  show z ∈ Submodule.span (𝓞 K) (x '' ↑(Finset.univ : Finset (Fin n))) ↔ _
  rw [Finset.coe_univ, Set.image_univ]

theorem apply_mem_spanFinset {n : ℕ} (x : Fin n → K) (i : Fin n) :
    x i ∈ FractionalIdeal.spanFinset (𝓞 K) Finset.univ x :=
  (mem_spanFinset_iff_exists_sum_smul x _).2 ⟨Pi.single i 1, by simp [Pi.single_apply]⟩

theorem spanFinset_ne_zero {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    FractionalIdeal.spanFinset (𝓞 K) Finset.univ x ≠ 0 := by
  rw [Ne, FractionalIdeal.spanFinset_eq_zero]
  intro h
  exact hx (funext fun i => h i (Finset.mem_univ i))

omit [NumberField K] in
theorem infiniteNorm_pos' {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (hx : x ≠ 0) :
    0 < infiniteNorm w x :=
  cs_infiniteNorm_pos w hx

omit [NumberField K] in
theorem infiniteNorm_smul' {n : ℕ} (w : InfinitePlace K) (x : Fin n → K) (t : K) :
    infiniteNorm w (t • x) = w t * infiniteNorm w x :=
  cs_infiniteNorm_smul w x t

theorem finiteNorm_smul' {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (t : K) :
    finiteNorm v (t • x) = v t * finiteNorm v x :=
  cs_finiteNorm_smul v x t

theorem finiteNorm_nonneg' {n : ℕ} (v : FinitePlace K) (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  cs_finiteNorm_nonneg v x

theorem le_finiteNorm' {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (i : Fin n) :
    v (x i) ≤ finiteNorm v x :=
  cs_le_finiteNorm v x i

theorem finitePlace_coe_le_one (v : FinitePlace K) (c : 𝓞 K) :
    v (algebraMap (𝓞 K) K c) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one K v.maximalIdeal c

theorem finitePlace_sum_smul_le {n : ℕ} (v : FinitePlace K) (x : Fin n → K) (c : Fin n → 𝓞 K) :
    v (∑ i, c i • x i) ≤ finiteNorm v x := by
  classical
  have key : ∀ s : Finset (Fin n), v (∑ i ∈ s, c i • x i) ≤ finiteNorm v x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [finiteNorm_nonneg']
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      refine le_trans (FinitePlace.add_le v _ _) (max_le ?_ ih)
      rw [Algebra.smul_def, map_mul]
      calc v (algebraMap (𝓞 K) K (c j)) * v (x j) ≤ 1 * v (x j) :=
            mul_le_mul_of_nonneg_right (finitePlace_coe_le_one v _) (apply_nonneg _ _)
        _ = v (x j) := one_mul _
        _ ≤ finiteNorm v x := le_finiteNorm' v x j
  exact key Finset.univ

theorem hasFiniteMulSupport_finiteNorm' {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    Function.HasFiniteMulSupport (fun v : FinitePlace K => finiteNorm v x) :=
  cs_hasFiniteMulSupport_finiteNorm hx

theorem one_le_absNorm_mul_finprod {n : ℕ} (x : Fin n → K) (c : Fin n → 𝓞 K)
    (hz : ∑ i, c i • x i ≠ 0) :
    1 ≤ |((Algebra.norm ℚ (∑ i, c i • x i) : ℚ) : ℝ)| * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hz
  have hpf := prod_abs_eq_one hz
  rw [InfinitePlace.prod_eq_abs_norm] at hpf
  rw [← hpf, Rat.cast_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hz) (fun v => apply_nonneg v _)
    (hasFiniteMulSupport_finiteNorm' x hx) (fun v => finitePlace_sum_smul_le v x c)

theorem exists_integral_scaling {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧ (∀ w : InfinitePlace K,
      w μ * infiniteNorm w x ≤ (minkowskiScalingFactor K ^ 2 * relativeLogHeight x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ∧
      0 < relativeLogHeight x := by
  set a := FractionalIdeal.spanFinset (𝓞 K) Finset.univ x with ha
  have ha0 : a ≠ 0 := spanFinset_ne_zero x hx
  set unitIdeal : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ := Units.mk0 a ha0 with hau
  set absN : ℝ := (FractionalIdeal.absNorm a : ℝ) with habsN
  have hPos : 0 < absN := fractionalIdeal_absNorm_pos unitIdeal
  set P : ℝ := ∏ᶠ v : FinitePlace K, finiteNorm v x with hPDef
  have hP : 0 ≤ P := finprod_nonneg (fun v => finiteNorm_nonneg' v x)
  set m : InfinitePlace K → ℝ := fun w => infiniteNorm w x with hmDef
  have hm : ∀ w, 0 < m w := fun w => infiniteNorm_pos' w x hx
  have hG : 0 < ∏ w, m w ^ w.mult := Finset.prod_pos (fun w _ => pow_pos (hm w) _)
  have hK := minkowskiScalingFactor_pos (K := K)
  have h1 : 1 ≤ minkowskiScalingFactor K * absN * P := by
    obtain ⟨z, hz, hzNonzero, hzBound⟩ := exists_ne_zero_mem_ideal_norm_le unitIdeal
    obtain ⟨c, rfl⟩ := (mem_spanFinset_iff_exists_sum_smul x z).1 hz
    exact (one_le_absNorm_mul_finprod x c hzNonzero).trans (mul_le_mul_of_nonneg_right hzBound hP)
  have hPPos : 0 < P := pos_of_mul_pos_right (lt_of_lt_of_le one_pos h1) (mul_pos hK hPos).le
  have hHeightEq : relativeLogHeight x = (∏ w, m w ^ w.mult) * P := rfl
  obtain ⟨t, ht, htNeZero, htBound⟩ := exists_ne_zero_mem_ideal_weighted_lt unitIdeal⁻¹ m hm
  have hInvNorm : (FractionalIdeal.absNorm
      ((unitIdeal⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : ℝ) = absN⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, Rat.cast_inv]
    rfl
  rw [hInvNorm] at htBound
  set X := minkowskiScalingFactor K * absN⁻¹ * ∏ w, m w ^ w.mult with hX
  have hXPos : 0 < X := mul_pos (mul_pos hK (inv_pos.2 hPos)) hG
  have hXLe : X ≤ minkowskiScalingFactor K ^ 2 * relativeLogHeight x := by
    rw [hHeightEq]
    have hinv : absN⁻¹ ≤ minkowskiScalingFactor K * P := by
      rw [inv_eq_one_div, div_le_iff₀ hPos]
      calc 1 ≤ minkowskiScalingFactor K * absN * P := h1
        _ = minkowskiScalingFactor K * P * absN := by ring
    calc X = minkowskiScalingFactor K * (∏ w, m w ^ w.mult) * absN⁻¹ := by rw [hX]; ring
      _ ≤ minkowskiScalingFactor K * (∏ w, m w ^ w.mult) * (minkowskiScalingFactor K * P) :=
          mul_le_mul_of_nonneg_left hinv (mul_pos hK hG).le
      _ = minkowskiScalingFactor K ^ 2 * ((∏ w, m w ^ w.mult) * P) := by ring
  have hint : ∀ i, IsIntegral ℤ (t * x i) := by
    intro i
    have hmem : t * x i ∈ ((unitIdeal⁻¹ : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) *
          (unitIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) :=
      FractionalIdeal.mul_mem_mul ht (apply_mem_spanFinset x i)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one] at hmem
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
    rw [← hc]
    exact RingOfIntegers.isIntegral_coe c
  refine ⟨t, htNeZero, hint, fun w => ?_, by rw [hHeightEq]; exact mul_pos hG hPPos⟩
  exact (htBound w).le.trans (Real.rpow_le_rpow hXPos.le hXLe (by positivity))

end MinkowskiScaling

-- Project 11 · P.M11485 · lines 342–441
theorem integralPointScalingBound : IntegralPointScalingBound pointScalingConst := by
  intro n d K _ _ hd x hx
  subst hd
  obtain ⟨μ, hμ0, hint, hw, hR⟩ := MinkowskiScaling.exists_integral_scaling x hx
  set s : ℝ := 1 + Real.log |(discr K : ℝ)| with hs
  set κ := MinkowskiScaling.minkowskiScalingFactor K with hκ
  have hκPos : 0 < κ := MinkowskiScaling.minkowskiScalingFactor_pos
  have hD1 := MinkowskiScaling.one_le_abs_discr (K := K)
  have hs0 : 0 ≤ s := by
    have := Real.log_nonneg hD1
    rw [hs]
    linarith
  have hKappaLe : κ ≤ Real.exp (((Module.finrank ℚ K : ℝ) + 1) * s) :=
    MinkowskiScaling.minkowskiScalingFactor_le_exp
  have hC : ((pointScalingConst (Module.finrank ℚ K) : ℕ) : ℝ) * s =
      ((Module.finrank ℚ K : ℝ) + 1) * s + ((Module.finrank ℚ K : ℝ) + 1) * s := by
    simp only [pointScalingConst]
    push_cast
    ring
  have hKappaSqLe : κ ^ 2 ≤ Real.exp ((pointScalingConst (Module.finrank ℚ K) : ℝ) * s) := by
    rw [hC, Real.exp_add, sq]
    exact mul_le_mul hKappaLe hKappaLe hκPos.le (Real.exp_pos _).le
  have hOneLeExp : 1 ≤ Real.exp ((pointScalingConst (Module.finrank ℚ K) : ℝ) * s) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hs0)
  have hdGe1 : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  refine ⟨μ, hμ0, hint, fun w => ?_, ?_⟩
  · rw [MinkowskiScaling.infiniteNorm_smul', Real.exp_add]
    have hHeightRpow : relativeLogHeight x ^ ((Module.finrank ℚ K : ℝ)⁻¹) = Real.exp (affineHeight x) := by
      rw [Real.rpow_def_of_pos hR]
      unfold affineHeight
      rw [div_eq_mul_inv]
    have hKappaRpowLe : (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) ≤
        Real.exp ((pointScalingConst (Module.finrank ℚ K) : ℝ) * s) := by
      calc (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹)
          ≤ (Real.exp ((pointScalingConst (Module.finrank ℚ K) : ℝ) * s)) ^
              ((Module.finrank ℚ K : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hKappaSqLe (by positivity)
        _ ≤ (Real.exp ((pointScalingConst (Module.finrank ℚ K) : ℝ) * s)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hOneLeExp (inv_le_one_of_one_le₀ hdGe1)
        _ = Real.exp ((pointScalingConst (Module.finrank ℚ K) : ℝ) * s) := Real.rpow_one _
    calc w μ * infiniteNorm w x ≤ (κ ^ 2 * relativeLogHeight x) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := hw w
      _ = relativeLogHeight x ^ ((Module.finrank ℚ K : ℝ)⁻¹) * (κ ^ 2) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
          rw [Real.mul_rpow (by positivity) hR.le, mul_comm]
      _ ≤ Real.exp (affineHeight x) * Real.exp ((pointScalingConst (Module.finrank ℚ K) : ℝ) * s) :=
          mul_le_mul (le_of_eq hHeightRpow) hKappaRpowLe (by positivity) (Real.exp_pos _).le
  · have hfin : ∏ᶠ v : FinitePlace K, finiteNorm v (μ • x) =
        (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
      simp_rw [MinkowskiScaling.finiteNorm_smul']
      exact finprod_mul_distrib (f := fun v : FinitePlace K => v μ)
        (g := fun v : FinitePlace K => finiteNorm v x) (FinitePlace.hasFiniteMulSupport hμ0)
        (MinkowskiScaling.hasFiniteMulSupport_finiteNorm' x hx)
    have hpf := prod_abs_eq_one hμ0
    have hInfProdPos : 0 < ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (MinkowskiScaling.infiniteNorm_pos' w x hx) _
    have hP0 : 0 ≤ ∏ᶠ v : FinitePlace K, finiteNorm v x :=
      finprod_nonneg fun v => MinkowskiScaling.finiteNorm_nonneg' v x
    have hFinProdNonneg : 0 ≤ ∏ᶠ v : FinitePlace K, v μ := finprod_nonneg fun v => apply_nonneg v μ
    have hHeightSplit : relativeLogHeight x = (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finiteNorm v x := rfl
    have hProdMulLe : (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤
        κ ^ 2 * relativeLogHeight x := by
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult
          = ∏ w : InfinitePlace K, (w μ * infiniteNorm w x) ^ w.mult := by
            rw [← Finset.prod_mul_distrib]
            simp_rw [mul_pow]
        _ ≤ ∏ w : InfinitePlace K, ((κ ^ 2 * relativeLogHeight x) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
            Finset.prod_le_prod₀
              (fun w _ => pow_nonneg (mul_nonneg (apply_nonneg _ _)
                (MinkowskiScaling.infiniteNorm_pos' w x hx).le) _)
              (fun w _ => pow_le_pow_left₀ (mul_nonneg (apply_nonneg _ _)
                (MinkowskiScaling.infiniteNorm_pos' w x hx).le) (hw w) _)
        _ = κ ^ 2 * relativeLogHeight x := by
            rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
              Real.rpow_inv_natCast_pow (mul_pos (pow_pos hκPos 2) hR).le Module.finrank_pos.ne']
    have hInfProdLe : ∏ w : InfinitePlace K, w μ ^ w.mult ≤ κ ^ 2 * ∏ᶠ v : FinitePlace K, finiteNorm v x := by
      refine le_of_mul_le_mul_right ?_ hInfProdPos
      calc (∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult
          ≤ κ ^ 2 * relativeLogHeight x := hProdMulLe
        _ = κ ^ 2 * (∏ᶠ v : FinitePlace K, finiteNorm v x) *
            ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult := by rw [hHeightSplit]; ring
    have hE : Real.exp (-((pointScalingConst (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2 ≤ 1 := by
      rw [Real.exp_neg]
      calc (Real.exp ((pointScalingConst (Module.finrank ℚ K) : ℝ) * s))⁻¹ * κ ^ 2
          ≤ (Real.exp ((pointScalingConst (Module.finrank ℚ K) : ℝ) * s))⁻¹ *
              Real.exp ((pointScalingConst (Module.finrank ℚ K) : ℝ) * s) :=
            mul_le_mul_of_nonneg_left hKappaSqLe (inv_nonneg.2 (Real.exp_pos _).le)
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
    rw [hfin]
    calc Real.exp (-((pointScalingConst (Module.finrank ℚ K) : ℝ) * s))
        = Real.exp (-((pointScalingConst (Module.finrank ℚ K) : ℝ) * s)) *
            ((∏ w : InfinitePlace K, w μ ^ w.mult) * ∏ᶠ v : FinitePlace K, v μ) := by
          rw [hpf, mul_one]
      _ ≤ Real.exp (-((pointScalingConst (Module.finrank ℚ K) : ℝ) * s)) *
            (κ ^ 2 * (∏ᶠ v : FinitePlace K, finiteNorm v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInfProdLe hFinProdNonneg) (Real.exp_pos _).le
      _ = (Real.exp (-((pointScalingConst (Module.finrank ℚ K) : ℝ) * s)) * κ ^ 2) *
            ((∏ᶠ v : FinitePlace K, finiteNorm v x) * ∏ᶠ v : FinitePlace K, v μ) := by ring
      _ ≤ 1 * ((∏ᶠ v : FinitePlace K, finiteNorm v x) * ∏ᶠ v : FinitePlace K, v μ) :=
          mul_le_mul_of_nonneg_right hE (mul_nonneg hP0 hFinProdNonneg)
      _ = (∏ᶠ v : FinitePlace K, v μ) * ∏ᶠ v : FinitePlace K, finiteNorm v x := by ring

end EffectiveSubspaceReading
