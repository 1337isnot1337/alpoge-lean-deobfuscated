/- Reading edition
Proves a Hadamard-type determinant bound and lower bounds on the logarithmic Hadamard
defect, then combines them with minor selection to bound log ratios of eigenvalue products
and sum defects over places.
-/

import Mathlib
import P.AdditionalResults.A.AbsoluteValueHadamardDefectBounds
import P.AdditionalResults.A.AuxiliaryPolynomialSetup

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Matrix

namespace X

variable {L : Type} [Field L]

lemma det_le_lift_mul_prod_rowSup {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) :
    v M.det ≤ constantLift v (Fintype.card ι).factorial * ∏ i, nu2 v M i :=
  abs_det_le_of_perm_prod_le v M _ (Finset.prod_nonneg fun i _ => rowSup_nonneg v M i)
    (fun σ => Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i _ => abs_entry_le_row_sup v M i (σ i)))

lemma constantLift_factorial_pos (v : AbsoluteValue L ℝ) (n : ℕ) : 0 < constantLift v n.factorial :=
  lt_of_lt_of_le one_pos (one_le_constantLift v (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)))

lemma constantLift_factorial_le (v : AbsoluteValue L ℝ) (n : ℕ) :
    constantLift v n.factorial ≤ n.factorial := by
  by_cases hWitness : IsNonarchimedean ⇑v
  · rw [constantLift_eq_one_of_nonarch hWitness]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  · rw [constantLift_eq_self_of_arch hWitness]

lemma neg_log_lift_le_hadamardDefect {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    -Real.log (constantLift v (Fintype.card ι).factorial) ≤ logDetDefect3 v M := by
  have hP : 0 < ∏ i, nu2 v M i := Finset.prod_pos fun i _ => rowSup_pos_of_det_ne_zero v M hM i
  have hc := constantLift_factorial_pos v (Fintype.card ι)
  have h := Real.log_le_log (v.pos hM) (det_le_lift_mul_prod_rowSup v M)
  rw [Real.log_mul hc.ne' hP.ne',
    Real.log_prod (fun i _ => (rowSup_pos_of_det_ne_zero v M hM i).ne')] at h
  unfold logDetDefect3
  linarith

lemma neg_log_factorial_le_hadamardDefect {ι : Type} [Fintype ι] [DecidableEq ι] (v : AbsoluteValue L ℝ)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    -Real.log ((Fintype.card ι).factorial : ℝ) ≤ logDetDefect3 v M :=
  le_trans (neg_le_neg (Real.log_le_log (constantLift_factorial_pos v _) (constantLift_factorial_le v _)))
    (neg_log_lift_le_hadamardDefect v M hM)

lemma hadamardDefect_nonneg_of_nonarch {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : AbsoluteValue L ℝ} (hWitness : IsNonarchimedean ⇑v) (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    0 ≤ logDetDefect3 v M := by
  have h := neg_log_lift_le_hadamardDefect v M hM
  rwa [constantLift_eq_one_of_nonarch hWitness, Real.log_one, neg_zero] at h

lemma exists_linear_independent_spanning_subfamily {E α : Type} [AddCommGroup E] [Module L E] [Module.Finite L E]
    (W : Submodule L E) (F : α → E) (hF : Submodule.span L (Set.range F) = W) (n : ℕ)
    (hn : Module.finrank L W = n) :
    ∃ c : Fin n → α, LinearIndependent L (F ∘ c) ∧ Submodule.span L (Set.range (F ∘ c)) = W := by
  obtain ⟨κ', a, _, hSpan, hli⟩ := exists_linearIndependent' L F
  have : Finite κ' := hli.finite
  have : Fintype κ' := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = n := by
    rw [← finrank_span_eq_card hli, hSpan, hF, hn]
  let e : Fin n ≃ κ' := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, hli.comp e e.injective, ?_⟩
  rw [← hF, ← hSpan]
  congr 1
  exact e.surjective.range_comp (F ∘ a)

theorem log_gap_le_hadamardDefects {r r' : ℕ} (v : AbsoluteValue L ℝ) (M M' : Matrix (Fin r) (Fin r) L)
    (S T : Matrix (Fin r) (Fin r') L) (la la' : Fin r → L) (a a' : ℝ) (hM : M.det ≠ 0)
    (hM' : M'.det ≠ 0) (hT : ∀ d, T.mulVec d = 0 → d = 0)
    (hEigen20 : M * S = diagonal la * (M * T)) (hIntMem3 : M' * S = diagonal la' * (M' * T))
    (ha : 0 < a) (hla : ∀ I : Finset (Fin r), I.card = r' → a ≤ ∏ i ∈ I, v (la i))
    (hProdLe26 : ∀ I : Finset (Fin r), I.card = r' → ∏ i ∈ I, v (la' i) ≤ a') :
    Real.log a - Real.log a' ≤ logDetDefect3 v M + logDetDefect3 v M' + 2 * Real.log (detBoundFactor v r) := by
  classical
  have hcf := constantLift_factorial_pos v r
  have hFactorialBound : constantLift v r.factorial ≤ detBoundFactor v r := by
    rw [hadamardConst_eq_lift_mul_pow]
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      simp
    · exact le_mul_of_one_le_right hcf.le (one_le_pow₀ (one_le_constantLift v hpos))
  rcases Nat.eq_zero_or_pos r' with h0 | hk
  · subst h0
    have h1 := hla ∅ (by simp)
    have h2 := hProdLe26 ∅ (by simp)
    rw [Finset.prod_empty] at h1 h2
    have hLogLe := Real.log_le_log ha h1
    rw [Real.log_one] at hLogLe
    have hLogNonneg := Real.log_nonneg h2
    have hD := neg_log_lift_le_hadamardDefect v M hM
    have hD' := neg_log_lift_le_hadamardDefect v M' hM'
    have hk := Real.log_le_log hcf hFactorialBound
    rw [Fintype.card_fin] at hD hD'
    linarith
  · have hcol : ∀ (N : Matrix (Fin r) (Fin r') L) (d : Fin r' → L),
        (∑ b, d b • fun l => N l b) = N.mulVec d := by
      intro N d
      funext l
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hLinIndep : LinearIndependent L (fun b : Fin r' => fun l : Fin r => T l b) :=
      Fintype.linearIndependent_iff.mpr fun d hd => by
        have h := hT d (by rw [← hcol]; exact hd)
        exact fun i => congrFun h i
    have hRankLe : r' ≤ r := by simpa using hLinIndep.fintype_card_le_finrank
    have hLaNeZero : ∀ i, la i ≠ 0 := by
      intro i hi
      obtain ⟨J, hJSubset, hJCard⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase i)
        (n := r' - 1) (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega)
      have hiNotMem : i ∉ J := fun h => by simpa using hJSubset h
      have hc : (insert i J).card = r' := by
        rw [Finset.card_insert_of_notMem hiNotMem, hJCard]
        omega
      have h := hla _ hc
      rw [Finset.prod_insert hiNotMem, hi, map_zero, zero_mul] at h
      linarith
    have hColumnsIndependent2 : LinearIndependent L (fun b : Fin r' => fun l : Fin r => S l b) :=
      Fintype.linearIndependent_iff.mpr fun d hd => by
        have hSd : S.mulVec d = 0 := by rw [← hcol]; exact hd
        have h1 : (diagonal la * (M * T)).mulVec d = 0 := by
          rw [← hEigen20, ← Matrix.mulVec_mulVec, hSd, Matrix.mulVec_zero]
        have h2 : (M * T).mulVec d = 0 := by
          funext i
          have h3 := congrFun h1 i
          rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.zero_apply] at h3
          exact (mul_eq_zero.mp h3).resolve_left (hLaNeZero i)
        rw [← Matrix.mulVec_mulVec] at h2
        have h4 := hT d (Matrix.eq_zero_of_mulVec_eq_zero hM h2)
        exact fun i => congrFun h4 i
    have h := TwoEmbeddingInterpolation.log_ratio_le_det_defects v M M' S T hM hM' hColumnsIndependent2 hLinIndep la la'
      (by rw [Matrix.mul_assoc]; exact hEigen20) (by rw [Matrix.mul_assoc]; exact hIntMem3) a a' ha
      (by rw [Fintype.card_fin]; exact hk) (by rw [Fintype.card_fin]; exact hla)
      (by rw [Fintype.card_fin]; exact hProdLe26)
    rwa [Fintype.card_fin] at h

end X

open NumberField in
theorem log_det_defect_le_row_heights {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    (∀ S : Finset (FinitePlace L),
      ∑ w ∈ S, X.logDetDefect3 w.1 M ≤
        ∑ i, Height.logHeight (M i) +
          Module.finrank ℚ L * Real.log ((Fintype.card ι).factorial : ℝ)) ∧
    (∀ v : InfinitePlace L,
      X.logDetDefect3 v.1 M ≤
        ∑ i, Height.logHeight (M i) +
          Module.finrank ℚ L * Real.log ((Fintype.card ι).factorial : ℝ)) := by
  classical
  set logFact : ℝ := Real.log ((Fintype.card ι).factorial : ℝ) with hLogFactorialDef
  have hLogFactNonneg : 0 ≤ logFact := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hRowNonzero : ∀ i, M i ≠ 0 := fun i h =>
    hM (Matrix.det_eq_zero_of_row_eq_zero i (fun l => by simp [h]))
  let E : Set (FinitePlace L) :=
    (⋃ p ∈ ({p : ι × ι | M p.1 p.2 ≠ 0} : Set (ι × ι)),
      Function.mulSupport (fun w : FinitePlace L => w.1 (M p.1 p.2))) ∪
    Function.mulSupport (fun w : FinitePlace L => w.1 M.det)
  have hE : E.Finite := by
    refine Set.Finite.union ?_ (FinitePlace.hasFiniteMulSupport hM)
    exact Set.Finite.biUnion (Set.toFinite _) (fun p hp => FinitePlace.hasFiniteMulSupport hp)
  have hValOne : ∀ w ∉ E, ∀ i, X.nu2 w.1 M i = 1 := by
    intro w hw i
    obtain ⟨colIdx, hEntryNe⟩ : ∃ l, M i l ≠ 0 := Function.ne_iff.mp (hRowNonzero i)
    have : Nonempty ι := ⟨colIdx⟩
    have hEntryValOne : ∀ l, M i l ≠ 0 → w.1 (M i l) = 1 := by
      intro l hl
      by_contra h
      exact hw (Or.inl (Set.mem_biUnion (x := (i, l)) hl h))
    apply le_antisymm
    · apply ciSup_le
      intro l
      by_cases hl : M i l = 0
      · simp [hl]
      · exact (hEntryValOne l hl).le
    · exact (hEntryValOne colIdx hEntryNe).symm.le.trans (X.abs_entry_le_row_sup w.1 M i colIdx)
  have hh : ∀ T : Finset (FinitePlace L), E ⊆ ↑T → ∀ i, Height.logHeight (M i) =
      ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.nu2 v.1 M i) +
        ∑ w ∈ T, Real.log (X.nu2 w.1 M i) := by
    intro T hT i
    rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq (hRowNonzero i)]
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply]
    have hsub : Function.mulSupport (fun w : FinitePlace L => ⨆ l, w.val (M i l)) ⊆ ↑T := by
      intro w hw
      by_contra hNotMem67
      exact hw (hValOne w (fun h => hNotMem67 (hT h)) i)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    have hpi : ∀ v : InfinitePlace L, 0 < ⨆ l, v.val (M i l) :=
      fun v => X.rowSup_pos_of_det_ne_zero v.1 M hM i
    have hpf : ∀ w : FinitePlace L, 0 < ⨆ l, w.val (M i l) :=
      fun w => X.rowSup_pos_of_det_ne_zero w.1 M hM i
    have hA : (∏ v : InfinitePlace L, (⨆ l, v.val (M i l)) ^ v.mult) ≠ 0 :=
      (Finset.prod_pos fun v _ => pow_pos (hpi v) _).ne'
    have hB : (∏ w ∈ T, ⨆ l, w.val (M i l)) ≠ 0 := (Finset.prod_pos fun w _ => hpf w).ne'
    rw [Real.log_mul hA hB, Real.log_prod (fun v _ => (pow_pos (hpi v) _).ne'),
      Real.log_prod (fun w _ => (hpf w).ne')]
    simp only [Real.log_pow]
    rfl
  have hpf : ∀ T : Finset (FinitePlace L), E ⊆ ↑T →
      ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (v.1 M.det) +
        ∑ w ∈ T, Real.log (w.1 M.det) = 0 := by
    intro T hT
    have h := NumberField.prod_abs_eq_one hM
    simp only [InfinitePlace.coe_apply, FinitePlace.coe_apply] at h
    have hsub : Function.mulSupport (fun w : FinitePlace L => w.val M.det) ⊆ ↑T :=
      fun w hw => hT (Or.inr hw)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at h
    have hA : (∏ v : InfinitePlace L, v.val M.det ^ v.mult) ≠ 0 :=
      (Finset.prod_pos fun v _ => pow_pos (v.1.pos hM) _).ne'
    have hB : (∏ w ∈ T, w.val M.det) ≠ 0 := (Finset.prod_pos fun w _ => w.1.pos hM).ne'
    have h2 := congrArg Real.log h
    rw [Real.log_one, Real.log_mul hA hB, Real.log_prod (fun v _ => (pow_pos (v.1.pos hM) _).ne'),
      Real.log_prod (fun w _ => (w.1.pos hM).ne')] at h2
    simp only [Real.log_pow] at h2
    exact h2
  have key : ∀ T : Finset (FinitePlace L), E ⊆ ↑T →
      ∑ i, Height.logHeight (M i) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.logDetDefect3 v.1 M + ∑ w ∈ T, X.logDetDefect3 w.1 M := by
    intro T hT
    have h0 := hpf T hT
    have e1 : ∑ i, ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.nu2 v.1 M i) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * ∑ i, Real.log (X.nu2 v.1 M i) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    have e2 : ∑ i, ∑ w ∈ T, Real.log (X.nu2 w.1 M i) = ∑ w ∈ T, ∑ i, Real.log (X.nu2 w.1 M i) :=
      Finset.sum_comm
    calc ∑ i, Height.logHeight (M i)
        = ∑ i, (∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log (X.nu2 v.1 M i) +
            ∑ w ∈ T, Real.log (X.nu2 w.1 M i)) := Finset.sum_congr rfl fun i _ => hh T hT i
      _ = ∑ v : InfinitePlace L, (v.mult : ℝ) * ∑ i, Real.log (X.nu2 v.1 M i) +
            ∑ w ∈ T, ∑ i, Real.log (X.nu2 w.1 M i) := by rw [Finset.sum_add_distrib, e1, e2]
      _ = _ := by
          simp only [X.logDetDefect3, mul_sub, Finset.sum_sub_distrib]
          linarith
  have hHeightNonneg : ∀ w : FinitePlace L, 0 ≤ X.logDetDefect3 w.1 M := fun w =>
    X.hadamardDefect_nonneg_of_nonarch (fun x y => FinitePlace.add_le w x y) M hM
  have hInfiniteLower : ∀ v : InfinitePlace L, -logFact ≤ X.logDetDefect3 v.1 M := fun v =>
    X.neg_log_factorial_le_hadamardDefect v.1 M hM
  have hSumMult : ∑ v : InfinitePlace L, (v.mult : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hInfLower : -(Module.finrank ℚ L * logFact) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * X.logDetDefect3 v.1 M := by
    have h : ∑ v : InfinitePlace L, (v.mult : ℝ) * (-logFact) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.logDetDefect3 v.1 M :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hInfiniteLower v) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hSumMult] at h
    linarith
  refine ⟨fun S => ?_, fun v0 => ?_⟩
  · have hT : E ⊆ ↑(S ∪ hE.toFinset) := by
      intro w hw
      simp [hw]
    have hk := key _ hT
    have hST : ∑ w ∈ S, X.logDetDefect3 w.1 M ≤ ∑ w ∈ S ∪ hE.toFinset, X.logDetDefect3 w.1 M :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun w _ _ => hHeightNonneg w)
    linarith
  · have hk := key hE.toFinset (by intro w hw; simpa using hw)
    have hFinSumNonneg : 0 ≤ ∑ w ∈ hE.toFinset, X.logDetDefect3 w.1 M := Finset.sum_nonneg fun w _ => hHeightNonneg w
    have hTermLe : (v0.mult : ℝ) * (X.logDetDefect3 v0.1 M + logFact) ≤
        ∑ v : InfinitePlace L, (v.mult : ℝ) * (X.logDetDefect3 v.1 M + logFact) :=
      Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * (X.logDetDefect3 v.1 M + logFact))
        (fun v _ => mul_nonneg (Nat.cast_nonneg _) (by linarith [hInfiniteLower v])) (Finset.mem_univ v0)
    have hSumEq : ∑ v : InfinitePlace L, (v.mult : ℝ) * (X.logDetDefect3 v.1 M + logFact) =
        ∑ v : InfinitePlace L, (v.mult : ℝ) * X.logDetDefect3 v.1 M + Module.finrank ℚ L * logFact := by
      rw [← hSumMult, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hm1 : (1 : ℝ) ≤ v0.mult := InfinitePlace.one_le_mult
    have hnn : 0 ≤ X.logDetDefect3 v0.1 M + logFact := by linarith [hInfiniteLower v0]
    have h3 : X.logDetDefect3 v0.1 M + logFact ≤ (v0.mult : ℝ) * (X.logDetDefect3 v0.1 M + logFact) :=
      le_mul_of_one_le_left hnn hm1
    linarith

theorem exists_common_evaluation_bases {L CoordinateFamily ι : Type} [Field L] [Fintype ι] (V V' : Submodule L (CoordinateFamily → L))
    (g : ι → CoordinateFamily → L) (Z Z' : Finset CoordinateFamily) (hSubLe8 : V' ≤ V)
    (hg : Submodule.span L (Set.range g) = V)
    (hVanishIff2 : ∀ φ ∈ V, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0) :
    ∃ (z z' : Fin (growthRate V Z) ↪ CoordinateFamily) (c : Fin (growthRate V Z) → ι), (∀ i, z i ∈ Z) ∧ (∀ i, z' i ∈ Z') ∧
      (Matrix.of fun i l => g (c l) (z i)).det ≠ 0 ∧
      (Matrix.of fun i l => g (c l) (z' i)).det ≠ 0 ∧
      ∀ (v : AbsoluteValue L ℝ) (s t : CoordinateFamily → L) (a a' : ℝ), (∀ φ ∈ V', s * φ ∈ V ∧ t * φ ∈ V) →
        (∀ i, t (z i) ≠ 0 ∧ t (z' i) ≠ 0) → 0 < a →
        (∀ I : Finset (Fin (growthRate V Z)), I.card = growthRate V' Z → a ≤ ∏ i ∈ I, v (s (z i) / t (z i))) →
        (∀ I : Finset (Fin (growthRate V Z)), I.card = growthRate V' Z →
          ∏ i ∈ I, v (s (z' i) / t (z' i)) ≤ a') →
          Real.log a - Real.log a' ≤ X.logDetDefect3 v (Matrix.of fun i l => g (c l) (z i)) +
            X.logDetDefect3 v (Matrix.of fun i l => g (c l) (z' i)) + 2 * Real.log (X.detBoundFactor v (growthRate V Z)) := by
  classical
  set restrictMap : (CoordinateFamily → L) →ₗ[L] (Z → L) := LinearMap.funLeft L L (Subtype.val : Z → CoordinateFamily) with hFamilyProp2
  have hRestrictApply : ∀ (φ : CoordinateFamily → L) (x : Z), restrictMap φ x = φ x.1 := fun φ x => rfl
  have hgV : ∀ a, g a ∈ V := fun a => by rw [← hg]; exact Submodule.subset_span ⟨a, rfl⟩
  have hEvalEq : ∀ (d : Fin (growthRate V Z) → L) (c : Fin (growthRate V Z) → ι) (p : CoordinateFamily),
      (∑ l, d l • g (c l)) p = ∑ l, g (c l) p * d l := by
    intro d c p
    simp [Finset.sum_apply, mul_comm]
  obtain ⟨c, hcSpec, hChoiceSpec2⟩ := X.exists_linear_independent_spanning_subfamily (V.map restrictMap) (fun a => restrictMap (g a)) (by
      rw [← hg, Submodule.map_span]
      congr 1
      ext y
      simp) (growthRate V Z) rfl
  have hApprox : ∀ φ ∈ V, ∃ d : Fin (growthRate V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      φ p = ∑ l, g (c l) p * d l := by
    intro φ hφ
    have hmem : restrictMap φ ∈ Submodule.span L (Set.range ((fun a => restrictMap (g a)) ∘ c)) := by
      rw [hChoiceSpec2]
      exact Submodule.mem_map_of_mem hφ
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hmem
    refine ⟨d, ?_⟩
    have hψ : (φ - ∑ l, d l • g (c l)) ∈ V :=
      V.sub_mem hφ (V.sum_mem fun l _ => V.smul_mem _ (hgV (c l)))
    have hResidualZero : ∀ z ∈ Z, (φ - ∑ l, d l • g (c l)) z = 0 := by
      intro z hz
      have h1 := congrFun hd ⟨z, hz⟩
      rw [Finset.sum_apply] at h1
      simp only [Pi.smul_apply, Function.comp_apply, hRestrictApply, smul_eq_mul] at h1
      rw [Pi.sub_apply, hEvalEq, sub_eq_zero, ← h1]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hMemIff := (hVanishIff2 _ hψ).mp hResidualZero
    intro p hp
    have h0 : (φ - ∑ l, d l • g (c l)) p = 0 := hp.elim (hResidualZero p) (hMemIff p)
    rw [Pi.sub_apply, hEvalEq, sub_eq_zero] at h0
    exact h0
  have hColIndep : ∀ d : Fin (growthRate V Z) → L, (∀ x : Z, ∑ l, g (c l) x.1 * d l = 0) → d = 0 := by
    intro d hd
    have h := (Fintype.linearIndependent_iff.mp hcSpec) d (by
      funext x
      rw [Finset.sum_apply]
      simpa [hRestrictApply, mul_comm] using hd x)
    funext l
    exact h l
  have hTrivialKernel : ∀ d : Fin (growthRate V Z) → L, (∀ x : Z', ∑ l, g (c l) x.1 * d l = 0) → d = 0 := by
    intro d hd
    apply hColIndep
    have hψ : (∑ l, d l • g (c l)) ∈ V := V.sum_mem fun l _ => V.smul_mem _ (hgV (c l))
    have h' := (hVanishIff2 _ hψ).mpr (fun z hz => (hEvalEq d c z).trans (hd ⟨z, hz⟩))
    intro x
    exact (hEvalEq d c x.1).symm.trans (h' x.1 x.2)
  obtain ⟨minorRows, hMinorNe, hDetBound⟩ :=
    X.exists_injective_rows_det_ne_zero (fun (x : Z) (l : Fin (growthRate V Z)) => g (c l) x.1) hColIndep
  obtain ⟨rowSelection, hMinorNeZ, hdet'⟩ :=
    X.exists_injective_rows_det_ne_zero (fun (x : Z') (l : Fin (growthRate V Z)) => g (c l) x.1) hTrivialKernel
  let z : Fin (growthRate V Z) ↪ CoordinateFamily := ⟨fun i => (minorRows i).1, Subtype.val_injective.comp hMinorNe⟩
  let z' : Fin (growthRate V Z) ↪ CoordinateFamily := ⟨fun i => (rowSelection i).1, Subtype.val_injective.comp hMinorNeZ⟩
  obtain ⟨σ, hSigmaSpec, -⟩ := X.exists_linear_independent_spanning_subfamily (V'.map restrictMap) (fun φ : V' => restrictMap φ.1) (by
      conv_rhs => rw [← Submodule.span_eq V']
      rw [Submodule.map_span]
      congr 1
      ext y
      simp) (growthRate V' Z) rfl
  refine ⟨z, z', c, fun i => (minorRows i).2, fun i => (rowSelection i).2, hDetBound, hdet', ?_⟩
  intro v s t a a' hst ht ha hla hProdLe26
  have hS : ∀ b : Fin (growthRate V' Z), ∃ d : Fin (growthRate V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      (s * (σ b).1) p = ∑ l, g (c l) p * d l := fun b => hApprox _ (hst _ (σ b).2).1
  have hT : ∀ b : Fin (growthRate V' Z), ∃ d : Fin (growthRate V Z) → L, ∀ p, (p ∈ Z ∨ p ∈ Z') →
      (t * (σ b).1) p = ∑ l, g (c l) p * d l := fun b => hApprox _ (hst _ (σ b).2).2
  choose rowBasis hDLe4 using hS
  choose colBasis hCardLe using hT
  let coeffMat : Matrix (Fin (growthRate V Z)) (Fin (growthRate V' Z)) L := Matrix.of fun l b => rowBasis b l
  let coeffMatAlt : Matrix (Fin (growthRate V Z)) (Fin (growthRate V' Z)) L := Matrix.of fun l b => colBasis b l
  have hEvalCol : ∀ (w : Fin (growthRate V Z) → CoordinateFamily), (∀ i, w i ∈ Z ∨ w i ∈ Z') → ∀ i b,
      ((Matrix.of fun i l => g (c l) (w i)) * coeffMat) i b = s (w i) * (σ b).1 (w i) ∧
      ((Matrix.of fun i l => g (c l) (w i)) * coeffMatAlt) i b = t (w i) * (σ b).1 (w i) := by
    intro w hw i b
    constructor
    · rw [Matrix.mul_apply]
      exact (hDLe4 b (w i) (hw i)).symm
    · rw [Matrix.mul_apply]
      exact (hCardLe b (w i) (hw i)).symm
  have hdiag : ∀ (w : Fin (growthRate V Z) → CoordinateFamily), (∀ i, w i ∈ Z ∨ w i ∈ Z') → (∀ i, t (w i) ≠ 0) →
      (Matrix.of fun i l => g (c l) (w i)) * coeffMat = Matrix.diagonal (fun i => s (w i) / t (w i)) *
        ((Matrix.of fun i l => g (c l) (w i)) * coeffMatAlt) := by
    intro w hw hwt
    ext i b
    rw [Matrix.diagonal_mul, (hEvalCol w hw i b).1, (hEvalCol w hw i b).2, div_mul_eq_mul_div,
      eq_div_iff (hwt i)]
    ring
  have hMulVecInj : ∀ d, coeffMatAlt.mulVec d = 0 → d = 0 := by
    intro d hd
    have hSumMem : (∑ b, d b • (σ b).1) ∈ V' := V'.sum_mem fun b _ => V'.smul_mem _ (σ b).2
    have hSumVanish : ∀ i, (∑ b, d b • (σ b).1) (z i) = 0 := by
      intro i
      have h1 : ((Matrix.of fun i l => g (c l) (z i)) * coeffMatAlt).mulVec d = 0 := by
        rw [← Matrix.mulVec_mulVec, hd, Matrix.mulVec_zero]
      have h2 := congrFun h1 i
      have h3 : ((Matrix.of fun i l => g (c l) (z i)) * coeffMatAlt).mulVec d i =
          t (z i) * (∑ b, d b • (σ b).1) (z i) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by
          rw [(hEvalCol z (fun i => Or.inl (minorRows i).2) i b).2]
          ring
      rw [h3, Pi.zero_apply] at h2
      exact (mul_eq_zero.mp h2).resolve_left (ht i).1
    obtain ⟨e, he⟩ := hApprox _ (hSubLe8 hSumMem)
    have he0 : e = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero hDetBound
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      exact (he (minorRows i).1 (Or.inl (minorRows i).2)).symm.trans (hSumVanish i)
    have hRestrictZero : restrictMap (∑ b, d b • (σ b).1) = 0 := by
      funext x
      rw [hRestrictApply, he x.1 (Or.inl x.2), he0]
      simp
    have h := (Fintype.linearIndependent_iff.mp hSigmaSpec) d (by
      refine Eq.trans ?_ hRestrictZero
      rw [map_sum]
      simp only [map_smul, Function.comp_apply])
    funext b
    exact h b
  exact X.log_gap_le_hadamardDefects v (Matrix.of fun i l => g (c l) (z i)) (Matrix.of fun i l => g (c l) (z' i)) coeffMat coeffMatAlt
    _ _ a a' hDetBound hdet' hMulVecInj (hdiag z (fun i => Or.inl (minorRows i).2) (fun i => (ht i).1))
    (hdiag z' (fun i => Or.inr (rowSelection i).2) (fun i => (ht i).2)) ha hla hProdLe26

end TwoEmbeddingInterpolation
