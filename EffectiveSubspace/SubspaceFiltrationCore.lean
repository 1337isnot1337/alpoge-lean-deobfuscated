import EffectiveSubspace.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subspace Filtration Core: Logarithmic Bounds, Unit-Sum Specifications, and Place Estimates

Reading edition of project 11:
- `P.M41196` (lines 11–97): logarithmic subspace bounds, unit-sum height bounds, and general
  position proximity specifications
- `P.M96122` (lines 9–42): reduction interfaces and parameter re-indexing helpers
- `P.M93886` (lines 9–25): general-position proximity reduction specification and parameter helper
- `P.M84579` (lines 20–180): determinant, adjugate, sorting, and single-place proximity bounds
- `P.M19065` (lines 12–236): place sum inequalities, product formula log identity, and
  determinant height estimates
- `P.M30612` (lines 11–117): height monotonicity and `overhead_nonneg_spec : OverheadNonnegSpec`
-/

open scoped BigOperators
open Matrix NumberField

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Subspace Filtration Specifications (`P.M41196`, `P.M96122`, `P.M93886`) -/

section FiltrationSpecs

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M41196 · lines 13–16
def subspaceLogDefect {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) (x : Fin n → K) : ℝ :=
  ((∑ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (fI w i) ⬝ᵥ x))) +
    ∑ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v x / v (L (fF v i) ⬝ᵥ x))) / (Module.finrank ℚ K : ℝ)

end FiltrationSpecs

-- Project 11 · P.M41196 · lines 18–30
def SubspaceLogBoundAt (n R d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight y ≤ A * archimedeanOverhead L → y ⬝ᵥ x ≠ 0) →
      (A : ℝ) * archimedeanOverhead L < affineHeight x →
      ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
        (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
        subspaceLogDefect L T fI fF x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x +
          (n.choose 2 : ℝ) * (Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ))

def SubspaceLogExistentialBound : Prop := ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, SubspaceLogBoundAt n R d t A
def SubspaceLogExplicitBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n R d t : ℕ, 2 ≤ n → SubspaceLogBoundAt n R d t (A n R d t)
def SubspaceLogComputableBound : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ SubspaceLogExplicitBound fun n R d t => A (n, R, d, t)

-- Project 11 · P.M41196 · lines 32–46
def SubspaceLogDecoupledBoundAt (n R d t A B : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (x : Fin n → K), x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight y ≤ B * (1 + listHeight L) → y ⬝ᵥ x ≠ 0) →
      (A : ℝ) * archimedeanOverhead L < affineHeight x →
      ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
        (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
        subspaceLogDefect L T fI fF x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x +
          (n.choose 2 : ℝ) * (Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ))

def SubspaceLogDecoupledExistentialBound : Prop :=
  ∃ B : ℕ → ℕ, ∀ n R d t : ℕ, 2 ≤ n → ∃ A : ℕ, SubspaceLogDecoupledBoundAt n R d t A (B n)
def SubspaceLogDecoupledBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → SubspaceLogDecoupledBoundAt n R d t (A n R d t) (B n)
def SubspaceLogDecoupledComputableBound : Prop :=
  ∃ (A : ℕ × ℕ × ℕ × ℕ → ℕ) (B : ℕ → ℕ), Computable A ∧ Computable B ∧
    SubspaceLogDecoupledBound (fun n R d t => A (n, R, d, t)) B

section UnitSumAndGeneralPosition

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M41196 · lines 48–56
def variationLogHeight (x : Fin (n + 1) → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if ∃ i j, v (x i) ≠ v (x j) then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ)

def NoVanishingSubsum (x : Fin (n + 1) → K) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0

def unitSumForms (n : ℕ) : Fin (n + 1) → Fin n → K :=
  fun r j => if r = 0 ∨ r = j.succ then 1 else 0

end UnitSumAndGeneralPosition

-- Project 11 · P.M41196 · lines 58–71
def UnitSumLogBoundAt (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → NoVanishingSubsum x →
      (A : ℝ) * archimedeanOverhead (unitSumForms (K := K) n) < affineHeight (fun j : Fin n => x j.succ) →
      ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin (n + 1))
        (fF : FinitePlace K → Fin n → Fin (n + 1)), Frames (unitSumForms n) T fI fF →
        subspaceLogDefect (unitSumForms n) T fI fF (fun j : Fin n => x j.succ) ≤
          ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight (fun j : Fin n => x j.succ) +
            (n.choose 2 : ℝ) * (Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ))

def UnitSumLogExistentialBound : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, UnitSumLogBoundAt n d t A
def UnitSumLogExplicitBound (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → UnitSumLogBoundAt n d t (A n d t)
def UnitSumLogComputableBound : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ UnitSumLogExplicitBound fun n d t => A (n, d, t)

section GeneralPositionDefs

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M41196 · lines 73–78
def GeneralPosition {q : ℕ} (L : Fin q → Fin n → K) : Prop :=
  ∀ s : Fin n → Fin q, Function.Injective s → LinearIndependent K fun i => L (s i)

def truncatedProximitySum {q : ℕ} (L : Fin q → Fin n → K) (x : Fin n → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, min ((n.choose 2 : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      (∑ j : Fin q, Real.log (finiteNorm v x * finiteNorm v (L j) / v (L j ⬝ᵥ x)))) / (Module.finrank ℚ K : ℝ)

end GeneralPositionDefs

-- Project 11 · P.M41196 · lines 80–97
def GeneralPositionProximityBoundAt (n q d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin q → Fin n → K, GeneralPosition L → ∀ x : Fin n → K, x ≠ 0 →
      (∀ y : Fin n → K, y ≠ 0 → affineHeight y ≤ A * archimedeanOverhead L → y ⬝ᵥ x ≠ 0) →
      (A : ℝ) * archimedeanOverhead L < affineHeight x →
      ((q : ℝ) - n - 1 / ((t : ℝ) + 1)) * affineHeight x ≤ truncatedProximitySum L x

def GeneralPositionProximityExistentialBound : Prop :=
  ∀ n q d t : ℕ, 2 ≤ n → ∃ A : ℕ, GeneralPositionProximityBoundAt n q d t A
def GeneralPositionProximityExplicitBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n q d t : ℕ, 2 ≤ n → GeneralPositionProximityBoundAt n q d t (A n q d t)
def GeneralPositionProximityComputableBound : Prop :=
  ∃ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A ∧ GeneralPositionProximityExplicitBound fun n q d t => A (n, q, d, t)

def UnitSumHeightBoundAt (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → NoVanishingSubsum x →
      affineHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * variationLogHeight x +
        A * (1 + Real.log |(discr K : ℝ)|)

def UnitSumHeightExistentialBound : Prop := ∀ n d t : ℕ, 2 ≤ n → ∃ A : ℕ, UnitSumHeightBoundAt n d t A
def UnitSumHeightExplicitBound (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → UnitSumHeightBoundAt n d t (A n d t)
def UnitSumHeightComputableBound : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ UnitSumHeightExplicitBound fun n d t => A (n, d, t)

-- Project 11 · P.M96122 · lines 9–42
def LogLeftHandSideSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) (x : Fin n → K), x ≠ 0 →
    (∀ w i, L (fI w i) ⬝ᵥ x ≠ 0) → (∀ v ∈ T, ∀ i, L (fF v i) ⬝ᵥ x ≠ 0) →
      0 < leftHandSide L T fI fF x ∧
        Real.log (leftHandSide L T fI fF x) = -((Module.finrank ℚ K : ℝ) * subspaceLogDefect L T fI fF x)

def RelativeLogHeightPosSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 → 0 < relativeLogHeight x

def OverheadNonnegSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)),
    0 ≤ listHeight L ∧ 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (placeNormProduct T) ∧
      ∀ r, affineHeight (L r) ≤ listHeight L

def UnitSumReductionSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    NoVanishingSubsum x → ∃ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin (n + 1))
      (fF : FinitePlace K → Fin n → Fin (n + 1)), Frames (unitSumForms n) T fI fF ∧
      Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ) = variationLogHeight x ∧
      ((n : ℝ) + 1) * affineHeight x - n * Real.log n ≤
        subspaceLogDefect (unitSumForms n) T fI fF (fun j : Fin n => x j.succ)

def UnitSumTailHeightSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 1 ≤ n → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
    NoVanishingSubsum x →
      affineHeight (fun j : Fin n => x j.succ) ≤ affineHeight x ∧
        affineHeight x ≤ affineHeight (fun j : Fin n => x j.succ) + Real.log n

def UnitSumOverheadSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    archimedeanOverhead (unitSumForms (K := K) n) = 1 + Real.log |(discr K : ℝ)|

def shiftedSubspaceParam (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  max (A n R d (2 * t + 1)) (2 * (t + 1) * n.choose 2 + 1)

def unitSumBoundParam (A : ℕ → ℕ → ℕ → ℕ) (n d t : ℕ) : ℕ :=
  A n d ((t + 1) * (n.choose 2 + 1)) + 2 * n * n

-- Project 11 · P.M93886 · lines 9–25
def TruncatedProximityNonnegSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K) (x : Fin n → K),
    0 ≤ truncatedProximitySum L x

def GeneralPositionNonzeroSpec : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n ≤ q →
    GeneralPosition L → ∀ j, L j ≠ 0

def GeneralPositionProximityReductionSpec (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n q : ℕ) (L : Fin q → Fin n → K), 1 ≤ n → n < q →
    GeneralPosition L → ∀ x : Fin n → K, x ≠ 0 → (∀ j, L j ⬝ᵥ x ≠ 0) →
    ∃ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin q) (fF : FinitePlace K → Fin n → Fin q),
      Frames L T fI fF ∧
      (q : ℝ) * affineHeight x ≤ subspaceLogDefect L T fI fF x + truncatedProximitySum L x -
        (n.choose 2 : ℝ) * (Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ)) +
        C n q * archimedeanOverhead L

def generalPositionParam (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (n q d t : ℕ) : ℕ :=
  max (A n q d (2 * t + 1)) (2 * (t + 1) * C n q + 1)

/-! ## Local Matrix, Determinant, and Proximity Bounds (`P.M84579`) -/

section LocalMatrixBounds

variable {K : Type} [Field K]

-- Project 11 · P.M84579 · lines 20–32
theorem abs_det_le_of_sum_bound (abv : AbsoluteValue K ℝ) (k : ℕ → ℝ)
    (hk : ∀ {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ), 0 ≤ B → (∀ i ∈ t, abv (f i) ≤ B) →
      abv (∑ i ∈ t, f i) ≤ k t.card * B)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i j, abv (A i j) ≤ c) :
    abv A.det ≤ k n.factorial * c ^ n := by
  rw [Matrix.det_apply]
  have h := hk (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun σ => Equiv.Perm.sign σ • ∏ i, A (σ i) i) (c ^ n) (pow_nonneg hc n) (fun σ _ => by
      rw [abv.map_units_int_smul, abv.map_prod]
      calc ∏ i, abv (A (σ i) i) ≤ ∏ _i : Fin n, c :=
            Finset.prod_le_prod₀ (fun i _ => abv.nonneg _) (fun i _ => hA _ _)
        _ = c ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h

-- Project 11 · P.M84579 · lines 34–68
theorem abs_det_mul_le_of_mulVec_bound (abv : AbsoluteValue K ℝ) (k : ℕ → ℝ) (hk0 : ∀ m, 0 ≤ k m)
    (hk : ∀ {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ), 0 ≤ B → (∀ i ∈ t, abv (f i) ≤ B) →
      abv (∑ i ∈ t, f i) ≤ k t.card * B)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) {c : ℝ} (hA : ∀ i j, abv (A i j) ≤ c) (x : Fin n → K)
    {Y : ℝ} (hY0 : 0 ≤ Y) (hY : ∀ i, abv ((A *ᵥ x) i) ≤ Y) (i : Fin n) :
    abv A.det * abv (x i) ≤ k n * (k n.factorial * max 1 c ^ n) * Y := by
  classical
  have hM : (0 : ℝ) ≤ max 1 c := le_max_of_le_left zero_le_one
  have hadj : ∀ a b, abv (A.adjugate a b) ≤ k n.factorial * max 1 c ^ n := by
    intro a b
    rw [Matrix.adjugate_apply]
    refine abs_det_le_of_sum_bound abv k hk _ hM fun r s => ?_
    rw [Matrix.updateRow_apply]
    split_ifs with h
    · rw [Pi.single_apply]
      split_ifs
      · rw [abv.map_one]; exact le_max_left _ _
      · rw [abv.map_zero]; exact hM
    · exact (hA r s).trans (le_max_right _ _)
  have hmulVec : A.adjugate *ᵥ (A *ᵥ x) = A.det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have heq : A.det * x i = ∑ j, A.adjugate i j * (A *ᵥ x) j := by
    have h := congrFun hmulVec i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    rfl
  have hB : 0 ≤ k n.factorial * max 1 c ^ n * Y :=
    mul_nonneg (mul_nonneg (hk0 _) (pow_nonneg hM _)) hY0
  have h := hk (Finset.univ : Finset (Fin n)) (fun j => A.adjugate i j * (A *ᵥ x) j) _ hB
    (fun j _ => by
      rw [abv.map_mul]
      exact mul_le_mul (hadj i j) (hY j) (abv.nonneg _) (mul_nonneg (hk0 _) (pow_nonneg hM _)))
  rw [Finset.card_univ, Fintype.card_fin, ← heq, abv.map_mul] at h
  calc abv A.det * abv (x i) ≤ k n * (k n.factorial * max 1 c ^ n * Y) := h
    _ = k n * (k n.factorial * max 1 c ^ n) * Y := by ring

-- Project 11 · P.M84579 · lines 70–85
theorem exists_injective_sort_le {q n : ℕ} (hnq : n ≤ q) (g : Fin q → ℝ) :
    ∃ fr : Fin n → Fin q, Function.Injective fr ∧ ∀ j, j ∉ Set.range fr → ∀ i, g (fr i) ≤ g j := by
  refine ⟨fun i => Tuple.sort g (Fin.castLE hnq i), fun a b h => ?_, fun j hj i => ?_⟩
  · exact Fin.castLE_injective hnq ((Tuple.sort g).injective h)
  · have hm : n ≤ ((Tuple.sort g).symm j : ℕ) := by
      by_contra hlt
      push Not at hlt
      refine hj ⟨⟨_, hlt⟩, ?_⟩
      show Tuple.sort g (Fin.castLE hnq ⟨_, hlt⟩) = j
      rw [show Fin.castLE hnq ⟨_, hlt⟩ = (Tuple.sort g).symm j from Fin.ext rfl]
      exact Equiv.apply_symm_apply _ _
    have hle : Fin.castLE hnq i ≤ (Tuple.sort g).symm j := by
      rw [Fin.le_iff_val_le_val]
      exact le_trans (le_of_lt i.2) hm
    have h := Tuple.monotone_sort g hle
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h

-- Project 11 · P.M84579 · lines 87–180
theorem local_proximity_sum_le_frame (abv : AbsoluteValue K ℝ) (k : ℕ → ℝ) (hk0 : ∀ m, 0 ≤ k m)
    (hk : ∀ {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ), 0 ≤ B → (∀ i ∈ t, abv (f i) ≤ B) →
      abv (∑ i ∈ t, f i) ≤ k t.card * B)
    {n q : ℕ} (hn : 1 ≤ n) (L : Fin q → Fin n → K) (x : Fin n → K) (hx : x ≠ 0)
    (hLx : ∀ j, L j ⬝ᵥ x ≠ 0) (fr : Fin n → Fin q) (hfr : Function.Injective fr)
    (hmin : ∀ j, j ∉ Set.range fr → ∀ i, abv (L (fr i) ⬝ᵥ x) ≤ abv (L j ⬝ᵥ x))
    (hD : 0 < abv (Matrix.of fun i j => L (fr i) j).det) (hκ : 0 < k n * k n.factorial) :
    ∑ j, Real.log ((⨆ i, abv (x i)) * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      ∑ i, Real.log ((⨆ i', abv (x i')) / abv (L (fr i) ⬝ᵥ x)) +
        ((n : ℝ) + ((q - n : ℕ) : ℝ) * ((n : ℝ) + 1)) * Real.log (max 1 (⨆ j, ⨆ i, abv (L j i))) +
        ((q - n : ℕ) : ℝ) * (Real.log (k n * k n.factorial) -
          Real.log (abv (Matrix.of fun i j => L (fr i) j).det)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (fr i) j with hA
  set Nx : ℝ := ⨆ i, abv (x i) with hNx
  set M : ℝ := max 1 (⨆ j, ⨆ i, abv (L j i)) with hM
  set κ : ℝ := k n * k n.factorial with hκ_def
  set D : ℝ := abv A.det with hD_def
  have hNx_pos : 0 < Nx := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [hNx]
    exact (abv.pos hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => abv (x i))) i)
  have hL_ne : ∀ j, L j ≠ 0 := fun j h => hLx j (by rw [h, zero_dotProduct])
  have hL_pos : ∀ j, 0 < ⨆ i, abv (L j i) := by
    intro j
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hL_ne j)
    exact (abv.pos hi).trans_le (le_ciSup (Finite.bddAbove_range (fun i => abv (L j i))) i)
  have hL_le_M : ∀ j, (⨆ i, abv (L j i)) ≤ M := fun j => by
    rw [hM]
    exact le_max_of_le_right (le_ciSup (Finite.bddAbove_range (fun j => ⨆ i, abv (L j i))) j)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM1
  have hL_entry_le : ∀ j i, abv (L j i) ≤ M := fun j i =>
    (le_ciSup (Finite.bddAbove_range (fun i => abv (L j i))) i).trans (hL_le_M j)
  have hpos : ∀ j, 0 < abv (L j ⬝ᵥ x) := fun j => abv.pos (hLx j)
  have hsplit : ∀ j, Real.log (Nx * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) =
      Real.log (Nx / abv (L j ⬝ᵥ x)) + Real.log (⨆ i, abv (L j i)) := by
    intro j
    rw [mul_div_right_comm, Real.log_mul (div_pos hNx_pos (hpos j)).ne' (hL_pos j).ne']
  have hframe : ∀ j, Real.log (Nx * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      Real.log (Nx / abv (L j ⬝ᵥ x)) + Real.log M := by
    intro j
    rw [hsplit j]
    linarith [Real.log_le_log (hL_pos j) (hL_le_M j)]
  have hnonframe : ∀ j, j ∉ Set.range fr → Real.log (Nx * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      Real.log M + (Real.log κ + n * Real.log M - Real.log D) := by
    intro j hj
    have hmul : ∀ i, D * abv (x i) ≤ κ * M ^ n * abv (L j ⬝ᵥ x) := by
      intro i
      have h := abs_det_mul_le_of_mulVec_bound abv k hk0 hk A (c := M) (fun a b => hL_entry_le (fr a) b) x
        (abv.nonneg _) (fun a => hmin j hj a) i
      rw [max_eq_right hM1] at h
      calc D * abv (x i) ≤ k n * (k n.factorial * M ^ n) * abv (L j ⬝ᵥ x) := h
        _ = κ * M ^ n * abv (L j ⬝ᵥ x) := by rw [hκ_def]; ring
    have hNx_le : Nx ≤ κ * M ^ n * abv (L j ⬝ᵥ x) / D := by
      rw [hNx]
      exact ciSup_le fun i => (le_div_iff₀ hD).mpr (by rw [mul_comm]; exact hmul i)
    have h1 : Nx / abv (L j ⬝ᵥ x) ≤ κ * M ^ n / D := by
      rw [div_le_div_iff₀ (hpos j) hD]
      exact (le_div_iff₀ hD).mp hNx_le
    have h2 : Real.log (Nx / abv (L j ⬝ᵥ x)) ≤ Real.log κ + n * Real.log M - Real.log D := by
      have h3 := Real.log_le_log (div_pos hNx_pos (hpos j)) h1
      rwa [Real.log_div (mul_pos hκ (pow_pos hM_pos n)).ne' hD.ne',
        Real.log_mul hκ.ne' (pow_pos hM_pos n).ne', Real.log_pow] at h3
    rw [hsplit j]
    linarith [Real.log_le_log (hL_pos j) (hL_le_M j)]
  set s : Finset (Fin q) := Finset.univ.image fr with hs
  have hsum : ∑ j, Real.log (Nx * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) =
      ∑ i, Real.log (Nx * (⨆ i', abv (L (fr i) i')) / abv (L (fr i) ⬝ᵥ x)) +
        ∑ j ∈ sᶜ, Real.log (Nx * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) := by
    rw [← Finset.sum_add_sum_compl s, hs, Finset.sum_image (fun a _ b _ h => hfr h)]
  have hcard : sᶜ.card = q - n := by
    rw [Finset.card_compl, hs, Finset.card_image_of_injective _ hfr, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
  have hA1 : ∑ i, Real.log (Nx * (⨆ i', abv (L (fr i) i')) / abv (L (fr i) ⬝ᵥ x)) ≤
      ∑ i, Real.log (Nx / abv (L (fr i) ⬝ᵥ x)) + n * Real.log M := by
    calc _ ≤ ∑ i, (Real.log (Nx / abv (L (fr i) ⬝ᵥ x)) + Real.log M) :=
          Finset.sum_le_sum fun i _ => hframe (fr i)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  have hA2 : ∑ j ∈ sᶜ, Real.log (Nx * (⨆ i, abv (L j i)) / abv (L j ⬝ᵥ x)) ≤
      ((q - n : ℕ) : ℝ) * (Real.log M + (Real.log κ + n * Real.log M - Real.log D)) := by
    calc _ ≤ ∑ _j ∈ sᶜ, (Real.log M + (Real.log κ + n * Real.log M - Real.log D)) :=
          Finset.sum_le_sum fun j hj => hnonframe j fun ⟨i, hi⟩ =>
            (Finset.mem_compl.mp hj) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum]
  calc _ ≤ (∑ i, Real.log (Nx / abv (L (fr i) ⬝ᵥ x)) + n * Real.log M) +
        ((q - n : ℕ) : ℝ) * (Real.log M + (Real.log κ + n * Real.log M - Real.log D)) :=
        add_le_add hA1 hA2
    _ = _ := by ring

end LocalMatrixBounds

/-! ## Global Place Sum Identities and Determinant Height Bounds (`P.M19065`) -/

section GlobalPlaceBounds

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M19065 · lines 12–21
omit [NumberField K] in
theorem infinitePlace_sum_le (w : InfinitePlace K) {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ)
    (_hB : 0 ≤ B) (h : ∀ i ∈ t, w.1 (f i) ≤ B) : w.1 (∑ i ∈ t, f i) ≤ (t.card : ℝ) * B :=
  (w.1.sum_le t f).trans ((Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))

theorem finitePlace_sum_le (v : FinitePlace K) {ι : Type} (t : Finset ι) (f : ι → K) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ i ∈ t, v.1 (f i) ≤ B) : v.1 (∑ i ∈ t, f i) ≤ 1 * B := by
  rw [one_mul]
  exact Finset.sum_induction _ (fun z => v.1 z ≤ B)
    (fun a b ha hb => (FinitePlace.add_le v a b).trans (max_le ha hb))
    (by rw [v.1.map_zero]; exact hB) h

-- Project 11 · P.M19065 · lines 23–38
theorem product_formula_log_sum {z : K} (hz : z ≠ 0) (U : Finset (FinitePlace K))
    (hU : ∀ v, v ∉ U → v z = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w z) + ∑ v ∈ U, Real.log (v z) = 0 := by
  have hsub : Function.mulSupport (fun v : FinitePlace K => v z) ⊆ (U : Set (FinitePlace K)) := by
    intro v hv
    by_contra h
    exact hv (hU v fun h' => h (Finset.mem_coe.mpr h'))
  have h := prod_abs_eq_one hz
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at h
  have h' := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ =>
      (pow_pos (InfinitePlace.pos_iff.mpr hz) _).ne')
    (Finset.prod_ne_zero_iff.mpr fun v _ => (FinitePlace.pos_iff.mpr hz).ne'),
    Real.log_prod fun w _ => (pow_pos (InfinitePlace.pos_iff.mpr hz) _).ne',
    Real.log_prod fun v _ => (FinitePlace.pos_iff.mpr hz).ne'] at h'
  simpa only [Real.log_pow] using h'

-- Project 11 · P.M19065 · lines 40–52
theorem sum_posLog_inv_eq_sum_posLog (z : K) (U : Finset (FinitePlace K))
    (hU : z ≠ 0 → ∀ v, v ∉ U → v z = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w z)⁻¹ + ∑ v ∈ U, Real.posLog (v z)⁻¹ =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w z) + ∑ v ∈ U, Real.posLog (v z) := by
  by_cases hz : z = 0
  · have hw0 : ∀ w : InfinitePlace K, w z = 0 := fun w => by rw [hz]; exact w.1.map_zero
    have hv0 : ∀ v : FinitePlace K, v z = 0 := fun v => by rw [hz]; exact v.1.map_zero
    simp only [hw0, hv0, _root_.inv_zero]
  · have h := product_formula_log_sum hz U (hU hz)
    have e1 : ∀ a : ℝ, Real.posLog a⁻¹ = Real.posLog a - Real.log a := fun a => by
      have := Real.posLog_sub_posLog_inv (x := a)
      linarith
    simp only [e1, mul_sub, Finset.sum_sub_distrib]
    linarith

-- Project 11 · P.M19065 · lines 54–63
theorem finiteNorm_eq_one_of_eq_one {n : ℕ} {y : Fin n → K} (hy : y ≠ 0) (v : FinitePlace K)
    (h : ∀ i, y i ≠ 0 → v (y i) = 1) : finiteNorm v y = 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have : Nonempty (Fin n) := ⟨i₀⟩
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · by_cases hi : y i = 0
    · rw [hi]; exact le_of_eq_of_le v.1.map_zero zero_le_one
    · exact le_of_eq (h i hi)
  · rw [← h i₀ hi₀]
    exact le_ciSup (Finite.bddAbove_range (fun i => v (y i))) i₀

-- Project 11 · P.M19065 · lines 65–77
theorem sum_log_norm_nonneg {n : ℕ} {y : Fin n → K} (hy : y ≠ 0)
    (U : Finset (FinitePlace K)) (hU : ∀ i, y i ≠ 0 → ∀ v, v ∉ U → v (y i) = 1) :
    0 ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w y) +
      ∑ v ∈ U, Real.log (finiteNorm v y) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have h0 := product_formula_log_sum hi₀ U (hU i₀ hi₀)
  rw [← h0]
  refine add_le_add (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (Finset.sum_le_sum fun v _ => ?_)
  · exact Real.log_le_log (InfinitePlace.pos_iff.mpr hi₀)
      (le_ciSup (Finite.bddAbove_range (fun i => w (y i))) i₀)
  · exact Real.log_le_log (FinitePlace.pos_iff.mpr hi₀)
      (le_ciSup (Finite.bddAbove_range (fun i => v (y i))) i₀)

-- Project 11 · P.M19065 · lines 79–93
theorem log_relativeLogHeight_eq_sum {n : ℕ} (y : Fin n → K) (U : Finset (FinitePlace K))
    (hI : ∀ w, 0 < infiniteNorm w y) (hF : ∀ v, 0 < finiteNorm v y)
    (hU : ∀ v, v ∉ U → finiteNorm v y = 1) :
    Real.log (relativeLogHeight y) = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w y) +
      ∑ v ∈ U, Real.log (finiteNorm v y) := by
  have hsub : Function.mulSupport (fun v : FinitePlace K => finiteNorm v y) ⊆
      (U : Set (FinitePlace K)) := by
    intro v hv
    by_contra h
    exact hv (hU v fun h' => h (Finset.mem_coe.mpr h'))
  unfold relativeLogHeight
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (hI w) _).ne')
    (Finset.prod_ne_zero_iff.mpr fun v _ => (hF v).ne'),
    Real.log_prod fun w _ => (pow_pos (hI w) _).ne', Real.log_prod fun v _ => (hF v).ne']
  simp only [Real.log_pow]

-- Project 11 · P.M19065 · lines 95–106
omit [NumberField K] in
theorem one_le_sup_cons_one (abv : AbsoluteValue K ℝ) {n : ℕ} (l : Fin n → K) :
    1 ≤ ⨆ i, abv ((Fin.cons 1 l : Fin (n + 1) → K) i) := by
  have h := le_ciSup (Finite.bddAbove_range fun i => abv ((Fin.cons 1 l : Fin (n + 1) → K) i)) 0
  rwa [Fin.cons_zero, abv.map_one] at h

omit [NumberField K] in
theorem sup_le_sup_cons_one (abv : AbsoluteValue K ℝ) {n : ℕ} (hn : 1 ≤ n) (l : Fin n → K) :
    (⨆ i, abv (l i)) ≤ ⨆ i, abv ((Fin.cons 1 l : Fin (n + 1) → K) i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ciSup_le fun i => ?_
  have h := le_ciSup (Finite.bddAbove_range fun i => abv ((Fin.cons 1 l : Fin (n + 1) → K) i)) i.succ
  rwa [Fin.cons_succ] at h

-- Project 11 · P.M19065 · lines 108–123
theorem log_max_one_iSup_le_sum_log {q : ℕ} (a b : Fin q → ℝ) (hab : ∀ j, a j ≤ b j)
    (hb : ∀ j, 1 ≤ b j) :
    Real.log (max 1 (⨆ j, a j)) ≤ ∑ j, Real.log (b j) := by
  have hs : 0 ≤ ∑ j, Real.log (b j) := Finset.sum_nonneg fun j _ => Real.log_nonneg (hb j)
  rcases le_total (⨆ j, a j) 1 with h | h
  · rw [max_eq_left h, Real.log_one]
    exact hs
  · rw [max_eq_right h]
    rcases isEmpty_or_nonempty (Fin q) with hq | hq
    · rw [Real.iSup_of_isEmpty] at h
      norm_num at h
    · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := a)
      rw [← hj] at h ⊢
      calc Real.log (a j) ≤ Real.log (b j) := Real.log_le_log (by linarith) (hab j)
        _ ≤ ∑ j, Real.log (b j) :=
          Finset.single_le_sum (fun i _ => Real.log_nonneg (hb i)) (Finset.mem_univ j)

-- Project 11 · P.M19065 · lines 125–172
theorem sum_log_max_one_iSup_le_listHeight {n q : ℕ} (hn : 1 ≤ n) (L : Fin q → Fin n → K)
    (U : Finset (FinitePlace K)) (hU : ∀ j i, L j i ≠ 0 → ∀ v, v ∉ U → v (L j i) = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
      ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j))) ≤
      q * ((Module.finrank ℚ K : ℝ) * listHeight L) := by
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hd
  have hd_pos : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  set c : Fin q → Fin (n + 1) → K := fun j => Fin.cons 1 (L j) with hc
  have hIc : ∀ w j, 1 ≤ infiniteNorm w (c j) := fun w j => one_le_sup_cons_one w.1 (L j)
  have hFc : ∀ v j, 1 ≤ finiteNorm v (c j) := fun v j => one_le_sup_cons_one v.1 (L j)
  have hIL : ∀ w j, infiniteNorm w (L j) ≤ infiniteNorm w (c j) :=
    fun w j => sup_le_sup_cons_one w.1 hn (L j)
  have hFL : ∀ v j, finiteNorm v (L j) ≤ finiteNorm v (c j) :=
    fun v j => sup_le_sup_cons_one v.1 hn (L j)
  have hU_c : ∀ v, v ∉ U → ∀ j, finiteNorm v (c j) = 1 := by
    intro v hv j
    refine le_antisymm (ciSup_le fun i => ?_) (hFc v j)
    refine Fin.cases ?_ (fun i => ?_) i
    · change v ((Fin.cons 1 (L j) : Fin (n + 1) → K) 0) ≤ 1
      rw [Fin.cons_zero]
      exact le_of_eq v.1.map_one
    · change v ((Fin.cons 1 (L j) : Fin (n + 1) → K) i.succ) ≤ 1
      rw [Fin.cons_succ]
      by_cases h : L j i = 0
      · rw [h]; exact le_of_eq_of_le v.1.map_zero zero_le_one
      · exact le_of_eq (hU j i h v hv)
  have hrel : ∀ j, d * formHeight (L j) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w (c j)) +
        ∑ v ∈ U, Real.log (finiteNorm v (c j)) := by
    intro j
    rw [← log_relativeLogHeight_eq_sum (c j) U (fun w => lt_of_lt_of_le one_pos (hIc w j))
      (fun v => lt_of_lt_of_le one_pos (hFc v j)) (fun v hv => hU_c v hv j)]
    have : formHeight (L j) = Real.log (relativeLogHeight (c j)) / d := rfl
    rw [this]
    field_simp
  have hle : ∀ j, formHeight (L j) ≤ listHeight L :=
    fun j => le_ciSup (Finite.bddAbove_range (fun r => formHeight (L r))) j
  calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, Real.log (infiniteNorm w (c j)) +
        ∑ v ∈ U, ∑ j, Real.log (finiteNorm v (c j)) := by
        refine add_le_add (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_
            (Nat.cast_nonneg _))
          (Finset.sum_le_sum fun v _ => ?_)
        · exact log_max_one_iSup_le_sum_log _ _ (hIL w) (hIc w)
        · exact log_max_one_iSup_le_sum_log _ _ (hFL v) (hFc v)
    _ = ∑ j, d * formHeight (L j) := by
        simp only [hrel, Finset.mul_sum, Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (InfinitePlace K))), Finset.sum_comm (s := U)]
    _ ≤ ∑ _j : Fin q, d * listHeight L :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) hd_pos.le
    _ = q * (d * listHeight L) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

-- Project 11 · P.M19065 · lines 174–236
theorem sum_posLog_det_inv_le {n q : ℕ} (L : Fin q → Fin n → K) (s : Fin n → Fin q)
    (U : Finset (FinitePlace K))
    (hU : (Matrix.of fun i j => L (s i) j).det ≠ 0 →
      ∀ v, v ∉ U → v (Matrix.of fun i j => L (s i) j).det = 1) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.posLog (w (Matrix.of fun i j => L (s i) j).det)⁻¹ +
      ∑ v ∈ U, Real.posLog (v (Matrix.of fun i j => L (s i) j).det)⁻¹ ≤
      (Module.finrank ℚ K : ℝ) * Real.log n.factorial +
        n * (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) +
          ∑ v ∈ U, Real.log (max 1 (⨆ j, finiteNorm v (L j)))) := by
  set A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => L (s i) j with hA
  rw [sum_posLog_inv_eq_sum_posLog A.det U hU]
  have hA_le : ∀ (abv : AbsoluteValue K ℝ) (i j : Fin n),
      abv (A i j) ≤ max 1 (⨆ r, ⨆ t, abv (L r t)) := by
    intro abv i j
    refine le_max_of_le_right ((le_ciSup (Finite.bddAbove_range (fun t => abv (L (s i) t)))
        j).trans ?_)
    exact le_ciSup (Finite.bddAbove_range (fun r => ⨆ t, abv (L r t))) (s i)
  have hM1 : ∀ (abv : AbsoluteValue K ℝ), 1 ≤ max 1 (⨆ r, ⨆ t, abv (L r t)) :=
    fun _ => le_max_left _ _
  have hI : ∀ w : InfinitePlace K, Real.posLog (w A.det) ≤
      Real.log n.factorial + n * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) := by
    intro w
    have h := abs_det_le_of_sum_bound w.1 (fun m => (m : ℝ)) (infinitePlace_sum_le w) A
      (le_trans zero_le_one (hM1 w.1)) (hA_le w.1)
    have hf : (1 : ℝ) ≤ n.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hp : 1 ≤ (n.factorial : ℝ) * max 1 (⨆ j, infiniteNorm w (L j)) ^ n :=
      one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ (hM1 w.1))
    calc Real.posLog (w A.det) ≤
          Real.posLog ((n.factorial : ℝ) * max 1 (⨆ j, infiniteNorm w (L j)) ^ n) :=
          Real.posLog_le_posLog (by linarith [apply_nonneg w A.det]) h
      _ = Real.log n.factorial + n * Real.log (max 1 (⨆ j, infiniteNorm w (L j))) := by
          rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hp),
            Real.log_mul (by positivity)
              (pow_pos (lt_of_lt_of_le one_pos (le_max_left 1 (⨆ j, infiniteNorm w (L j)))) n).ne',
            Real.log_pow]
  have hF : ∀ v : FinitePlace K, Real.posLog (v A.det) ≤
      n * Real.log (max 1 (⨆ j, finiteNorm v (L j))) := by
    intro v
    have h := abs_det_le_of_sum_bound v.1 (fun _ => (1 : ℝ)) (finitePlace_sum_le v) A
      (le_trans zero_le_one (hM1 v.1)) (hA_le v.1)
    have hp : 1 ≤ max 1 (⨆ j, finiteNorm v (L j)) ^ n := one_le_pow₀ (hM1 v.1)
    calc Real.posLog (v A.det) ≤ Real.posLog (max 1 (⨆ j, finiteNorm v (L j)) ^ n) :=
          Real.posLog_le_posLog (by linarith [apply_nonneg v A.det]) (by rw [one_mul] at h; exact h)
      _ = n * Real.log (max 1 (⨆ j, finiteNorm v (L j))) := by
          rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hp), Real.log_pow]
  have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  calc _ ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) *
          (Real.log n.factorial + n * Real.log (max 1 (⨆ j, infiniteNorm w (L j)))) +
        ∑ v ∈ U, n * Real.log (max 1 (⨆ j, finiteNorm v (L j))) :=
        add_le_add (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hI w) (Nat.cast_nonneg _))
          (Finset.sum_le_sum fun v _ => hF v)
    _ = _ := by
        have e : ∀ w : InfinitePlace K, (w.mult : ℝ) *
            (Real.log n.factorial + n * Real.log (max 1 (⨆ j, infiniteNorm w (L j)))) =
            (w.mult : ℝ) * Real.log n.factorial +
              n * ((w.mult : ℝ) * Real.log (max 1 (⨆ j, infiniteNorm w (L j)))) :=
          fun w => by ring
        rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_add_distrib, ← Finset.sum_mul, hmult,
          ← Finset.mul_sum, ← Finset.mul_sum]
        ring

end GlobalPlaceBounds

/-! ## Height Monotonicity and Overhead Nonnegativity (`P.M30612`) -/

section OverheadNonneg

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M30612 · lines 11–34
theorem iSup_succ_le_iSup {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ⨆ i : Fin n, f i.succ ≤ ⨆ j, f j :=
  Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range f) i.succ) (Real.iSup_nonneg hf)

omit [NumberField K] in
theorem infiniteNorm_nonneg (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ infiniteNorm w x :=
  Real.iSup_nonneg fun _ => apply_nonneg w _

theorem finiteNorm_nonneg (v : FinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ finiteNorm v x :=
  Real.iSup_nonneg fun _ => apply_nonneg v _

omit [NumberField K] in
theorem infiniteNorm_le_cons_one (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    infiniteNorm w x ≤ infiniteNorm w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := iSup_succ_le_iSup (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg w _)
  unfold infiniteNorm
  simpa only [Fin.cons_succ] using h

theorem finiteNorm_le_cons_one (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    finiteNorm v x ≤ finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := iSup_succ_le_iSup (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg v _)
  unfold finiteNorm
  simpa only [Fin.cons_succ] using h

-- Project 11 · P.M30612 · lines 35–46
omit [NumberField K] in
private theorem one_le_infiniteNorm_cons_one (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ infiniteNorm w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold infiniteNorm
  simpa only [Fin.cons_zero, map_one] using h

private theorem one_le_finiteNorm_cons_one (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold finiteNorm
  simpa only [Fin.cons_zero, map_one] using h

-- Project 11 · P.M30612 · lines 48–93
theorem hasFiniteMulSupport_finiteNorm_cons_one {n : ℕ} (x : Fin n → K) :
    (fun v : FinitePlace K => finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K)).HasFiniteMulSupport := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace K | x i ≠ 0 ∧ v (x i) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · exact (FinitePlace.hasFiniteMulSupport hi).subset fun v hv => hv.2
  refine hfin.subset fun v hv => ?_
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hno
  apply hv
  refine le_antisymm ?_ (one_le_finiteNorm_cons_one v x)
  unfold finiteNorm
  refine Real.iSup_le (fun j => ?_) zero_le_one
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp only [Fin.cons_zero, map_one, le_refl]
  · rw [Fin.cons_succ]
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hno i hi).le

theorem finprod_finiteNorm_le_cons_one {n : ℕ} (x : Fin n → K) :
    ∏ᶠ v : FinitePlace K, finiteNorm v x ≤
      ∏ᶠ v : FinitePlace K, finiteNorm v (Fin.cons 1 x : Fin (n + 1) → K) := by
  by_cases hf : (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport
  · exact finprod_le_finprod₀ hf (fun v => finiteNorm_nonneg v x) (hasFiniteMulSupport_finiteNorm_cons_one x)
      fun v => finiteNorm_le_cons_one v x
  · rw [finprod_of_not_hasFiniteMulSupport hf]
    exact one_le_finprod fun v => one_le_finiteNorm_cons_one v x

theorem relativeLogHeight_nonneg {n : ℕ} (x : Fin n → K) : 0 ≤ relativeLogHeight x :=
  mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNorm_nonneg w x) _)
    (finprod_nonneg fun v => finiteNorm_nonneg v x)

private theorem one_le_relativeLogHeight_cons_one {n : ℕ} (x : Fin n → K) :
    1 ≤ relativeLogHeight (Fin.cons 1 x : Fin (n + 1) → K) :=
  one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (one_le_infiniteNorm_cons_one w x))
    (one_le_finprod fun v => one_le_finiteNorm_cons_one v x)

theorem relativeLogHeight_le_cons_one {n : ℕ} (x : Fin n → K) :
    relativeLogHeight x ≤ relativeLogHeight (Fin.cons 1 x : Fin (n + 1) → K) :=
  mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infiniteNorm_nonneg w x) _)
      fun w _ => pow_le_pow_left₀ (infiniteNorm_nonneg w x) (infiniteNorm_le_cons_one w x) _)
    (finprod_finiteNorm_le_cons_one x) (finprod_nonneg fun v => finiteNorm_nonneg v x)
    (Finset.prod_nonneg fun w _ => pow_nonneg (infiniteNorm_nonneg w _) _)

-- Project 11 · P.M30612 · lines 95–104
private theorem formHeight_nonneg {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight l :=
  div_nonneg (Real.log_nonneg (one_le_relativeLogHeight_cons_one l)) (Nat.cast_nonneg _)

theorem affineHeight_le_formHeight {n : ℕ} (l : Fin n → K) : affineHeight l ≤ formHeight l := by
  unfold formHeight affineHeight
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases (relativeLogHeight_nonneg l).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (one_le_relativeLogHeight_cons_one l)
  · exact Real.log_le_log h (relativeLogHeight_le_cons_one l)

-- Project 11 · P.M30612 · lines 106–117
theorem overhead_nonneg_spec : OverheadNonnegSpec := by
  intro K _ _ n R L T
  refine ⟨Real.iSup_nonneg fun r => formHeight_nonneg (L r), ?_, ?_,
    fun r => (affineHeight_le_formHeight (L r)).trans (by
      unfold listHeight
      exact le_ciSup (Finite.bddAbove_range fun r => formHeight (L r)) r)⟩
  · refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  · refine Real.log_nonneg (Finset.one_le_prod₀ fun v _ => ?_)
    exact Nat.one_le_cast.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot))

end OverheadNonneg

end EffectiveSubspaceReading
