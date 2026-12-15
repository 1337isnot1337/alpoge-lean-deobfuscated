import EffectiveSubspace.Basic
import EffectiveRoth.EliminationBridge
import RationalAbc.Auxiliary.Calculus
import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Certificates.Ideal
import RationalAbc.Certificates.Lift
import RationalAbc.Membership.Evaluation
import RationalAbc.Membership.Weights
import RationalAbc.Weights.DegreeBound

/-!
# Elimination and Witt Coordinate Lift for Minor Polynomials

Standalone reading edition of the `P.M71628` subtree from project 11:
- `P.M41134` (lines 13–110): minor determinant Witt vectors, universal frame families, two-slot
  coordinate projection/splitting, and the four intermediate ideal/extraction specs
- `P.M53107` (lines 10–240): adjugate linear system for minor determinants over Witt vectors
  (`minorAdjugateSystemSpec`)
- `P.M56317` (lines 11–259): universal polynomial coefficient membership and filtration degree
  bounds (`idealMembershipTransferSpec`)
- `P.M92045` (lines 11–289): two-slot support splitting and weight-loss bounds
  (`twoSlotWeightBoundSpec`)
- `P.M98171` (lines 14–367): Witt Taylor expansion and complement coefficient extraction
  (`complementCoeffExtractionSpec`)
- `P.M06270` (lines 14–455): `TwoVarEliminationSpec` and the assembly `minorEliminationIdeal_of_specs`
- `P.M71628` (lines 10–24): instantiates `TwoVarEliminationSpec` from `EffectiveRothReading.eliminationBound`
  assuming Elimination. Both conclusions in the archive instead use the proof from `P.M61144`.
-/

open scoped BigOperators
open MvPolynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Minor Determinants, Two-Slot Projection, and Intermediate Specs (`P.M41134`) -/

section Defs

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

-- Project 11 · P.M41134 · lines 13–22
def minorDetWitt {N : ℕ} (m : ℕ) (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    WittVector p (WittCoordinatePolynomial K fun _ : ι => m + 1) :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) =>
    wittVariables p (fun _ : ι => m + 1) K (y b (skipIndex j i)))

def universalFrameWittFamily (σ : Type) (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (a : Fin (N - 1) → WittVector p (MvPolynomial σ (WittCoordinatePolynomial K fun _ : ι => m + 1))) :
    WittFamily p (Fin N) (MvPolynomial σ (WittCoordinatePolynomial K fun _ : ι => m + 1)) :=
  fun i => ∑ b, a b * WittVector.map (C : WittCoordinatePolynomial K (fun _ : ι => m + 1) →+* _)
    (wittVariables p (fun _ : ι => m + 1) K (y b i))

end Defs

section Two

variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

-- Project 11 · P.M41134 · lines 28–47
def twoSlotIdx (v : WittCoordIdx fun _ : Fin 2 => m + 1) : WittCoordIdx fun _ : Fin N => m + 1 :=
  ⟨(![j₁, j₂] v.1.1, v.1.2), v.2⟩

variable (p : ℕ)

def complementDigitWeight (v : WittCoordIdx fun _ : Fin N => m + 1) : ℕ :=
  if v.1.1 = j₁ ∨ v.1.1 = j₂ then 0 else p ^ v.1.2

def complementWeight (a : WittMultiIndex fun _ : Fin N => m + 1) : ℕ :=
  Finsupp.weight (complementDigitWeight m j₁ j₂ p) a

variable (K : Type) [Field K]

def splitTwoSlots :
    WittCoordinatePolynomial K (fun _ : Fin N => m + 1) →ₐ[K]
      MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) (WittCoordinatePolynomial K fun _ : Fin 2 => m + 1) :=
  aeval fun v => if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩)
    else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v

def twoSlotCoeff (b : WittMultiIndex fun _ : Fin N => m + 1)
    (P : WittCoordinatePolynomial K fun _ : Fin N => m + 1) :
    WittCoordinatePolynomial K fun _ : Fin 2 => m + 1 :=
  (splitTwoSlots m j₁ j₂ K P).coeff b

end Two

-- Project 11 · P.M41134 · lines 50–109
def IdealMembershipTransferSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
    (N m : ℕ) (y : Fin (N - 1) → Fin N → ι) (Q : WittCoordinatePolynomial K fun _ : Fin N => m + 1)
    (γ : ℝ) (J : Submodule K (WittCoordinatePolynomial K fun _ : ι => m + 1)),
    Q ∈ weightAtMost p (fun _ : Fin N => m + 1) K 1 γ →
    (∀ a : Fin (N - 1) → WittVector p K, evalWitt K (fun _ : Fin N => m + 1) (frameWittFamily p K m N y a) Q ∈ J) →
  ∀ (σ : Type) (c : ℕ)
    (a : Fin (N - 1) → WittVector p (MvPolynomial σ (WittCoordinatePolynomial K fun _ : ι => m + 1))),
    (∀ b, ∀ j ≤ m, ∀ β, ((a b).coeff j).coeff β ∈
      (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * (p : ℤ) ^ j)) →
  ∀ β, (evalWitt K (fun _ : Fin N => m + 1) (universalFrameWittFamily p K σ m N y a) Q).coeff β ∈
    J * weightAtMost p (fun _ : ι => m + 1) K 1 (c * γ)

def MinorAdjugateSystemSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
    (N m : ℕ) (y : Fin (N - 1) → Fin N → ι),
    2 ≤ N → Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2) →
    (∀ l, DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (wittVariables p (fun _ : ι => m + 1) K l)) ∧
    (∀ j, DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
      (minorDetWitt p K m y j)) ∧
    (∀ j, liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j) =
      ((minorDetWitt p K m y j).coeff 0) ^ p ^ m) ∧
    ∀ j₁ j : Fin N, j ≠ j₁ → ∃ c : Fin (N - 1) → WittVector p (WittCoordinatePolynomial K fun _ : ι => m + 1),
      (∀ b, DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * wittVariables p (fun _ : ι => m + 1) K (y b i) =
        if i = j then minorDetWitt p K m y j₁ else 0) ∧
      (∑ b, c b * wittVariables p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        -(minorDetWitt p K m y j).coeff 0

def ComplementCoeffExtractionSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (N m : ℕ)
    (j₁ j₂ : Fin N), j₁ ≠ j₂ →
    ∀ (P : WittCoordinatePolynomial K fun _ : Fin N => m + 1)
      (b : WittMultiIndex fun _ : Fin N => m + 1),
    (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
    (∀ a ∈ P.support, complementWeight m j₁ j₂ p b ≤ complementWeight m j₁ j₂ p a) →
  ∀ (u : Fin 2 → WittVector p S) (t : S)
    (z : WittFamily p (Fin N) (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) S)),
    WittVector.map constantCoeff (z j₁) = u 0 → z j₂ = WittVector.map C (u 1) →
    (∀ v : WittCoordIdx (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) →
  ∀ I : WittMultiIndex fun _ : Fin 2 => m + 1,
    (evalWitt K (fun _ : Fin N => m + 1) z (wittDerivative p K (Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I)
        P)).coeff b =
      t ^ ((m + 1) * complementWeight m j₁ j₂ p b) *
        evalWitt K (fun _ : Fin 2 => m + 1) u (wittDerivative p K I (twoSlotCoeff m j₁ j₂ K b P))

def TwoSlotWeightBoundSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (j₁ j₂ : Fin N), j₁ ≠ j₂ →
  ∀ P : WittCoordinatePolynomial K fun _ : Fin N => m + 1,
    (∀ (b : WittMultiIndex fun _ : Fin N => m + 1) (γ : ℝ),
      (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) →
      P ∈ exactWeight p (fun _ : Fin N => m + 1) K 1 γ →
      twoSlotCoeff m j₁ j₂ K b P ∈
        exactWeight p (fun _ : Fin 2 => m + 1) K 1
          (γ - (complementWeight m j₁ j₂ p b : ℝ) * p / (p : ℝ) ^ (m + 1))) ∧
    (P ≠ 0 → ∃ b : WittMultiIndex fun _ : Fin N => m + 1,
      (∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ∧
      (∀ a ∈ P.support, complementWeight m j₁ j₂ p b ≤ complementWeight m j₁ j₂ p a) ∧
      twoSlotCoeff m j₁ j₂ K b P ≠ 0)

/-! ## Minor Adjugate Linear System (`P.M53107`) -/

section AdjugateWeight

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Filtration S} {m : ℕ}

-- Project 11 · P.M53107 · lines 10–32
private theorem degreeBound_finsetProd {α : Type*} (t : Finset α) {γ : ℤ} {c : α → WittVector p S}
    (h : ∀ i ∈ t, DegreeBound Φ γ m (c i)) : DegreeBound Φ (t.card * γ) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact DegreeBound.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self _ _)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).congr (by push_cast; ring)

private theorem degreeBound_det {n : Type*} [Fintype n] [DecidableEq n] {γ : ℤ}
    (M : Matrix n n (WittVector p S))
    (h : ∀ i j, DegreeBound Φ γ m (M i j)) : DegreeBound Φ (Fintype.card n * γ) m M.det := by
  rw [Matrix.det_apply]
  refine DegreeBound.sum fun σ _ => ?_
  have hp := degreeBound_finsetProd (Φ := Φ) (m := m) Finset.univ fun i _ => h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.neg

private theorem degreeBound_neg_one_pow (k : ℕ) : DegreeBound Φ 0 m ((-1 : WittVector p S) ^ k) :=
  ((DegreeBound.one (p := p) (Φ := Φ) (m := m)).neg.pow k).congr (by simp)

end AdjugateWeight

section SkipIndexHelpers

variable {N : ℕ}

-- Project 11 · P.M53107 · lines 38–62
private theorem skipIndex_injective (j : Fin N) : Function.Injective (skipIndex j) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [skipIndex] at h'
  ext
  split_ifs at h' <;> omega

private theorem exists_skipIndex_eq {j i : Fin N} (h : i ≠ j) : ∃ i' : Fin (N - 1), skipIndex j i' = i := by
  have h1 : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  have := i.2
  have := j.2
  by_cases hl : i.1 < j.1
  · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
    simp only [skipIndex, ite_eq_left hl]
  · refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    simp only [skipIndex, ite_eq_right (by omega : ¬ i.1 - 1 < j.1)]
    omega

private theorem skipIndex_eq_succAbove {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) :
    skipIndex j i = j.succAbove i := by
  have hi : i.1 < n := i.2
  ext
  simp only [skipIndex, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp_all

end SkipIndexHelpers

-- Project 11 · P.M53107 · lines 65–82
private theorem row_dot_cofactor_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (Y : Fin n → Fin (n + 1) → R) (b : Fin n) :
    ∑ i, Y b i * ((-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun b' i' => Y b' (i.succAbove i'))) = 0 := by
  have h0 : Matrix.det (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)) = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm
      (funext fun k => by simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ])
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)).submatrix Fin.succ i.succAbove =
      Matrix.of fun b' i' => Y b' (i.succAbove i') := by
    ext b' i'
    simp
  rw [hs]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

section MinorAdjugateProof

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)

-- Project 11 · P.M53107 · lines 87–233
private theorem wittVariables_digit_degreeBound (l : ι) :
    DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (wittVariables p (fun _ : ι => m + 1) K l) :=
  (variableWeight (p := p) (dep := fun _ : ι => m + 1) (K := K) (n := m + 1) Finset.univ l m).congr
    (by simp)

omit [Fact p.Prime] in
private theorem digitFiltration_mono_univ :
    Monotone (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F :=
  filtration_mono

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem wittVariables_coeff_zero (l : ι) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 =
      X (⟨(l, 0), Nat.succ_pos m⟩ : WittCoordIdx fun _ : ι => m + 1) := by
  simp [wittVariables]
  rfl

private theorem minorDetWitt_degreeBound {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
      (minorDetWitt p K m y j) :=
  ((degreeBound_neg_one_pow (j : ℕ)).mul
    (degreeBound_det _ fun _ _ => wittVariables_digit_degreeBound p K m _)).congr (by simp)

omit [Fintype ι] [DecidableEq ι] in
private theorem minorDetWitt_coeff_zero {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    (minorDetWitt p K m y j).coeff 0 = (-1) ^ (j : ℕ) *
      Matrix.det (Matrix.of fun b i =>
        (wittVariables p (fun _ : ι => m + 1) K (y b (skipIndex j i))).coeff 0) := by
  simp only [← WittVector.constantCoeff_apply, minorDetWitt, map_mul, map_pow, map_neg, map_one,
    RingHom.map_det]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem liftForm_minorDetVarPoly [CharP K p] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j) = (minorDetWitt p K m y j).coeff 0 ^ p ^ m := by
  rw [minorDetWitt_coeff_zero, ← iterateFrobenius_def (p := p)]
  simp only [minorDetVarPoly, map_mul, map_pow, map_neg, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i
  simp [liftForm, iterateFrobenius_def]

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_wittVariables_mul_minorDetWitt_coeff_zero {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j₀ : Fin N)
    (b : Fin (N - 1)) :
    ∑ i, (wittVariables p (fun _ : ι => m + 1) K (y b i)).coeff 0 * (minorDetWitt p K m y i).coeff 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j₀.pos; omega⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (row_dot_cofactor_eq_zero (fun b i => (wittVariables p (fun _ : ι => m + 1) K (y b i)).coeff 0) b)
  rw [minorDetWitt_coeff_zero]
  simp only [skipIndex_eq_succAbove]

omit [Fintype ι] [DecidableEq ι] in
private theorem minorDetWitt_coeff_zero_ne_zero {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) (j : Fin N) :
    (minorDetWitt p K m y j).coeff 0 ≠ 0 := by
  rw [minorDetWitt_coeff_zero]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  let f : Fin (N - 1) × Fin (N - 1) → WittCoordIdx fun _ : ι => m + 1 :=
    fun x => ⟨(y x.1 (skipIndex j x.2), 0), Nat.succ_pos m⟩
  have hf : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 : y b (skipIndex j i) = y b' (skipIndex j i') :=
      congrArg (fun v : WittCoordIdx fun _ : ι => m + 1 => v.1.1) h
    have h2 : ((b, skipIndex j i) : Fin (N - 1) × Fin N) = (b', skipIndex j i') := hy h1
    simp only [Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.1, skipIndex_injective j h2.2⟩
  have hd : Matrix.det (Matrix.of fun b i =>
      (wittVariables p (fun _ : ι => m + 1) K (y b (skipIndex j i))).coeff 0) =
      rename f (Matrix.det (Matrix.mvPolynomialX (Fin (N - 1)) (Fin (N - 1)) K)) := by
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun b i => ?_
    rw [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
      rename_X, wittVariables_coeff_zero]; rfl
  rw [hd]
  exact fun h => Matrix.det_mvPolynomialX_ne_zero (Fin (N - 1)) K
    ((map_eq_zero_iff _ (rename_injective f hf)).1 h)

private theorem minor_adjugate_solution {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) {j₁ j : Fin N}
    (hj : j ≠ j₁) :
    ∃ c : Fin (N - 1) → WittVector p (WittCoordinatePolynomial K fun _ : ι => m + 1),
      (∀ b, DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * wittVariables p (fun _ : ι => m + 1) K (y b i) =
        if i = j then minorDetWitt p K m y j₁ else 0) ∧
      (∑ b, c b * wittVariables p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        -(minorDetWitt p K m y j).coeff 0 := by
  obtain ⟨j', hj'⟩ := exists_skipIndex_eq hj
  let A : Matrix (Fin (N - 1)) (Fin (N - 1)) (WittVector p (WittCoordinatePolynomial K fun _ : ι => m + 1)) :=
    Matrix.of fun b i => wittVariables p (fun _ : ι => m + 1) K (y b (skipIndex j₁ i))
  have hDet : minorDetWitt p K m y j₁ = (-1) ^ (j₁ : ℕ) * A.det := rfl
  have hSol : ∀ i, i ≠ j₁ →
      ∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * wittVariables p (fun _ : ι => m + 1) K (y b i) =
        if i = j then minorDetWitt p K m y j₁ else 0 := by
    intro i hi
    obtain ⟨i', rfl⟩ := exists_skipIndex_eq hi
    have h := congrFun (congrFun (Matrix.adjugate_mul A) j') i'
    rw [Matrix.mul_apply] at h
    simp only [mul_assoc, ← Finset.mul_sum]
    change (-1) ^ (j₁ : ℕ) * ∑ b, A.adjugate j' b * A b i' = _
    rw [h, hDet, Matrix.smul_apply, Matrix.one_apply, ← hj']
    by_cases e : i' = j'
    · subst e
      simp
    · rw [ite_eq_right (Ne.symm e), ite_eq_right fun h' => e (skipIndex_injective j₁ h')]
      simp
  refine ⟨fun b => (-1) ^ (j₁ : ℕ) * A.adjugate j' b, fun b => ?_, hSol, ?_⟩
  · refine ((degreeBound_neg_one_pow (j₁ : ℕ)).mul ?_).congr (zero_add _)
    rw [Matrix.adjugate_apply]
    refine (degreeBound_det (γ := 1) _ fun r s => ?_).congr (by simp)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact DegreeBound.one.mono (digitFiltration_mono_univ p K m) zero_le_one
      · exact DegreeBound.zero
    · exact wittVariables_digit_degreeBound p K m _
  · have hSol0 : ∀ i, i ≠ j₁ → ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (wittVariables p (fun _ : ι => m + 1) K (y b i)).coeff 0 =
          if i = j then (minorDetWitt p K m y j₁).coeff 0 else 0 := by
      intro i hi
      have h := congrArg WittVector.constantCoeff (hSol i hi)
      simp only [map_sum, map_mul, apply_ite WittVector.constantCoeff, map_zero] at h
      simp only [← WittVector.constantCoeff_apply, map_mul]
      exact h
    have hz :
        (∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * wittVariables p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
          (wittVariables p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
    have key : ∑ i, (∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (wittVariables p (fun _ : ι => m + 1) K (y b i)).coeff 0) * (minorDetWitt p K m y i).coeff 0 = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, sum_wittVariables_mul_minorDetWitt_coeff_zero p K m y j b, mul_zero]
    rw [Finset.sum_eq_add j₁ j hj.symm (fun i _ hi => by rw [hSol0 i hi.1, ite_eq_right hi.2, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ← hz,
      hSol0 j hj, ite_eq_left rfl] at key
    have e : (minorDetWitt p K m y j₁).coeff 0 *
        ((∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * wittVariables p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 +
          (minorDetWitt p K m y j).coeff 0) = 0 := by
      rw [← key]
      ring
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (minorDetWitt_coeff_zero_ne_zero p K m y hy j₁)
    · exact eq_neg_of_add_eq_zero_left h

end MinorAdjugateProof

-- Project 11 · P.M53107 · lines 236–240
theorem minorAdjugateSystemSpec : MinorAdjugateSystemSpec := by
  intro p _ K _ _ ι _ _ N m y _ hy
  exact ⟨wittVariables_digit_degreeBound p K m, minorDetWitt_degreeBound p K m y,
    liftForm_minorDetVarPoly p K m y, fun _ _ hj => minor_adjugate_solution p K m y hy hj⟩

/-! ## Universal Frame Evaluation and Ideal Membership Transfer (`P.M56317`) -/

section Universal

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (m : ℕ)

-- Project 11 · P.M56317 · lines 11–132
def universalWittVars {N : ℕ} (b : Fin (N - 1)) :
    WittVector p (MvPolynomial (Fin (N - 1) × ℕ) (WittCoordinatePolynomial K fun _ : ι => m + 1)) :=
  WittVector.mk p fun k => X (b, k)

private theorem map_universalFrameWittFamily {N : ℕ} (y : Fin (N - 1) → Fin N → ι) {S : Type} [CommRing S]
    (ψ : MvPolynomial (Fin (N - 1) × ℕ) (WittCoordinatePolynomial K fun _ : ι => m + 1) →+* S)
    (e : WittCoordinatePolynomial K (fun _ : ι => m + 1) →+* S)
    (f : Fin (N - 1) × ℕ → S) (hX : ∀ v, ψ (X v) = f v) (hC : ∀ u, ψ (C u) = e u) (i : Fin N) :
    WittVector.map ψ (universalFrameWittFamily p K (Fin (N - 1) × ℕ) m N y (universalWittVars p K m) i) =
      ∑ b, WittVector.mk p (fun k => f (b, k)) * WittVector.map e (wittVariables p (fun _ : ι => m + 1) K (y b i)) := by
  simp only [universalFrameWittFamily, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · ext k
    simp [universalWittVars, WittVector.map_coeff, hX]
  · ext k
    simp [WittVector.map_coeff, hC]

private theorem universal_eval_mem_ideal [Infinite K] {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (Q : WittCoordinatePolynomial K fun _ : Fin N => m + 1)
    (J : Submodule K (WittCoordinatePolynomial K fun _ : ι => m + 1))
    (hNN : ∀ a : Fin (N - 1) → WittVector p K, evalWitt K (fun _ : Fin N => m + 1) (frameWittFamily p K m N y a) Q ∈ J)
    (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (evalWitt K (fun _ : Fin N => m + 1)
      (universalFrameWittFamily p K (Fin (N - 1) × ℕ) m N y (universalWittVars p K m)) Q).coeff α ∈ J := by
  set G := evalWitt K (fun _ : Fin N => m + 1)
    (universalFrameWittFamily p K (Fin (N - 1) × ℕ) m N y (universalWittVars p K m)) Q with hG
  have hspec : ∀ x : Fin (N - 1) × ℕ → K,
      aeval (R := WittCoordinatePolynomial K fun _ : ι => m + 1) (fun v => C (x v)) G =
        evalWitt K (fun _ : Fin N => m + 1)
          (frameWittFamily p K m N y fun b => WittVector.mk p fun k => x (b, k)) Q := by
    intro x
    have h := map_evalWitt (K := K)
      ((aeval (R := WittCoordinatePolynomial K fun _ : ι => m + 1) fun v =>
        (C (x v) : WittCoordinatePolynomial K fun _ : ι => m + 1)).restrictScalars K)
      (universalFrameWittFamily p K (Fin (N - 1) × ℕ) m N y (universalWittVars p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have hFam : mapFamily
        (((aeval (R := WittCoordinatePolynomial K fun _ : ι => m + 1) fun v =>
          (C (x v) : WittCoordinatePolynomial K fun _ : ι => m + 1)).restrictScalars K :
            MvPolynomial (Fin (N - 1) × ℕ) (WittCoordinatePolynomial K fun _ : ι => m + 1) →ₐ[K]
              WittCoordinatePolynomial K fun _ : ι => m + 1) :
            MvPolynomial (Fin (N - 1) × ℕ) (WittCoordinatePolynomial K fun _ : ι => m + 1) →+*
              WittCoordinatePolynomial K fun _ : ι => m + 1)
        (universalFrameWittFamily p K (Fin (N - 1) × ℕ) m N y (universalWittVars p K m)) =
          frameWittFamily p K m N y fun b => WittVector.mk p fun k => x (b, k) := by
      funext i
      rw [mapFamily, map_universalFrameWittFamily p K m y _ (RingHom.id _) (fun v => C (x v))
        (fun v => by simp) (fun u => by simp)]
      simp only [frameWittFamily, WittVector.map_id, RingHom.id_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
    rw [hG, h, hFam]
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff J (G.coeff α)).1 fun φ hφ => ?_
  rw [Submodule.mem_dualAnnihilator] at hφ
  set H : MvPolynomial (Fin (N - 1) × ℕ) K := ∑ d ∈ G.support, monomial d (φ (G.coeff d)) with hH
  have heval : ∀ x, eval x H = φ (aeval (R := WittCoordinatePolynomial K fun _ : ι => m + 1) (fun v => C (x v)) G) := by
    intro x
    rw [hH, map_sum, aeval_def, eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hprod : (∏ i ∈ d.support, (C (x i) : WittCoordinatePolynomial K fun _ : ι => m + 1) ^ d i) =
        C (∏ i ∈ d.support, x i ^ d i) := by
      simp [map_prod, map_pow]
    rw [eval_monomial, hprod, Algebra.algebraMap_self, RingHom.id_apply, mul_comm (G.coeff d),
      ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hH0 : H = 0 := MvPolynomial.funext fun x => by
    rw [heval, hspec, map_zero, hφ _ (hNN _)]
  have hcoeff : H.coeff α = φ (G.coeff α) := by
    rw [hH, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  rw [← hcoeff, hH0]
  simp

private theorem universal_eval_weight_bound {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (Q : WittCoordinatePolynomial K fun _ : Fin N => m + 1) (γ : ℝ)
    (hQ : Q ∈ weightAtMost p (fun _ : Fin N => m + 1) K 1 γ) (α : Fin (N - 1) × ℕ →₀ ℕ)
    (hα : α ∈ (evalWitt K (fun _ : Fin N => m + 1)
      (universalFrameWittFamily p K (Fin (N - 1) × ℕ) m N y (universalWittVars p K m)) Q).support) :
    (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ) ≤ γ * (p : ℝ) ^ m := by
  have hz : ∀ i, DegreeBound (weightFiltration (WittCoordinatePolynomial K fun _ : ι => m + 1)
      fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) 1 m
      (universalFrameWittFamily p K (Fin (N - 1) × ℕ) m N y (universalWittVars p K m) i) := by
    intro i
    unfold universalFrameWittFamily
    refine DegreeBound.sum fun b _ => (DegreeBound.mul (δ := 0) ?_ ?_).congr (add_zero 1)
    · intro j _
      simp only [universalWittVars, WittVector.coeff_mk]
      convert variable_mem (R := WittCoordinatePolynomial K fun _ : ι => m + 1)
        (fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) (b, j) using 2
      push_cast
      ring
    · intro j _
      rw [WittVector.map_coeff, zero_mul]
      exact constant_mem _ _
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem := evalWitt_mem_filtration (Q := Q) (K := K) (dep := fun _ : Fin N => m + 1)
    (weightFiltration (WittCoordinatePolynomial K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ =>
      ((p ^ v.2 : ℕ) : ℤ))
    (weightFiltration_mono _)
    (fun c => by rw [MvPolynomial.algebraMap_apply]; exact constant_mem _ _) (g := fun _ => 1)
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ m⌋) (fun a ha => by
      have h := (mem_weightAtMost_iff.1 hQ) a ha
      rw [indexWeight_eq_sum] at h
      simp only [one_mul]
      rw [Int.le_floor]
      push_cast
      calc (∑ l, (slotDegree p a l : ℝ))
          = (∑ l, (1 : Fin N → ℝ) l * ((slotDegree p a l : ℝ) * p / (p : ℝ) ^ (m + 1))) * (p : ℝ) ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Pi.one_apply, one_mul]
            field_simp
            ring
        _ ≤ γ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right h (by positivity))
  have h := (mem_weightFiltration.1 hmem) α hα
  rw [weight_cast] at h
  exact_mod_cast Int.le_floor.1 h

end Universal

section CoeffFiltration

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ)

-- Project 11 · P.M56317 · lines 137–207
private def coeffFiltration (σ : Type) :
    Filtration (MvPolynomial σ (WittCoordinatePolynomial K fun _ : ι => m + 1)) where
  F x :=
    { carrier := {P | ∀ β, P.coeff β ∈ (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x}
      zero_mem' := fun β => by rw [AddMonoidAlgebra.coeff_zero]; exact zero_mem _
      add_mem' := fun hP hR β => by rw [AddMonoidAlgebra.coeff_add]; exact add_mem (hP β) (hR β)
      neg_mem' := fun hP β => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hP β) }
  one := by
    classical
    show ∀ β, _
    intro β
    rw [coeff_one]
    split_ifs
    · exact (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
    · exact zero_mem _
  mul := by
    classical
    intro x y P R hP hR
    show ∀ β, _
    intro β
    rw [coeff_mul]
    exact sum_mem fun d _ => (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).mul (hP _) (hR _)

omit [Fact p.Prime] in
private theorem coeffFiltration_mono (σ : Type) : Monotone (coeffFiltration p K ι m σ).F :=
  fun _ _ hxy _ hP β => filtration_mono hxy (hP β)

omit [Fact p.Prime] in
private theorem finsuppProd_mem_coeffFiltration {N : ℕ} (σ : Type) (c : ℕ)
    (f : Fin (N - 1) × ℕ → MvPolynomial σ (WittCoordinatePolynomial K fun _ : ι => m + 1))
    (hf : ∀ v, f v ∈ (coeffFiltration p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2))
    (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (α.prod fun v e => f v ^ e) ∈
      (coeffFiltration p K ι m σ).F ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℕ)) := by
  have hK : ∀ r : K, algebraMap K (MvPolynomial σ (WittCoordinatePolynomial K fun _ : ι => m + 1)) r ∈
      (coeffFiltration p K ι m σ).F 0 := by
    classical
    intro r β
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · exact filtration_constant _
    · exact zero_mem _
  have h := aeval_of_le_weight (R := K) (coeffFiltration p K ι m σ) (coeffFiltration_mono p K ι m σ) hK
    (fun v => (c : ℤ) * (p : ℤ) ^ v.2) f
    ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℕ))
    (monomial α (1 : K)) (fun v _ => hf v) (fun a ha => by
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finsupp.weight_apply,
        Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
      simp only [nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring)
  rwa [aeval_monomial, map_one, one_mul] at h

private theorem weightAtMost_of_digitFiltration {P : WittCoordinatePolynomial K fun _ : ι => m + 1}
    {x : ℤ} {γ : ℝ}
    (hP : P ∈ (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) ≤ γ * (p : ℝ) ^ m) :
    P ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ := by
  refine mem_weightAtMost_iff.2 fun μ hμ => ?_
  have h1 := (mem_weightFiltration.1 hP) μ hμ
  rw [weight_cast] at h1
  have h2 := scaled_weight_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ μ
  rw [indicator_univ] at h2
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h3 : (Finsupp.weight (digitWeight p (m + 1) Finset.univ) μ : ℝ) ≤ γ * (p : ℝ) ^ m :=
    le_trans (by exact_mod_cast h1) hx
  have h4 : indexWeight p 1 μ * (p : ℝ) ^ (m + 1) ≤ γ * (p : ℝ) ^ (m + 1) := by
    rw [← h2, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 hp.le
  exact le_of_mul_le_mul_right h4 (by positivity)

end CoeffFiltration

-- Project 11 · P.M56317 · lines 210–259
theorem idealMembershipTransferSpec : IdealMembershipTransferSpec := by
  intro p _ K _ _ ι _ _ N m y Q γ J hQ hNN σ c a ha β
  set f : Fin (N - 1) × ℕ → MvPolynomial σ (WittCoordinatePolynomial K fun _ : ι => m + 1) :=
    fun v => if v.2 ≤ m then (a v.1).coeff v.2 else 0 with hf
  have htrunc : evalWitt K (fun _ : Fin N => m + 1) (universalFrameWittFamily p K σ m N y a) Q =
      evalWitt K (fun _ : Fin N => m + 1)
        (universalFrameWittFamily p K σ m N y fun b => WittVector.mk p fun k => f (b, k)) Q := by
    refine DFunLike.congr_fun (evalWitt_congr fun i => ?_) Q
    simp only [universalFrameWittFamily, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine TruncatedWittVector.ext fun k => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_mk]
    simp only [hf, ite_eq_left (Nat.lt_succ_iff.1 k.2)]
  have hφ : evalWitt K (fun _ : Fin N => m + 1)
      (universalFrameWittFamily p K σ m N y fun b => WittVector.mk p fun k => f (b, k)) Q =
      aeval (R := WittCoordinatePolynomial K fun _ : ι => m + 1) f
        (evalWitt K (fun _ : Fin N => m + 1)
          (universalFrameWittFamily p K (Fin (N - 1) × ℕ) m N y (universalWittVars p K m)) Q) := by
    have h := map_evalWitt (K := K) ((aeval (R := WittCoordinatePolynomial K fun _ : ι => m + 1) f).restrictScalars K)
      (universalFrameWittFamily p K (Fin (N - 1) × ℕ) m N y (universalWittVars p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have hFam : mapFamily
        (((aeval (R := WittCoordinatePolynomial K fun _ : ι => m + 1) f).restrictScalars K :
            MvPolynomial (Fin (N - 1) × ℕ) (WittCoordinatePolynomial K fun _ : ι => m + 1) →ₐ[K]
              MvPolynomial σ (WittCoordinatePolynomial K fun _ : ι => m + 1)) :
            MvPolynomial (Fin (N - 1) × ℕ) (WittCoordinatePolynomial K fun _ : ι => m + 1) →+*
              MvPolynomial σ (WittCoordinatePolynomial K fun _ : ι => m + 1))
        (universalFrameWittFamily p K (Fin (N - 1) × ℕ) m N y (universalWittVars p K m)) =
          universalFrameWittFamily p K σ m N y fun b => WittVector.mk p fun k => f (b, k) := by
      funext i
      rw [mapFamily, map_universalFrameWittFamily p K m y _ C f (fun v => by simp) (fun u => by simp)]
      rfl
    rw [h, hFam]
  have hfmem : ∀ v, f v ∈ (coeffFiltration p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2) := by
    intro v β
    simp only [hf]
    split_ifs with hv
    · exact ha v.1 v.2 hv β
    · rw [AddMonoidAlgebra.coeff_zero]; exact zero_mem _
  rw [htrunc, hφ, aeval_def, eval₂_eq, coeff_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [MvPolynomial.algebraMap_eq, coeff_C_mul]
  refine Submodule.mul_mem_mul (universal_eval_mem_ideal p K m y Q J hNN α) ?_
  refine weightAtMost_of_digitFiltration p K ι m (finsuppProd_mem_coeffFiltration p K ι m σ c f hfmem α β) ?_
  have hw := universal_eval_weight_bound p K m y Q γ hQ α hα
  push_cast
  calc (c : ℝ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ)
      ≤ c * (γ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg c)
    _ = c * γ * (p : ℝ) ^ m := by ring

/-! ## Two-Slot Support Splitting and Weight Bounds (`P.M92045`) -/

section Split

variable {N : ℕ} (m : ℕ) (j₁ j₂ : Fin N)

-- Project 11 · P.M92045 · lines 11–132
private def complementPart (α : WittMultiIndex fun _ : Fin N => m + 1) :
    WittMultiIndex fun _ : Fin N => m + 1 :=
  α.filter fun v => ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)

private def twoSlotPart (α : WittMultiIndex fun _ : Fin N => m + 1) :
    WittMultiIndex fun _ : Fin 2 => m + 1 :=
  Finsupp.equivFunOnFinite.symm fun w => α (twoSlotIdx m j₁ j₂ w)

variable {m j₁ j₂}

private theorem twoSlotPart_apply (α : WittMultiIndex fun _ : Fin N => m + 1)
    (w : WittCoordIdx fun _ : Fin 2 => m + 1) :
    twoSlotPart m j₁ j₂ α w = α (twoSlotIdx m j₁ j₂ w) := rfl

private theorem twoSlotPart_add (α β : WittMultiIndex fun _ : Fin N => m + 1) :
    twoSlotPart m j₁ j₂ (α + β) = twoSlotPart m j₁ j₂ α + twoSlotPart m j₁ j₂ β := by
  ext w
  simp only [twoSlotPart_apply, Finsupp.coe_add, Pi.add_apply]

private theorem twoSlotPart_zero : twoSlotPart m j₁ j₂ (0 : WittMultiIndex fun _ : Fin N => m + 1) = 0 := by
  ext w
  simp only [twoSlotPart_apply, Finsupp.coe_zero, Pi.zero_apply]

private theorem complementPart_add (α β : WittMultiIndex fun _ : Fin N => m + 1) :
    complementPart m j₁ j₂ (α + β) = complementPart m j₁ j₂ α + complementPart m j₁ j₂ β := by
  unfold complementPart
  exact Finsupp.filter_add

private theorem complementPart_zero :
    complementPart m j₁ j₂ (0 : WittMultiIndex fun _ : Fin N => m + 1) = 0 := by
  unfold complementPart
  exact Finsupp.filter_zero _

private theorem twoSlotIdx_zero (v : WittCoordIdx fun _ : Fin N => m + 1) (h : v.1.1 = j₁) :
    twoSlotIdx m j₁ j₂ ⟨(0, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [twoSlotIdx, h]) rfl)

private theorem twoSlotIdx_one (v : WittCoordIdx fun _ : Fin N => m + 1) (h : v.1.1 = j₂) :
    twoSlotIdx m j₁ j₂ ⟨(1, v.1.2), v.2⟩ = v :=
  Subtype.ext (Prod.ext (by simp [twoSlotIdx, h]) rfl)

private theorem twoSlotIdx_mem_or (w : WittCoordIdx fun _ : Fin 2 => m + 1) :
    (twoSlotIdx m j₁ j₂ w).1.1 = j₁ ∨ (twoSlotIdx m j₁ j₂ w).1.1 = j₂ := by
  obtain ⟨⟨i, l⟩, hl⟩ := w
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
  · left; simp [twoSlotIdx]
  · right; simp [twoSlotIdx]

private theorem twoSlotIdx_injective (h12 : j₁ ≠ j₂) : Function.Injective (twoSlotIdx m j₁ j₂) := by
  rintro ⟨⟨i, l⟩, hl⟩ ⟨⟨i', l'⟩, hl'⟩ h
  have h1 : ![j₁, j₂] i = ![j₁, j₂] i' := congrArg (fun v => v.1.1) h
  have h2 : l = l' := congrArg (fun v => v.1.2) h
  subst h2
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i <;>
  obtain rfl | rfl := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i' <;>
  first
  | rfl
  | exact absurd (by simpa using h1) h12
  | exact absurd (by simpa using h1.symm) h12

private theorem twoSlotPart_single_fst (h12 : j₁ ≠ j₂) (v : WittCoordIdx fun _ : Fin N => m + 1)
    (h : v.1.1 = j₁) (k : ℕ) :
    twoSlotPart m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(0, v.1.2), v.2⟩ k := by
  ext w
  rw [twoSlotPart_apply]
  by_cases hw : w = ⟨(0, v.1.2), v.2⟩
  · subst hw
    rw [twoSlotIdx_zero v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have hne : twoSlotIdx m j₁ j₂ w ≠ v := fun e =>
      hw (twoSlotIdx_injective h12 (e.trans (twoSlotIdx_zero v h).symm))
    rw [Finsupp.single_apply, ite_eq_right (Ne.symm hne)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem twoSlotPart_single_snd (h12 : j₁ ≠ j₂) (v : WittCoordIdx fun _ : Fin N => m + 1)
    (h : v.1.1 = j₂) (k : ℕ) :
    twoSlotPart m j₁ j₂ (Finsupp.single v k) = Finsupp.single ⟨(1, v.1.2), v.2⟩ k := by
  ext w
  rw [twoSlotPart_apply]
  by_cases hw : w = ⟨(1, v.1.2), v.2⟩
  · subst hw
    rw [twoSlotIdx_one v h, Finsupp.single_eq_same]
    exact Finsupp.single_eq_same.symm
  · have hne : twoSlotIdx m j₁ j₂ w ≠ v := fun e =>
      hw (twoSlotIdx_injective h12 (e.trans (twoSlotIdx_one v h).symm))
    rw [Finsupp.single_apply, ite_eq_right (Ne.symm hne)]
    exact (Finsupp.single_apply_eq_zero.mpr fun e => absurd e hw).symm

private theorem twoSlotPart_single_other (v : WittCoordIdx fun _ : Fin N => m + 1)
    (h : ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)) (k : ℕ) :
    twoSlotPart m j₁ j₂ (Finsupp.single v k) = 0 := by
  ext w
  have hne : twoSlotIdx m j₁ j₂ w ≠ v := fun e => h (by rw [← e]; exact twoSlotIdx_mem_or w)
  simp [twoSlotPart_apply, Ne.symm hne]

private theorem complementPart_single_slot (v : WittCoordIdx fun _ : Fin N => m + 1)
    (h : v.1.1 = j₁ ∨ v.1.1 = j₂) (k : ℕ) :
    complementPart m j₁ j₂ (Finsupp.single v k) = 0 := by
  unfold complementPart
  exact Finsupp.filter_single_of_neg _ (not_not.mpr h)

private theorem complementPart_single_other (v : WittCoordIdx fun _ : Fin N => m + 1)
    (h : ¬(v.1.1 = j₁ ∨ v.1.1 = j₂)) (k : ℕ) :
    complementPart m j₁ j₂ (Finsupp.single v k) = Finsupp.single v k := by
  unfold complementPart
  exact Finsupp.filter_single_of_pos _ h

private theorem split_multiIndex_eq (_h12 : j₁ ≠ j₂) {α β : WittMultiIndex fun _ : Fin N => m + 1}
    (hi : twoSlotPart m j₁ j₂ α = twoSlotPart m j₁ j₂ β)
    (ho : complementPart m j₁ j₂ α = complementPart m j₁ j₂ β) :
    α = β := by
  ext v
  by_cases h1 : v.1.1 = j₁
  · have e : α (twoSlotIdx m j₁ j₂ ⟨(0, v.1.2), v.2⟩) = β (twoSlotIdx m j₁ j₂ ⟨(0, v.1.2), v.2⟩) :=
      DFunLike.congr_fun hi ⟨(0, v.1.2), v.2⟩
    rwa [twoSlotIdx_zero v h1] at e
  · by_cases h2 : v.1.1 = j₂
    · have e : α (twoSlotIdx m j₁ j₂ ⟨(1, v.1.2), v.2⟩) = β (twoSlotIdx m j₁ j₂ ⟨(1, v.1.2), v.2⟩) :=
        DFunLike.congr_fun hi ⟨(1, v.1.2), v.2⟩
      rwa [twoSlotIdx_one v h2] at e
    · have e := DFunLike.congr_fun ho v
      simpa [complementPart, Finsupp.filter_apply, h1, h2] using e

end Split

-- Project 11 · P.M92045 · lines 135–141
private theorem monomial_zero_one {σ R : Type*} [CommSemiring R] : (monomial (0 : σ →₀ ℕ) (1 : R)) = 1 := by
  rw [← C_apply, C_1]

private theorem monomial_add_one {σ R : Type*} [CommSemiring R] (s s' : σ →₀ ℕ) :
    (monomial (s + s') (1 : R)) = monomial s 1 * monomial s' 1 := by
  rw [monomial_mul_monomial, mul_one]

section SplitEval

variable {N m : ℕ} {j₁ j₂ : Fin N} {K : Type} [Field K]

-- Project 11 · P.M92045 · lines 146–199
private theorem splitTwoSlots_X (v : WittCoordIdx fun _ : Fin N => m + 1) :
    splitTwoSlots m j₁ j₂ K (X v) = if v.1.1 = j₁ then C (X ⟨(0, v.1.2), v.2⟩)
      else if v.1.1 = j₂ then C (X ⟨(1, v.1.2), v.2⟩) else X v := by
  simp only [splitTwoSlots, aeval_X]

private theorem splitTwoSlots_monomial_single (h12 : j₁ ≠ j₂)
    (v : WittCoordIdx fun _ : Fin N => m + 1) (k : ℕ) :
    splitTwoSlots m j₁ j₂ K (monomial (Finsupp.single v k) 1) =
      C (monomial (twoSlotPart m j₁ j₂ (Finsupp.single v k)) 1) *
        monomial (complementPart m j₁ j₂ (Finsupp.single v k)) 1 := by
  rw [← X_pow_eq_monomial, map_pow, splitTwoSlots_X]
  by_cases h1 : v.1.1 = j₁
  · rw [ite_eq_left h1, twoSlotPart_single_fst h12 v h1, complementPart_single_slot v (Or.inl h1),
      monomial_zero_one, mul_one, ← map_pow]
    exact congrArg C X_pow_eq_monomial
  · rw [ite_eq_right h1]
    by_cases h2 : v.1.1 = j₂
    · rw [ite_eq_left h2, twoSlotPart_single_snd h12 v h2, complementPart_single_slot v (Or.inr h2),
        monomial_zero_one, mul_one, ← map_pow]
      exact congrArg C X_pow_eq_monomial
    · rw [ite_eq_right h2, twoSlotPart_single_other v (not_or.mpr ⟨h1, h2⟩),
        complementPart_single_other v (not_or.mpr ⟨h1, h2⟩),
        monomial_zero_one, map_one, one_mul, X_pow_eq_monomial]

private theorem splitTwoSlots_monomial_one (h12 : j₁ ≠ j₂) (α : WittMultiIndex fun _ : Fin N => m + 1) :
    splitTwoSlots m j₁ j₂ K (monomial α 1) =
      C (monomial (twoSlotPart m j₁ j₂ α) 1) * monomial (complementPart m j₁ j₂ α) 1 := by
  induction α using Finsupp.induction_linear with
  | zero => simp only [twoSlotPart_zero, complementPart_zero, monomial_zero_one, map_one, mul_one]
  | add α β hα hβ =>
    simp only [twoSlotPart_add, complementPart_add, monomial_add_one, map_mul, hα, hβ]
    ring
  | single v k => exact splitTwoSlots_monomial_single h12 v k

private theorem splitTwoSlots_monomial (h12 : j₁ ≠ j₂)
    (α : WittMultiIndex fun _ : Fin N => m + 1) (c : K) :
    splitTwoSlots m j₁ j₂ K (monomial α c) =
      C (monomial (twoSlotPart m j₁ j₂ α) c) * monomial (complementPart m j₁ j₂ α) 1 := by
  have e : (monomial α c : WittCoordinatePolynomial K fun _ : Fin N => m + 1) = C c * monomial α 1 := by
    rw [C_mul_monomial, mul_one]
  have hC : splitTwoSlots m j₁ j₂ K (C c) = C (C c) := by
    simp only [splitTwoSlots, aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [e, map_mul, hC, splitTwoSlots_monomial_one h12, ← mul_assoc, ← C_mul]
  congr 2
  rw [C_mul_monomial, mul_one]

private theorem twoSlotCoeff_eq_sum (h12 : j₁ ≠ j₂) (b : WittMultiIndex fun _ : Fin N => m + 1)
    (P : WittCoordinatePolynomial K fun _ : Fin N => m + 1) :
    twoSlotCoeff m j₁ j₂ K b P = ∑ α ∈ P.support,
      if complementPart m j₁ j₂ α = b then monomial (twoSlotPart m j₁ j₂ α) (P.coeff α) else 0 := by
  unfold twoSlotCoeff
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [splitTwoSlots_monomial h12, coeff_C_mul, coeff_monomial]
  split_ifs <;> simp_all

end SplitEval

section SplitWeights

variable {N m : ℕ} {j₁ j₂ : Fin N} {p : ℕ}

-- Project 11 · P.M92045 · lines 205–248
private theorem twoSlot_indexWeight_single (w : WittCoordIdx fun _ : Fin 2 => m + 1) (k : ℕ) :
    indexWeight p (1 : Fin 2 → ℝ) (Finsupp.single w k) =
      k * ((p : ℝ) ^ (w.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
  simp [indexWeight, coordWeight, Finsupp.weight_single]

private theorem indexWeight_split (h12 : j₁ ≠ j₂) (α : WittMultiIndex fun _ : Fin N => m + 1) :
    indexWeight p (1 : Fin N → ℝ) α = indexWeight p (1 : Fin 2 → ℝ) (twoSlotPart m j₁ j₂ α) +
      (complementWeight m j₁ j₂ p α : ℝ) * p / (p : ℝ) ^ (m + 1) := by
  induction α using Finsupp.induction_linear with
  | zero => simp [indexWeight, complementWeight, twoSlotPart_zero]
  | add α β hα hβ =>
    simp only [indexWeight, complementWeight, twoSlotPart_add, map_add, Nat.cast_add] at hα hβ ⊢
    rw [hα, hβ]
    ring
  | single v k =>
    by_cases h1 : v.1.1 = j₁
    · have hi : indexWeight p (1 : Fin 2 → ℝ) (twoSlotPart m j₁ j₂ (Finsupp.single v k)) =
          k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
        rw [twoSlotPart_single_fst h12 v h1]
        exact twoSlot_indexWeight_single _ k
      rw [hi]
      simp [indexWeight, complementWeight, complementDigitWeight, coordWeight, Finsupp.weight_single, h1]
    · by_cases h2 : v.1.1 = j₂
      · have hi : indexWeight p (1 : Fin 2 → ℝ) (twoSlotPart m j₁ j₂ (Finsupp.single v k)) =
            k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)) := by
          rw [twoSlotPart_single_snd h12 v h2]
          exact twoSlot_indexWeight_single _ k
        rw [hi]
        simp [indexWeight, complementWeight, complementDigitWeight, coordWeight, Finsupp.weight_single, h2]
      · rw [twoSlotPart_single_other v (not_or.mpr ⟨h1, h2⟩)]
        simp [indexWeight, complementWeight, complementDigitWeight, coordWeight, Finsupp.weight_single, h1, h2]
        ring

private theorem complementWeight_complementPart (α : WittMultiIndex fun _ : Fin N => m + 1) :
    complementWeight m j₁ j₂ p (complementPart m j₁ j₂ α) = complementWeight m j₁ j₂ p α := by
  induction α using Finsupp.induction_linear with
  | zero => rw [complementPart_zero]
  | add α β hα hβ =>
    simp only [complementWeight, complementPart_add, map_add] at hα hβ ⊢
    rw [hα, hβ]
  | single v k =>
    by_cases h : v.1.1 = j₁ ∨ v.1.1 = j₂
    · rw [complementPart_single_slot v h]
      simp [complementWeight, complementDigitWeight, Finsupp.weight_single, h]
    · rw [complementPart_single_other v h]

end SplitWeights

-- Project 11 · P.M92045 · lines 251–289
theorem twoSlotWeightBoundSpec : TwoSlotWeightBoundSpec := by
  intro p _ K _ N m j₁ j₂ h12 P
  refine ⟨fun b γ _ hP => ?_, fun hP0 => ?_⟩
  · rw [twoSlotCoeff_eq_sum h12]
    refine sum_mem fun α hα => ?_
    split_ifs with hb
    · unfold exactWeight
      rw [monomial_mem_restrictSupport]
      left
      have hw : indexWeight p (1 : Fin N → ℝ) α = γ := by
        unfold exactWeight at hP
        rw [mem_restrictSupport_iff] at hP
        exact hP hα
      rw [indexWeight_split h12 α, ← complementWeight_complementPart, hb] at hw
      show indexWeight p (1 : Fin 2 → ℝ) (twoSlotPart m j₁ j₂ α) = _
      linarith
    · exact zero_mem _
  · obtain ⟨d, hd⟩ := ne_zero_iff.mp hP0
    obtain ⟨α₀, hα₀, hmin⟩ := P.support.exists_min_image (complementWeight m j₁ j₂ p)
      ⟨d, mem_support_iff.mpr hd⟩
    refine ⟨complementPart m j₁ j₂ α₀, fun v hv => ?_, fun a ha => ?_, fun h0 => ?_⟩
    · unfold complementPart at hv
      rw [Finsupp.support_filter, Finset.mem_filter] at hv
      exact not_or.mp hv.2
    · rw [complementWeight_complementPart]
      exact hmin a ha
    · have e := congrArg
        (fun q : WittCoordinatePolynomial K fun _ : Fin 2 => m + 1 => q.coeff (twoSlotPart m j₁ j₂ α₀)) h0
      rw [twoSlotCoeff_eq_sum h12, coeff_sum, Finset.sum_eq_single α₀, ite_eq_left rfl, coeff_monomial,
        ite_eq_left rfl] at e
      · exact mem_support_iff.mp hα₀ e
      · intro α _ hne
        split_ifs with hb
        · rw [coeff_monomial, ite_eq_right]
          intro hi
          exact hne (split_multiIndex_eq h12 hi hb)
        · rfl
      · intro h
        exact absurd hα₀ h

/-! ## Witt Taylor Expansion and Complement Coefficient Extraction (`P.M98171`) -/

section Taylor

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

-- Project 11 · P.M98171 · lines 14–44
private theorem mapFamily_comp' {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : WittFamily p ι A) : mapFamily g (mapFamily f z) = mapFamily (g.comp f) z := by
  funext l
  ext j
  simp only [mapFamily, WittVector.map_coeff, RingHom.comp_apply]

private theorem mapFamily_wittVariables {A B : Type} [CommRing A] [CommRing B]
    (f : WittCoordinatePolynomial A dep →+* WittCoordinatePolynomial B dep)
    (hf : ∀ v, f (X v) = X v) : mapFamily f (wittVariables p dep A) = wittVariables p dep B := by
  funext l
  ext1 j
  rw [mapFamily, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [Coord.coeff_lt_depth hj, Coord.coeff_lt_depth hj, hf]
  · simp [wittVariables, hj]

private theorem evalWitt_shift_coeff (x : WittFamily p ι S) (I : WittMultiIndex dep)
    (Q : WittCoordinatePolynomial K dep) :
    (evalWitt K dep (mapFamily (C : S →+* WittCoordinatePolynomial S dep) x + wittVariables p dep S) Q).coeff I =
      evalWitt K dep x (wittDerivative p K I Q) := by
  have h : mapAlgHom (evalWitt K dep x) (expandAtSum p dep K Q) =
      evalWitt K dep (mapFamily (C : S →+* WittCoordinatePolynomial S dep) x + wittVariables p dep S) Q := by
    rw [expandAtSum, map_evalWitt, mapFamily_add, mapFamily_comp',
      mapFamily_wittVariables (A := WittCoordinatePolynomial K dep) (B := S) _ fun v => by
        rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine truncate_eq_iff_lt.2 fun j hj => ?_
    rw [mapFamily, mapFamily, WittVector.map_coeff, WittVector.map_coeff, Coord.coeff_lt_depth hj]
    exact (map_C _ _).trans (congrArg C (evalWitt_X x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

end Taylor

section Shift

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] {N : ℕ} (m : ℕ)
  (j₁ j₂ : Fin N)

-- Project 11 · P.M98171 · lines 52–69
private def twoSlotShiftVars : WittFamily p (Fin N) (WittCoordinatePolynomial S fun _ : Fin N => m + 1) :=
  fun l => if l = j₁ ∨ l = j₂ then wittVariables p (fun _ : Fin N => m + 1) S l else 0

private def liftAndShiftFamily (z : WittFamily p (Fin N) (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) S)) :
    WittFamily p (Fin N) (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1)
      (WittCoordinatePolynomial S fun _ : Fin N => m + 1)) :=
  mapFamily ((mapAlgHom (IsScalarTower.toAlgHom K S (WittCoordinatePolynomial S fun _ : Fin N => m + 1)) :
      MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) S →ₐ[K]
        MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1)
          (WittCoordinatePolynomial S fun _ : Fin N => m + 1)) : _ →+* _) z +
    mapFamily ((IsScalarTower.toAlgHom K (WittCoordinatePolynomial S fun _ : Fin N => m + 1)
      (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1)
        (WittCoordinatePolynomial S fun _ : Fin N => m + 1)) :
      (WittCoordinatePolynomial S fun _ : Fin N => m + 1) →ₐ[K]
        MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1)
          (WittCoordinatePolynomial S fun _ : Fin N => m + 1)) : _ →+* _) (twoSlotShiftVars p S m j₁ j₂)

private def twoSlotShiftedPoint (u : Fin 2 → WittVector p S) :
    Fin 2 → WittVector p (WittCoordinatePolynomial S fun _ : Fin N => m + 1) :=
  fun i => WittVector.map (C : S →+* WittCoordinatePolynomial S fun _ : Fin N => m + 1) (u i) +
    twoSlotShiftVars p S m j₁ j₂ (![j₁, j₂] i)

end Shift

section Extract

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {N m : ℕ} {j₁ j₂ : Fin N}

-- Project 11 · P.M98171 · lines 75–352
omit [Fact (Nat.Prime p)] in
private theorem complementWeight_filter (a : WittMultiIndex fun _ : Fin N => m + 1) :
    complementWeight m j₁ j₂ p (a.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = complementWeight m j₁ j₂ p a := by
  have h0 : complementWeight m j₁ j₂ p (a.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) = 0 := by
    rw [complementWeight, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hv
    rw [complementDigitWeight, ite_eq_left (by tauto), smul_zero]
  conv_rhs => rw [← Finsupp.filter_add_filter_not a fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂]
  unfold complementWeight at h0 ⊢
  rw [map_add, h0, add_zero]

private theorem eq_zero_of_complement_complementWeight_zero {f : WittMultiIndex fun _ : Fin N => m + 1}
    (hf : ∀ v ∈ f.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) (h0 : complementWeight m j₁ j₂ p f = 0) : f = 0 := by
  rw [complementWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h0
  by_contra hne
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 hne
  have hmem : v ∈ f.support := Finsupp.mem_support_iff.2 hv
  have h := h0 v hmem
  rw [complementDigitWeight, ite_eq_right (not_or.2 (hf v hmem)), smul_eq_mul] at h
  exact hv ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

omit [Fact (Nat.Prime p)] in
private theorem evalWitt_complement_monomial {S : Type} [CommRing S] [Algebra K S] (t : S)
    (z : WittFamily p (Fin N) (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) S))
    (hz : ∀ v : WittCoordIdx (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (a : WittMultiIndex fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    evalWitt K (fun _ : Fin N => m + 1) z (monomial a 1) =
      monomial a (t ^ ((m + 1) * complementWeight m j₁ j₂ p a)) := by
  rw [evalWitt, aeval_monomial, map_one, one_mul]
  have e : ∀ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v =
      C ((t ^ ((m + 1) * p ^ v.1.2)) ^ a v) * X v ^ a v := by
    intro v hv
    rw [hz v (ha v hv).1 (ha v hv).2, mul_pow, ← map_pow]
  refine (Finset.prod_congr rfl e).trans ?_
  rw [Finset.prod_mul_distrib, prod_X_pow_eq_monomial, ← map_prod, C_mul_monomial, mul_one]
  congr 1
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, complementWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [complementDigitWeight, ite_eq_right (not_or.2 (ha v hv)), smul_eq_mul]
  ring

private theorem splitTwoSlots_complement_monomial (a : WittMultiIndex fun _ : Fin N => m + 1)
    (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    splitTwoSlots m j₁ j₂ K (monomial a 1) = monomial a 1 := by
  rw [splitTwoSlots, aeval_monomial, map_one, one_mul]
  refine (Finset.prod_congr rfl fun v hv => ?_).trans prod_X_pow_eq_monomial
  dsimp only
  rw [ite_eq_right (ha v hv).1, ite_eq_right (ha v hv).2]

private theorem splitTwoSlots_slots_monomial {S : Type} [CommRing S] [Algebra K S] (h12 : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S)
    (z : WittFamily p (Fin N) (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0)
    (h2 : WittVector.map constantCoeff (z j₂) = u 1)
    (a : WittMultiIndex fun _ : Fin N => m + 1)
    (ha : ∀ v ∈ a.support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) :
    ∃ q : WittCoordinatePolynomial K fun _ : Fin 2 => m + 1,
      splitTwoSlots m j₁ j₂ K (monomial a 1) = C q ∧
      evalWitt K (fun _ : Fin 2 => m + 1) u q =
        constantCoeff (evalWitt K (fun _ : Fin N => m + 1) z (monomial a 1)) := by
  refine ⟨∏ v ∈ a.support,
    X (⟨(if v.1.1 = j₁ then 0 else 1, v.1.2), v.2⟩ : WittCoordIdx fun _ : Fin 2 => m + 1) ^ a v, ?_, ?_⟩
  · rw [splitTwoSlots, aeval_monomial, map_one, one_mul]
    refine (Finset.prod_congr rfl fun v hv => ?_).trans (map_prod C _ _).symm
    dsimp only
    refine (congrArg (· ^ a v) ?_).trans (map_pow C _ _).symm
    split_ifs with h h' <;> first | rfl | exact absurd ⟨h, h'⟩ (ha v hv)
  · have hR : evalWitt K (fun _ : Fin N => m + 1) z (monomial a 1) =
        ∏ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v := by
      rw [evalWitt, aeval_monomial, map_one, one_mul]
      rfl
    rw [hR]
    refine (map_prod _ _ _).trans ((Finset.prod_congr rfl fun v hv => ?_).trans (map_prod _ _ _).symm)
    refine (map_pow _ _ _).trans ((congrArg (· ^ a v) ?_).trans (map_pow _ _ _).symm)
    refine (evalWitt_X u _).trans ?_
    show (u (if v.1.1 = j₁ then 0 else 1)).coeff v.1.2 = constantCoeff ((z v.1.1).coeff v.1.2)
    rw [← WittVector.map_coeff]
    have hv' : v.1.1 = j₁ ∨ v.1.1 = j₂ := by have := ha v hv; tauto
    rcases hv' with h | h
    · rw [ite_eq_left h, h, h1]
    · have h' : v.1.1 ≠ j₁ := fun e => h12 (e.symm.trans h)
      rw [ite_eq_right h', h, h2]

private theorem eval_coeff_eq_twoSlot_eval {S : Type} [CommRing S] [Algebra K S] (h12 : j₁ ≠ j₂)
    (P : WittCoordinatePolynomial K fun _ : Fin N => m + 1)
    (b : WittMultiIndex fun _ : Fin N => m + 1)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)
    (hmin : ∀ a ∈ P.support, complementWeight m j₁ j₂ p b ≤ complementWeight m j₁ j₂ p a)
    (u : Fin 2 → WittVector p S) (t : S)
    (z : WittFamily p (Fin N) (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0)
    (h2 : WittVector.map constantCoeff (z j₂) = u 1)
    (hz : ∀ v : WittCoordIdx (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) :
    (evalWitt K (fun _ : Fin N => m + 1) z P).coeff b =
      t ^ ((m + 1) * complementWeight m j₁ j₂ p b) *
        evalWitt K (fun _ : Fin 2 => m + 1) u (twoSlotCoeff m j₁ j₂ K b P) := by
  rw [twoSlotCoeff]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, map_sum, coeff_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hsmul : monomial α (P.coeff α) = P.coeff α • monomial α (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, map_smul, coeff_smul, coeff_smul, map_smul, mul_smul_comm]
  congr 1
  have hsplit : monomial α (1 : K) = monomial (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) 1 *
      monomial (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) 1 := by
    rw [monomial_mul_monomial, mul_one, Finsupp.filter_add_filter_not]
  have hout : ∀ v ∈ (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂).support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂ := by
    intro v hv
    rw [Finsupp.support_filter, Finset.mem_filter] at hv
    exact hv.2
  have hin : ∀ v ∈ (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)).support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
    intro v hv
    rw [Finsupp.support_filter, Finset.mem_filter] at hv
    exact hv.2
  obtain ⟨q, hq1, hq2⟩ := splitTwoSlots_slots_monomial (K := K) h12 u z h1 h2 _ hin
  have hw : complementWeight m j₁ j₂ p b ≤
      complementWeight m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
    rw [complementWeight_filter]
    exact hmin α hα
  rw [hsplit, map_mul, map_mul, evalWitt_complement_monomial t z hz _ hout,
    splitTwoSlots_complement_monomial _ hout, hq1, coeff_monomial_mul', coeff_monomial_mul', coeff_C]
  by_cases hle : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ≤ b
  · have heq : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = b := by
      refine le_antisymm hle (tsub_eq_zero_iff_le.1 ?_)
      refine eq_zero_of_complement_complementWeight_zero (p := p) (j₁ := j₁) (j₂ := j₂)
        (fun v hv => hb v (Finsupp.support_tsub hv)) ?_
      have h4 : complementWeight m j₁ j₂ p b =
          complementWeight m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) +
          complementWeight m j₁ j₂ p (b - α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hle]
        exact map_add (Finsupp.weight (complementDigitWeight m j₁ j₂ p)) _ _
      omega
    subst heq
    rw [ite_eq_left le_rfl, ite_eq_left le_rfl, tsub_self, ite_eq_left rfl, one_mul, ← constantCoeff_eq, hq2]
  · rw [ite_eq_right hle, ite_eq_right hle, map_zero, mul_zero]

private theorem twoSlotShiftVars_coeff {S : Type} [CommRing S] (v : WittCoordIdx fun _ : Fin N => m + 1) :
    (twoSlotShiftVars p S m j₁ j₂ v.1.1).coeff v.1.2 = if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 := by
  simp only [twoSlotShiftVars]
  split_ifs
  · exact Coord.coeff_index v
  · exact WittVector.zero_coeff _ _ _

private theorem eval_twoSlotShiftVars_coeff {S : Type} [CommRing S] [Algebra K S]
    (J : WittMultiIndex fun _ : Fin N => m + 1) (I : WittMultiIndex fun _ : Fin 2 => m + 1) :
    (evalWitt K (fun _ : Fin N => m + 1) (twoSlotShiftVars p S m j₁ j₂) (monomial J 1)).coeff
        (Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I) =
      if J = Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I then 1 else 0 := by
  rw [evalWitt, aeval_monomial, map_one, one_mul, Finsupp.prod]
  simp only [twoSlotShiftVars_coeff]
  by_cases hsupp : ∀ v ∈ J.support, v.1.1 = j₁ ∨ v.1.1 = j₂
  · have e : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) S) ^ J v = monomial J 1 := by
      rw [← prod_X_pow_eq_monomial]
      exact Finset.prod_congr rfl fun v hv => by rw [ite_eq_left (hsupp v hv)]
    rw [e, coeff_monomial]
  · push Not at hsupp
    obtain ⟨v, hv, hv'⟩ := hsupp
    have hrange : v ∉ Set.range (twoSlotIdx m j₁ j₂) := by
      rintro ⟨w, rfl⟩
      have hσ : ∀ i : Fin 2, ![j₁, j₂] i = j₁ ∨ ![j₁, j₂] i = j₂ := by
        intro i
        fin_cases i <;> simp
      exact (hσ w.1.1).elim hv'.1 hv'.2
    have e0 : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) S) ^ J v = 0 :=
      Finset.prod_eq_zero hv
        (by rw [ite_eq_right (not_or.2 hv'), zero_pow (Finsupp.mem_support_iff.1 hv)])
    rw [e0, ite_eq_right]
    · simp
    intro e
    exact Finsupp.mem_support_iff.1 hv
      (by rw [e]; exact Finsupp.mapDomain_of_notMem_range _ _ hrange)

private theorem liftAndShiftFamily_coeff_extract {S : Type} [CommRing S] [Algebra K S]
    (z : WittFamily p (Fin N) (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) S))
    (P : WittCoordinatePolynomial K fun _ : Fin N => m + 1)
    (b : WittMultiIndex fun _ : Fin N => m + 1) (I : WittMultiIndex fun _ : Fin 2 => m + 1) :
    ((evalWitt K (fun _ : Fin N => m + 1) (liftAndShiftFamily p K S m j₁ j₂ z) P).coeff b).coeff
        (Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I) =
      (evalWitt K (fun _ : Fin N => m + 1) z
        (wittDerivative p K (Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I) P)).coeff b := by
  have key : ∀ (F : MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) S)
      (c : WittCoordinatePolynomial S fun _ : Fin N => m + 1),
      ((mapAlgHom (IsScalarTower.toAlgHom K S (WittCoordinatePolynomial S fun _ : Fin N => m + 1)) F *
        IsScalarTower.toAlgHom K (WittCoordinatePolynomial S fun _ : Fin N => m + 1)
          (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) (WittCoordinatePolynomial S fun _ : Fin N => m + 1)) c).coeff b).coeff
          (Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I) =
        F.coeff b * c.coeff (Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I) := by
    intro F c
    rw [IsScalarTower.toAlgHom_apply, algebraMap_eq, mul_comm, coeff_C_mul, mapAlgHom_apply, coeff_map]
    simp only [RingHom.coe_coe, IsScalarTower.toAlgHom_apply, algebraMap_eq]
    rw [mul_comm, coeff_C_mul]
  rw [liftAndShiftFamily, evalWitt_add _ _ P
    (s := insert (Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I) (expandAtSum p _ K P).support)
    (Finset.subset_insert _ _), coeff_sum, coeff_sum,
    Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _)]
  · rw [← map_evalWitt, ← map_evalWitt, key, eval_twoSlotShiftVars_coeff, ite_eq_left rfl, mul_one]
  · intro J _ hne
    rw [← map_evalWitt, ← map_evalWitt, key, eval_twoSlotShiftVars_coeff, ite_eq_right hne, mul_zero]

private theorem twoSlotShiftedPoint_coeff {S : Type} [CommRing S] [Algebra K S] (h12 : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (I : WittMultiIndex fun _ : Fin 2 => m + 1)
    (Q : WittCoordinatePolynomial K fun _ : Fin 2 => m + 1) :
    (evalWitt K (fun _ : Fin 2 => m + 1) (twoSlotShiftedPoint p S m j₁ j₂ u) Q).coeff
        (Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I) =
      evalWitt K (fun _ : Fin 2 => m + 1) u (wittDerivative p K I Q) := by
  rw [← evalWitt_shift_coeff u I Q, ← coeff_rename_mapDomain _ (twoSlotIdx_injective h12)]
  refine congrArg (fun F : WittCoordinatePolynomial S (fun _ : Fin N => m + 1) =>
      F.coeff (Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I)) ?_
  have h := map_evalWitt ((rename (twoSlotIdx m j₁ j₂)).restrictScalars K :
    (WittCoordinatePolynomial S fun _ : Fin 2 => m + 1) →ₐ[K]
      WittCoordinatePolynomial S fun _ : Fin N => m + 1)
    (mapFamily (C : S →+* WittCoordinatePolynomial S fun _ : Fin 2 => m + 1) u +
      wittVariables p (fun _ : Fin 2 => m + 1) S) Q
  rw [AlgHom.restrictScalars_apply] at h
  rw [h]
  refine DFunLike.congr_fun (evalWitt_congr (p := p) (ι := Fin 2) (K := K)
    (dep := fun _ : Fin 2 => m + 1) (S := WittCoordinatePolynomial S fun _ : Fin N => m + 1) fun i => ?_) Q
  simp only [twoSlotShiftedPoint, mapFamily, Pi.add_apply]
  rw [map_add, map_add, map_add]
  congr 1
  · refine truncate_eq_iff_lt.2 fun k _ => ?_
    simp [WittVector.map_coeff]
  · refine truncate_eq_iff_lt.2 fun k hk => ?_
    have hσ : twoSlotShiftVars p S m j₁ j₂ (![j₁, j₂] i) =
        wittVariables p (fun _ : Fin N => m + 1) S (![j₁, j₂] i) := by
      simp only [twoSlotShiftVars]
      rw [ite_eq_left]
      fin_cases i <;> simp
    rw [hσ, WittVector.map_coeff,
      Coord.coeff_lt_depth (dep := fun _ : Fin N => m + 1) (l := ![j₁, j₂] i) hk,
      Coord.coeff_lt_depth (dep := fun _ : Fin 2 => m + 1) (l := i) hk]
    simp only [RingHom.coe_coe, AlgHom.coe_restrictScalars', rename_X]
    rfl

private theorem map_constantCoeff_liftAndShiftFamily {S : Type} [CommRing S] [Algebra K S]
    (z : WittFamily p (Fin N) (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) S)) (l : Fin N) :
    WittVector.map constantCoeff (liftAndShiftFamily p K S m j₁ j₂ z l) =
      WittVector.map (C : S →+* WittCoordinatePolynomial S fun _ : Fin N => m + 1)
        (WittVector.map constantCoeff (z l)) + twoSlotShiftVars p S m j₁ j₂ l := by
  simp only [liftAndShiftFamily, Pi.add_apply, mapFamily]
  rw [map_add]
  congr 1
  ext k
  simp [WittVector.map_coeff]

private theorem liftAndShiftFamily_complement_coeff {S : Type} [CommRing S] [Algebra K S]
    (z : WittFamily p (Fin N) (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1) S)) (t : S)
    (hz : ∀ v : WittCoordIdx (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (v : WittCoordIdx fun _ : Fin N => m + 1) (h1 : v.1.1 ≠ j₁) (h2 : v.1.1 ≠ j₂) :
    (liftAndShiftFamily p K S m j₁ j₂ z v.1.1).coeff v.1.2 =
      C ((C t : WittCoordinatePolynomial S fun _ : Fin N => m + 1) ^ ((m + 1) * p ^ v.1.2)) * X v := by
  have h0 : twoSlotShiftVars p S m j₁ j₂ v.1.1 = 0 := by
    simp only [twoSlotShiftVars]
    exact ite_eq_right (not_or.2 ⟨h1, h2⟩)
  simp only [liftAndShiftFamily, Pi.add_apply, mapFamily]
  rw [h0, map_zero, add_zero, WittVector.map_coeff, hz v h1 h2]
  simp

end Extract

-- Project 11 · P.M98171 · lines 355–366
theorem complementCoeffExtractionSpec : ComplementCoeffExtractionSpec := by
  intro p _ K _ S _ _ N m j₁ j₂ h12 P b hb hmin u t z h1 hz2 hz I
  have h2 : WittVector.map constantCoeff (z j₂) = u 1 := by
    rw [hz2]
    ext k
    simp [WittVector.map_coeff]
  have hE := eval_coeff_eq_twoSlot_eval (S := WittCoordinatePolynomial S fun _ : Fin N => m + 1)
    h12 P b hb hmin (twoSlotShiftedPoint p S m j₁ j₂ u) (C t) (liftAndShiftFamily p K S m j₁ j₂ z)
    (by rw [map_constantCoeff_liftAndShiftFamily, h1]; simp [twoSlotShiftedPoint])
    (by rw [map_constantCoeff_liftAndShiftFamily, h2]; simp [twoSlotShiftedPoint])
    (fun v h1' h2' => liftAndShiftFamily_complement_coeff z t hz v h1' h2')
  rw [← liftAndShiftFamily_coeff_extract z P b I, hE, ← map_pow, coeff_C_mul,
    twoSlotShiftedPoint_coeff h12 u I]

/-! ## Two-Variable Elimination and Minor Elimination Ideal (`P.M06270`, `P.M71628`) -/

section FiltrationLift

variable {σ S : Type} [CommRing S]

-- Project 11 · P.M06270 · lines 14–42
private def mvPolyFiltration (Φ : Filtration S) : Filtration (MvPolynomial σ S) where
  F x :=
    { carrier := {f | ∀ β, f.coeff β ∈ Φ.F x}
      zero_mem' := fun β => by rw [AddMonoidAlgebra.coeff_zero]; exact zero_mem _
      add_mem' := fun hf hg β => by rw [AddMonoidAlgebra.coeff_add]; exact add_mem (hf β) (hg β)
      neg_mem' := fun hf β => by rw [coeff_neg]; exact neg_mem (hf β) }
  one := fun β => by
    classical
    rw [coeff_one]
    split_ifs
    exacts [Φ.one, zero_mem _]
  mul := fun hf hg β => by
    classical
    rw [coeff_mul]
    exact sum_mem fun x _ => Φ.mul (hf _) (hg _)

private theorem mvPolyFiltration_mono {Φ : Filtration S} (hm : Monotone Φ.F) :
    Monotone (mvPolyFiltration (σ := σ) Φ).F :=
  fun _ _ h _ hf β => hm h (hf β)

private theorem degreeBound_map_C {p : ℕ} [Fact p.Prime] {Φ : Filtration S} {γ : ℤ} {m : ℕ} {a : WittVector p S}
    (ha : DegreeBound Φ γ m a) :
    DegreeBound (mvPolyFiltration (σ := σ) Φ) γ m (WittVector.map (C : S →+* MvPolynomial σ S) a) :=
  fun j hj β => by
    classical
    rw [WittVector.map_coeff, coeff_C]
    split_ifs
    exacts [ha j hj, zero_mem _]

end FiltrationLift

section Lemmas

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

-- Project 11 · P.M06270 · lines 48–79
omit [Fact (Nat.Prime p)] in
private theorem indexWeight_mapDomain_twoSlot {N m : ℕ} (j₁ j₂ : Fin N)
    (I : WittMultiIndex fun _ : Fin 2 => m + 1) :
    indexWeight p 1 (Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I) = indexWeight p 1 I := by
  unfold indexWeight
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  rfl

omit [Fact (Nat.Prime p)] in
private theorem weightAtMost_mono' {ι : Type} {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p dep K 1 γ ≤ weightAtMost p dep K 1 γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem mul_mem_weightAtMost_add {ι : Type} {dep : ι → ℕ} (γ γ' : ℝ) :
    weightAtMost p dep K 1 γ * weightAtMost p dep K 1 γ' ≤ weightAtMost p dep K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weightAtMost ha hb

private theorem pow_mem_weightAtMost {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ : ℝ}
    {Q : WittCoordinatePolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) (r : ℕ) :
    Q ^ r ∈ weightAtMost p dep K ω (r * γ) := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    intro a ha
    rw [← C_1, C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
    simp [indexWeight]
  | succ r ih =>
    rw [pow_succ]
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    have h := mem_weightAtMost_iff.1 (mul_mem_weightAtMost ih hQ) a ha
    exact h.trans (le_of_eq (by push_cast; ring))

private theorem aeval_isHomogeneous {σ τ : Type} {h : MvPolynomial σ K} {δ : ℕ} (hh : h.IsHomogeneous δ)
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).IsHomogeneous 1) : (aeval g h).IsHomogeneous δ := by
  rw [h.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  have hsum : ∑ i ∈ d.support, 1 * d i = δ := by
    have := hh (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  have h1 := (isHomogeneous_C (σ := τ) (h.coeff d)).mul
    (IsHomogeneous.prod d.support (fun i => g i ^ d i) (fun i => 1 * d i) fun i _ => (hg i).pow (d i))
  rw [zero_add, hsum] at h1
  simpa [algebraMap_eq] using h1

end Lemmas

section EvalLiftForm

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

-- Project 11 · P.M06270 · lines 86–111
omit [Fact (Nat.Prime p)] in
private theorem evalWitt_liftForm {ι S : Type} [CommRing S] [Algebra K S] {m : ℕ} (u : WittFamily p ι S)
    (h : MvPolynomial ι K) :
    evalWitt K (fun _ : ι => m + 1) u (liftForm p (fun _ : ι => m + 1) K h) =
      aeval (fun l => (u l).coeff 0 ^ p ^ m) h := by
  rw [liftForm, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f h) (funext fun l => ?_)
  have e : (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 =
      X (⟨(l, 0), Nat.succ_pos m⟩ : WittCoordIdx fun _ : ι => m + 1) := by
    simp [wittVariables]
    rfl
  rw [map_pow, e, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (evalWitt_X (K := K) u _)

private theorem mul_coeff_eq_of_coeff_lt {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R}
    (c : WittVector p R) (h : ∀ j < n, a.coeff j = b.coeff j) {k : ℕ} (hk : k < n) :
    (a * c).coeff k = (b * c).coeff k := by
  have ht : WittVector.truncate n a = WittVector.truncate n b := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2
  have h2 : WittVector.truncate n (a * c) = WittVector.truncate n (b * c) := by
    rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun x => TruncatedWittVector.coeff (⟨k, hk⟩ : Fin n) x) h2
  simpa only [WittVector.coeff_truncate] using h3

end EvalLiftForm

-- Project 11 · P.M06270 · lines 114–118
def TwoVarEliminationSpec : Prop :=
  ∀ (m N₁ p : ℕ) [Fact p.Prime], (N₁ + 2 * m + 4) ^ (4 * m + 2) < p → ∀ (K : Type) [Field K]
    [CharP K p] (Q : WittCoordinatePolynomial K fun _ : Fin 2 => m + 1) (γ : ℝ),
    Q ≠ 0 → Q ∈ exactWeight p _ K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ (N₁ + 2 * m + 4) ^ (4 * m + 2) ∧ liftForm p _ K h ∈ derivativeIdeal p (4 * m + 3) Q

-- Project 11 · P.M06270 · lines 120–454
theorem minorEliminationIdeal_of_specs (hElim : TwoVarEliminationSpec)
    (hC : IdealMembershipTransferSpec) (hR : MinorAdjugateSystemSpec)
    (hE : ComplementCoeffExtractionSpec) (hI : TwoSlotWeightBoundSpec) :
    MinorEliminationIdealSpec := by
  intro p _ K _ _ _ ι _ _ N m B y hN hy hp P₀ γ hP0 hP0wt hγ J hNN j₁ j₂ hj
  have hmono : Monotone (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F :=
    digitFiltration_mono_univ p K m
  obtain ⟨huni, hdetDeg, hdetLift, hAdj⟩ := hR p K ι N m y hN hy
  choose! c hcDeg hcEq hc0 using fun j (h : j ≠ j₁) => hAdj j₁ j h
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set ξ := minorDetWitt p K m y j₁ with hξ
  set t := ξ.coeff 0 with ht
  set yInv := wittPseudoInv p (m + 1) ξ with hyInv
  let s : Fin N → WittVector p (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1)
      (WittCoordinatePolynomial K fun _ : ι => m + 1)) :=
    wittVariables p (fun _ : Fin N => m + 1) (WittCoordinatePolynomial K fun _ : ι => m + 1)
  let otherSlots := Finset.univ.filter fun j : Fin N => j ≠ j₁ ∧ j ≠ j₂
  let mapC : WittVector p (WittCoordinatePolynomial K fun _ : ι => m + 1) →+*
      WittVector p (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1)
        (WittCoordinatePolynomial K fun _ : ι => m + 1)) := WittVector.map C
  let a : Fin (N - 1) → WittVector p (MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1)
      (WittCoordinatePolynomial K fun _ : ι => m + 1)) :=
    fun b => mapC (c j₂ b) + ∑ j ∈ otherSlots, mapC yInv * s j * mapC (c j b)
  let z := universalFrameWittFamily p K (WittCoordIdx fun _ : Fin N => m + 1) m N y a
  have hz : ∀ i, z i = mapC (∑ b, c j₂ b * wittVariables p (fun _ : ι => m + 1) K (y b i)) +
      ∑ j ∈ otherSlots, mapC yInv * s j *
        mapC (∑ b, c j b * wittVariables p (fun _ : ι => m + 1) K (y b i)) := by
    intro i
    simp only [z, universalFrameWittFamily, a, mapC, map_sum, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have hOther : ∀ j ∈ otherSlots, j ≠ j₁ ∧ j ≠ j₂ := fun j hj => (Finset.mem_filter.1 hj).2
  have hzj2 : z j₂ = mapC ξ := by
    rw [hz, hcEq j₂ hj.symm j₂ hj.symm, ite_eq_left rfl, Finset.sum_eq_zero fun j hj' => ?_, add_zero]
    rw [hcEq j (hOther j hj').1 j₂ hj.symm, ite_eq_right (Ne.symm (hOther j hj').2), map_zero, mul_zero]
  have hzOther : ∀ i, i ≠ j₁ → i ≠ j₂ → z i = mapC (ξ * yInv) * s i := by
    intro i hi1 hi2
    rw [hz, hcEq j₂ hj.symm i hi1, ite_eq_right hi2, map_zero, zero_add, Finset.sum_eq_single i]
    · rw [hcEq i hi1 i hi1, ite_eq_left rfl, map_mul]
      ring
    · intro j hj' hji
      rw [hcEq j (hOther j hj').1 i hi1, ite_eq_right (Ne.symm hji), map_zero, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, hi2⟩) hmem
  have hs : ∀ v : WittCoordIdx (fun _ : Fin N => m + 1), (s v.1.1).coeff v.1.2 = X v := by
    intro v
    simp only [s, wittVariables, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hzOtherCoeff : ∀ v : WittCoordIdx (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v := by
    intro v h1 h2
    rw [hzOther _ h1 h2]
    simp only [mapC]
    rw [mul_coeff_eq_of_coeff_lt (b := WittVector.map C (WittVector.teichmuller p t ^ (m + 1))) _
        (fun j hj => ?_) v.2]
    · rw [map_pow, WittVector.map_teichmuller, ← map_pow (WittVector.teichmuller p),
        teichmuller_mul_coeff, hs, ← map_pow, ← map_pow, ← pow_mul]
    · rw [WittVector.map_coeff, WittVector.map_coeff]
      exact congrArg C (witt_pseudo_inv_spec p _ (m + 1) ξ j hj)
  have hMapC0 : ∀ x, WittVector.map constantCoeff (mapC x) = x := by
    intro x
    ext n
    simp [mapC, WittVector.map_coeff]
  have hs0 : ∀ j, WittVector.map constantCoeff (s j) = 0 := by
    intro j
    refine WittVector.ext fun n => ?_
    simp only [s, wittVariables, WittVector.map_coeff, WittVector.coeff_mk, WittVector.zero_coeff]
    split_ifs
    · exact constantCoeff_X (R := WittCoordinatePolynomial K fun _ : ι => m + 1) _
    · exact map_zero _
  have hzj1 : WittVector.map constantCoeff (z j₁) =
      ∑ b, c j₂ b * wittVariables p (fun _ : ι => m + 1) K (y b j₁) := by
    rw [hz, map_add, hMapC0, map_sum]
    simp only [map_mul, hMapC0, hs0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hξdeg := hdetDeg j₁
  have htdeg : t ∈ (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((N - 1 : ℕ) : ℤ) := by
    simpa using hξdeg 0 (Nat.zero_le _)
  have hyInvDeg : DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ)
      ((m : ℤ) * ((N - 1 : ℕ) : ℤ)) m yInv := by
    rw [hyInv, wittPseudoInv]
    refine DegreeBound.sum fun i hi => ?_
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    have h1 := (DegreeBound.teichmuller (p := p) (m := m) htdeg).pow (m + 1 - 1 - i)
    have hsub : DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ)
        ((N - 1 : ℕ) : ℤ) m (ξ - WittVector.teichmuller p t) := by
      rw [sub_eq_add_neg]
      exact hξdeg.add (DegreeBound.teichmuller htdeg).neg
    have h2 := hsub.neg.pow i
    have e : (m + 1 - 1 - i : ℕ) + i = m := by omega
    exact (h1.mul h2).congr (by rw [← add_mul, ← Nat.cast_add, e])
  have hsDeg : ∀ j, DegreeBound (mvPolyFiltration (σ := WittCoordIdx fun _ : Fin N => m + 1)
      (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) 0 m (s j) := by
    have hX1 : ∀ (v : WittCoordIdx fun _ : Fin N => m + 1) (β : WittMultiIndex fun _ : Fin N => m + 1),
        (X v : MvPolynomial (WittCoordIdx fun _ : Fin N => m + 1)
          (WittCoordinatePolynomial K fun _ : ι => m + 1)).coeff β ∈
          (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F 0 := by
      classical
      intro v β
      rw [coeff_X]
      split_ifs
      · exact (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
      · exact zero_mem _
    intro j k _
    show ∀ β, _
    intro β
    simp only [s, wittVariables, WittVector.coeff_mk]
    split_ifs with hk
    · simpa using hX1 ⟨(j, k), hk⟩ β
    · simp
  have haI : ∀ b, DegreeBound (mvPolyFiltration (σ := WittCoordIdx fun _ : Fin N => m + 1)
      (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) (((m + 1) * (N - 1) : ℕ) : ℤ) m (a b) := by
    intro b
    have hm' := mvPolyFiltration_mono (σ := WittCoordIdx fun _ : Fin N => m + 1) hmono
    refine DegreeBound.add ?_ (DegreeBound.sum fun j hj' => ?_)
    · have h0 : (0 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by positivity
      have h1 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      exact (degreeBound_map_C (hcDeg j₂ hj.symm b)).mono hm' (by push_cast; nlinarith)
    · exact (((degreeBound_map_C hyInvDeg).mul (hsDeg j)).mul
        (degreeBound_map_C (hcDeg j (hOther j hj').1 b))).congr (by push_cast; ring)
  obtain ⟨hTwoWt, hex⟩ := hI p K N m j₁ j₂ hj P₀
  obtain ⟨b₀, hb₀Supp, hb₀Min, hPb⟩ := hex hP0
  set w := complementWeight m j₁ j₂ p b₀ with hw
  set Q := twoSlotCoeff m j₁ j₂ K b₀ P₀ with hQ
  let u : Fin 2 → WittVector p (WittCoordinatePolynomial K fun _ : ι => m + 1) :=
    ![∑ b, c j₂ b * wittVariables p (fun _ : ι => m + 1) K (y b j₁), ξ]
  have hK1 : ∀ I₂ : WittMultiIndex fun _ : Fin 2 => m + 1, indexWeight p 1 I₂ ≤ 4 * m + 3 →
      t ^ ((m + 1) * w) * evalWitt K (fun _ : Fin 2 => m + 1) u (wittDerivative p K I₂ Q) ∈
        J * weightAtMost p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ) := by
    intro I₂ hI₂
    have key := hE p K (WittCoordinatePolynomial K fun _ : ι => m + 1) N m j₁ j₂ hj P₀ b₀
      hb₀Supp hb₀Min u t z (by simpa [u] using hzj1) (by simpa [u, mapC] using hzj2) hzOtherCoeff I₂
    rw [← hw, ← hQ] at key
    rw [← key]
    refine hC p K ι N m y _ γ J ?_ ?_ (WittCoordIdx fun _ : Fin N => m + 1) ((m + 1) * (N - 1)) a
      (fun b j hj β => haI b j hj β) b₀
    · have h1 := derivative_exactWeight (Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I₂) hP0wt
      refine mem_weightAtMost_iff.2 fun a' ha' => ?_
      rw [mem_exactWeight_iff.1 h1 a' ha']
      have := indexWeight_nonneg (p := p) (ω := (1 : Fin N → ℝ)) (fun _ => zero_le_one)
        (Finsupp.mapDomain (twoSlotIdx m j₁ j₂) I₂)
      linarith
    · intro a'
      exact hNN a' _ (by rw [indexWeight_mapDomain_twoSlot]; exact hI₂)
  have hγ' := hTwoWt b₀ γ hb₀Supp hP0wt
  rw [← hw, ← hQ] at hγ'
  have hpReal : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpne : (p : ℝ) ≠ 0 := hpReal.ne'
  have hremNonneg : 0 ≤ γ - (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by
    obtain ⟨a', ha'⟩ := MvPolynomial.support_nonempty.2 hPb
    rw [← mem_exactWeight_iff.1 hγ' a' ha']
    exact indexWeight_nonneg (fun _ => zero_le_one) a'
  have hw0 : (0 : ℝ) ≤ (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by positivity
  obtain ⟨h₀, δ₀, hh₀, hh₀Hom, hδ₀, hDerivMem⟩ :=
    hElim m B p ((Nat.le_add_right _ _).trans_lt hp) K Q _ hPb hγ' (by linarith)
  have hgr := mem_span_derivative_products hγ' (homogeneous_lift_exactWeight (fun _ => Nat.le_add_left 1 m) hh₀Hom)
    hDerivMem
  have hu : ∀ l, DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N : ℕ) : ℤ) m
      (u l) := by
    intro l
    fin_cases l
    · show DegreeBound _ ((N : ℕ) : ℤ) m (∑ b, c j₂ b * wittVariables p (fun _ : ι => m + 1) K (y b j₁))
      exact DegreeBound.sum fun b _ => ((hcDeg j₂ hj.symm b).mul (huni _)).congr
        (show ((N - 1 : ℕ) : ℤ) + 1 = ((N : ℕ) : ℤ) by omega)
    · show DegreeBound _ ((N : ℕ) : ℤ) m ξ
      exact hξdeg.mono hmono (show ((N - 1 : ℕ) : ℤ) ≤ ((N : ℕ) : ℤ) by omega)
  have hEvalMem : t ^ ((m + 1) * w) *
      evalWitt K (fun _ : Fin 2 => m + 1) u (liftForm p (fun _ : Fin 2 => m + 1) K h₀) ∈
      J * weightAtMost p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀) := by
    have hsub : Submodule.span K {x | ∃ I : WittMultiIndex fun _ : Fin 2 => m + 1, indexWeight p 1 I ≤ 4 * m + 3 ∧
        ∃ A ∈ weightAtMost p (fun _ : Fin 2 => m + 1) K 1 δ₀, x = wittDerivative p K I Q * A} ≤
        Submodule.comap ((LinearMap.mulLeft K (t ^ ((m + 1) * w))).comp
          (evalWitt K (fun _ : Fin 2 => m + 1) u).toLinearMap)
          (J * weightAtMost p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I₂, hI₂, A, hA, rfl⟩
      show t ^ ((m + 1) * w) * evalWitt K (fun _ : Fin 2 => m + 1) u (wittDerivative p K I₂ Q * A) ∈
        J * weightAtMost p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)
      rw [map_mul, ← mul_assoc]
      have h1 := hK1 I₂ hI₂
      have h2 : evalWitt K (fun _ : Fin 2 => m + 1) u A ∈
          weightAtMost p (fun _ : ι => m + 1) K 1 ((N : ℕ) * (δ₀ : ℝ)) :=
        weight_of_substitution (fun _ => le_rfl) hu hA
      have h3 := Submodule.mul_mem_mul h1 h2
      rw [mul_assoc] at h3
      exact (Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (mul_mem_weightAtMost_add _ _ hb)) h3
    exact hsub hgr
  have hevalH0 : evalWitt K (fun _ : Fin 2 => m + 1) u (liftForm p (fun _ : Fin 2 => m + 1) K h₀) =
      aeval ![-liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j₂),
        liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j₁)] h₀ := by
    rw [evalWitt_liftForm]
    refine congrArg (fun f => aeval f h₀) (funext fun l => ?_)
    fin_cases l
    · show (∑ b, c j₂ b * wittVariables p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 ^ p ^ m =
        -liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j₂)
      rw [hc0 j₂ hj.symm, hdetLift j₂, neg_pow, neg_one_pow_char_pow, neg_one_mul]
    · show ξ.coeff 0 ^ p ^ m = liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j₁)
      rw [hdetLift j₁]
  have hP : 0 < p ^ m := pow_pos hp0 m
  have hdm := Nat.div_add_mod ((m + 1) * w + p ^ m - 1) (p ^ m)
  have hmod := Nat.mod_lt ((m + 1) * w + p ^ m - 1) hP
  set E := ((m + 1) * w + p ^ m - 1) / p ^ m with hE_def
  have hwBound : w ≤ B * p ^ m := by
    have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hpReal m
    have e : (w : ℝ) * p / (p : ℝ) ^ (m + 1) = w / (p : ℝ) ^ m := by
      rw [pow_succ]
      field_simp
    have h1 : (w : ℝ) / (p : ℝ) ^ m ≤ B := by linarith
    rw [div_le_iff₀ hpm] at h1
    exact_mod_cast h1
  have hmw : (m + 1) * w ≤ (m + 1) * (B * p ^ m) := Nat.mul_le_mul_left _ hwBound
  have hEbounds : (m + 1) * w ≤ p ^ m * E ∧ p ^ m * E - (m + 1) * w < p ^ m ∧ E ≤ (m + 1) * B := by
    have e : p ^ m * ((m + 1) * B + 1) = (m + 1) * (B * p ^ m) + p ^ m := by ring
    have h3 : p ^ m * E < p ^ m * ((m + 1) * B + 1) := by
      rw [e]
      generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm hmod
      generalize p ^ m * E = pE at hdm ⊢
      generalize (m + 1) * (B * p ^ m) = Y at hmw ⊢
      generalize (m + 1) * w = X at hdm hmw
      generalize p ^ m = P at hdm hmod hP ⊢
      omega
    refine ⟨?_, ?_, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)⟩
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm hmod
      generalize p ^ m * E = pE at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm hmod hP ⊢
      omega
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm hmod
      generalize p ^ m * E = pE at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm hmod hP ⊢
      omega
  obtain ⟨hElo, hErem, hEhi⟩ := hEbounds
  refine ⟨X 0 ^ E * aeval ![-X 1, X 0] h₀, E + δ₀, ?_, ?_, ?_, ?_⟩
  · have hinv : aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0]
        (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) = h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have e : (fun i : Fin 2 => aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0]
          (![(-X 1 : MvPolynomial (Fin 2) K), X 0] i)) = (X : Fin 2 → MvPolynomial (Fin 2) K) := by
        funext i
        fin_cases i <;> simp
      rw [e, aeval_X_left_apply]
    refine mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) fun h0 => hh₀ ?_
    rw [← hinv, h0, map_zero]
  · refine (isHomogeneous_X_pow (0 : Fin 2) E).mul (aeval_isHomogeneous hh₀Hom _ fun i => ?_)
    fin_cases i
    · simpa using (isHomogeneous_X K (1 : Fin 2)).neg
    · simpa using isHomogeneous_X K (0 : Fin 2)
  · unfold minorHeightExpBound
    generalize (B + 2 * m + 4) ^ (4 * m + 2) = Bpow at hδ₀ ⊢
    generalize (m + 1) * B = mB at hEhi ⊢
    omega
  · have hLiftAeval : ∀ H : MvPolynomial (Fin 2) K,
        liftForm p (fun _ : ι => m + 1) K (aeval ![minorDetVarPoly K y j₁, minorDetVarPoly K y j₂] H) =
        aeval ![liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j₁),
          liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j₂)] H := by
      intro H
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f H) (funext fun i => ?_)
      fin_cases i <;> simp
    have hSwap : aeval ![liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j₁),
          liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j₂)]
          (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) =
        aeval ![-liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j₂),
          liftForm p (fun _ : ι => m + 1) K (minorDetVarPoly K y j₁)] h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f h₀) (funext fun i => ?_)
      fin_cases i <;> simp
    rw [hLiftAeval, map_mul, map_pow, aeval_X, hSwap, ← hevalH0]
    simp only [Matrix.cons_val_zero]
    rw [hdetLift j₁, ← hξ, ← ht, ← pow_mul, ← Nat.sub_add_cancel hElo, pow_add, mul_assoc]
    set r := p ^ m * E - (m + 1) * w with hr
    have htr : t ^ r ∈ weightAtMost p (fun _ : ι => m + 1) K 1
        ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1))) := by
      have h1 := weightAtMost_of_filtration (fun _ => le_rfl) htdeg
      rw [indicator_univ, Int.cast_natCast] at h1
      exact pow_mem_weightAtMost h1 _
    have hsum : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀ +
        (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ (minorIdealWeightBound N m B : ℝ) := by
      have hpm : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hpReal m
      have hrle : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ ((N - 1 : ℕ) : ℝ) := by
        have e : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) =
            ((N - 1 : ℕ) : ℝ) * (r / (p : ℝ) ^ m) := by
          rw [pow_succ]
          field_simp
        have h5 : (r : ℝ) / (p : ℝ) ^ m ≤ 1 := by
          rw [div_le_one hpm]
          exact_mod_cast hErem.le
        rw [e]
        exact mul_le_of_le_one_right (by positivity) h5
      have hNat : (m + 1) * (N - 1) * B + N * minorHeightExpBound m B + (N - 1) ≤
          minorIdealWeightBound N m B := by
        unfold minorIdealWeightBound
        have h3 : N ≤ 4 * N * (m + 1) :=
          (Nat.le_mul_of_pos_left N (by norm_num)).trans (Nat.le_mul_of_pos_right _ m.succ_pos)
        have h2 : (m + 1) * (N - 1) ≤ 4 * N * (m + 1) := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right _ ((Nat.sub_le N 1).trans (Nat.le_mul_of_pos_left N (by norm_num)))
        have h2B : (m + 1) * (N - 1) * B ≤ 4 * N * (m + 1) * B := Nat.mul_le_mul_right _ h2
        have h7 : N * minorHeightExpBound m B ≤ 4 * N * (m + 1) * minorHeightExpBound m B :=
          Nat.mul_le_mul_right _ h3
        have hN1 : N - 1 ≤ 4 * N * (m + 1) := (Nat.sub_le N 1).trans h3
        have e : 4 * N * (m + 1) * (minorHeightExpBound m B + B + 1) =
            4 * N * (m + 1) * minorHeightExpBound m B + 4 * N * (m + 1) * B + 4 * N * (m + 1) := by ring
        rw [e]
        linarith
      have hNatReal : ((((m + 1) * (N - 1) * B + N * minorHeightExpBound m B + (N - 1) : ℕ)) : ℝ) ≤
          minorIdealWeightBound N m B := by
        exact_mod_cast hNat
      have hδReal : (δ₀ : ℝ) ≤ minorHeightExpBound m B := by
        have : δ₀ ≤ minorHeightExpBound m B := hδ₀.trans (Nat.le_add_right _ _)
        exact_mod_cast this
      have hγReal : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ ≤ (((m + 1) * (N - 1) : ℕ) : ℝ) * B :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      have hNδReal : (N : ℝ) * δ₀ ≤ N * minorHeightExpBound m B :=
        mul_le_mul_of_nonneg_left hδReal (by positivity)
      push_cast at hNatReal hγReal ⊢
      linarith
    have hle : J * (weightAtMost p (fun _ : ι => m + 1) K 1 ((((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀) *
        weightAtMost p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)))) ≤
        J * weightAtMost p (fun _ : ι => m + 1) K 1 (minorIdealWeightBound N m B : ℝ) :=
      Submodule.mul_le.2 fun _ ha _ hb =>
        Submodule.mul_mem_mul ha (((mul_mem_weightAtMost_add _ _).trans (weightAtMost_mono' hsum)) hb)
    have h4 := Submodule.mul_mem_mul hEvalMem htr
    rw [mul_assoc] at h4
    rw [show t ^ r * (t ^ ((m + 1) * w) * evalWitt K (fun _ : Fin 2 => m + 1) u
        (liftForm p (fun _ : Fin 2 => m + 1) K h₀)) =
      t ^ ((m + 1) * w) * evalWitt K (fun _ : Fin 2 => m + 1) u
        (liftForm p (fun _ : Fin 2 => m + 1) K h₀) * t ^ r from mul_comm _ _]
    exact hle h4

-- Project 11 · P.M71628 · lines 10–23
theorem twoVarEliminationSpec (hElim : Elimination) : TwoVarEliminationSpec := by
  intro m N₁ p _ hp K _ _ Q γ h₀ h₁ h₂
  have e : EffectiveRothReading.elimBound (2 * (m + 1 - 1)) N₁ = (N₁ + 2 * m + 4) ^ (4 * m + 2) := by
    rw [show 4 * m + 2 = 2 * (2 * m) + 2 by ring]
    rfl
  obtain ⟨h, δ, a, b, c, f⟩ :=
    EffectiveRothReading.eliminationBound hElim (m + 1) N₁ p m.succ_pos (e ▸ hp) K Q γ h₀ h₁ h₂
  refine ⟨h, δ, a, b, e ▸ c, ?_⟩
  convert f using 2
  push_cast
  ring

theorem minorEliminationIdealSpec (hElim : Elimination) : MinorEliminationIdealSpec :=
  minorEliminationIdeal_of_specs (twoVarEliminationSpec hElim) idealMembershipTransferSpec
    minorAdjugateSystemSpec complementCoeffExtractionSpec twoSlotWeightBoundSpec

end EffectiveSubspaceReading
