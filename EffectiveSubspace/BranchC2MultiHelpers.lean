import EffectiveSubspace.SpineC

/-!
# Effective Subspace Branch C2 Multi-Unit Helpers

Reading edition of project 11 Branch C2 multi-unit helper modules:
- `P.M88134` (lines 11–57): unit-denominator elimination target families and relation errors
- `P.M64709` (lines 15–123): Witt vector truncation, degree filtration, and `exactWeight` helpers
- `P.M47878` (lines 11–515): matrix-inverted unit-denominator evaluation identity and coefficient bounds
- `P.M14774` (lines 16–363): weighted evaluation monotonicity, numerical frame bounds, and
  homogenized inverse evaluation identity (`homogenizedInvEval_eq_add_scaledRowRelError`)
- `P.M34524` (lines 15–362): slot-degree weight bounds, scaled-row Taylor remainder bounds, and
  homogenized scale relation memberships
-/

open scoped BigOperators Classical
open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.Preliminary
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveSubspaceReading.BranchC2MultiHelpers

/-! ## Unit-Denominator Elimination Targets (`P.M88134`) -/

section UnitTargets

variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

-- Project 11 · P.M88134 · lines 11–27
def unitCoordEqIdx (g : UnitExponentIndex N q (frameMaxExponent N t)) (k : Fin N) (b : Fin (N - 1)) :
    MultiUnitElimEqIdx N q d (frameMaxExponent N t) :=
  .inr (.inr (.inr (.inl (g, k, b))))

def invPowerM (M : ℤ) : WittVector p (PrimeFieldClosure p) :=
  Ring.inverse ((M : WittVector p (PrimeFieldClosure p)) ^ frameMaxExponent N t)

def homogenizedUnitTarget (M : ℤ) (i : Fin d) (g : UnitExponentIndex N q (frameMaxExponent N t))
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin (N + 1))
      (WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1) :=
  Fin.cases
    (motive := fun _ =>
      WittVector p
        (WittCoordinatePolynomial (PrimeFieldClosure p)
          fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1))
    (wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitDenom g, i))
    fun k =>
      ∑ b,
        WittVector.map
            (C : PrimeFieldClosure p →+*
              WittCoordinatePolynomial (PrimeFieldClosure p)
                fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (invPowerM p N t M * a b) *
          wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitCoord g k b, i)

-- Project 11 · P.M88134 · lines 28–37
def unitTargetEval (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d)
    (g : UnitExponentIndex N q (frameMaxExponent N t)) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin N)
      (WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1) :=
  mapFamily
    (evalWitt (PrimeFieldClosure p) (fun _ : Fin (N + 1) => frameWittDepth N q t + 1)
      (homogenizedUnitTarget p N q d t M i g a)).toRingHom
    (mapFamily
      (evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
        (monomialShiftFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N fun k => (g.2 k : ℕ))).toRingHom
      (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N (inverseMappedMatrix p N q d σ B i g.1)))

-- Project 11 · P.M88134 · lines 38–57
def unitRelationErrorPoly (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d)
    (g : UnitExponentIndex N q (frameMaxExponent N t)) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin N)
      (WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : MultiUnitElimEqIdx N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1) :=
  fun j =>
    ∑ k,
      WittVector.map
          (C : PrimeFieldClosure p →+*
            WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : MultiUnitElimEqIdx N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (inverseMappedMatrix p N q d σ B i g.1 j k * invPowerM p N t M) *
        ∑ b,
          WittVector.map
              (C : PrimeFieldClosure p →+*
                WittCoordinatePolynomial (PrimeFieldClosure p)
                  fun _ : MultiUnitElimEqIdx N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (a b) *
            wittVariables p _ (PrimeFieldClosure p) (unitCoordEqIdx N q d t g k b, i)

def unitRelationError (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) (g : UnitExponentIndex N q (frameMaxExponent N t))
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin N)
      (WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1) :=
  mapFamily
    (evalWitt (PrimeFieldClosure p)
      (fun _ : MultiUnitElimEqIdx N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))).toRingHom
    (unitRelationErrorPoly p N q d t σ B M i g a)

end UnitTargets

/-! ## Witt Truncation and Degree Filtration Helpers (`P.M64709`) -/

section FiltrationHelpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

-- Project 11 · P.M64709 · lines 15–62
theorem truncate_map_congr {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [truncate_eq_iff_lt] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

theorem truncate_map_evalWitt_wittVariables {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : WittFamily p ι S) (l : ι) :
    WittVector.truncate n
        (WittVector.map (evalWitt K (fun _ : ι => n) z : WittCoordinatePolynomial K (fun _ : ι => n) →+* S)
          (wittVariables p (fun _ : ι => n) K l)) =
      WittVector.truncate n (z l) := by
  refine truncate_eq_iff_lt.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show evalWitt K (fun _ : ι => n) z ((wittVariables p (fun _ : ι => n) K l).coeff j) = _
  rw [Coord.coeff_lt_depth hj]
  exact evalWitt_X z _

theorem wittMap_evalWitt_C {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : WittFamily p ι S) (c : WittVector p K) :
    WittVector.map (evalWitt K dep z : WittCoordinatePolynomial K dep →+* S)
        (WittVector.map (C : K →+* WittCoordinatePolynomial K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

theorem degreeBound_zero_wittMap_C {ι : Type} {dep : ι → ℕ} (Φ : Filtration (WittCoordinatePolynomial K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ) (c : WittVector p K) :
    DegreeBound Φ 0 m (WittVector.map (C : K →+* WittCoordinatePolynomial K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

theorem degreeBound_sum_wittMap_C_mul {ι κ : Type} [Fintype κ] {dep : ι → ℕ}
    (Φ : Filtration (WittCoordinatePolynomial K dep)) (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ}
    (c : κ → WittVector p K) (w : κ → WittVector p (WittCoordinatePolynomial K dep))
    (hw : ∀ b, DegreeBound Φ γ m (w b)) :
    DegreeBound Φ γ m (∑ b, WittVector.map (C : K →+* WittCoordinatePolynomial K dep) (c b) * w b) :=
  DegreeBound.sum fun b _ => ((degreeBound_zero_wittMap_C Φ hΦ m (c b)).mul (hw b)).congr (zero_add γ)

theorem degreeBound_map_evalWitt_wittVariables {ι ι' : Type} {dep' : ι' → ℕ}
    (Φ : Filtration (WittCoordinatePolynomial K dep')) {γ : ℤ} {m : ℕ}
    (z : WittFamily p ι (WittCoordinatePolynomial K dep')) (l : ι) (h : DegreeBound Φ γ m (z l)) :
    DegreeBound Φ γ m
      (WittVector.map
        (evalWitt K (fun _ : ι => m + 1) z :
          WittCoordinatePolynomial K (fun _ : ι => m + 1) →+* WittCoordinatePolynomial K dep')
        (wittVariables p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [truncate_eq_iff_lt.1 (truncate_map_evalWitt_wittVariables (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

-- Project 11 · P.M64709 · lines 65–123
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem degreeBound_one_wittVariables (m : ℕ) (l : ι) :
    DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (wittVariables p (fun _ : ι => m + 1) K l) :=
  (variableWeight (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).congr (by simp)

omit [Fact p.Prime] in
theorem degreeBound_neg_wittVariables (m : ℕ) (l : ι) :
    DegreeBound
      (weightFiltration K fun v : WittCoordIdx (fun _ : ι => m + 1) =>
        -(digitWeight p (m + 1) Finset.univ v : ℤ))
      (-1) m (wittVariables p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [Coord.coeff_lt_depth (p := p) (K := K) (dep := fun _ : ι => m + 1) hj']
  have h := variable_mem (R := K)
    (fun v : WittCoordIdx (fun _ : ι => m + 1) => -(digitWeight p (m + 1) Finset.univ v : ℤ)) ⟨(l, j), hj'⟩
  have hw : -(digitWeight (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ) =
      -1 * (p : ℤ) ^ j := by
    simp [digitWeight]
  rwa [hw] at h

theorem weightAtMost_of_digitFiltration {m : ℕ} {P : WittCoordinatePolynomial K fun _ : ι => m + 1}
    {x : ℤ} {γ : ℝ} (hP : P ∈ (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ := by
  have h := weightAtMost_of_filtration (p := p) (fun _ => le_rfl) hP
  simp only [indicator_univ] at h
  exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hx

theorem coeff_mem_weightAtMost_of_degreeBound {m : ℕ} {z : WittVector p (WittCoordinatePolynomial K fun _ : ι => m + 1)}
    {c : ℕ} (hz : DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ weightAtMost p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  weightAtMost_of_digitFiltration (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

theorem coeff_mem_exactWeight_of_two_sided_bounds {m : ℕ}
    {z : WittVector p (WittCoordinatePolynomial K fun _ : ι => m + 1)}
    (hu : DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : DegreeBound
      (weightFiltration K fun v : WittCoordIdx (fun _ : ι => m + 1) =>
        -(digitWeight p (m + 1) Finset.univ v : ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ exactWeight p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have h1' : ∀ a ∈ (z.coeff l).support, Finsupp.weight (digitWeight p (m + 1) Finset.univ) a ≤ p ^ l := by
    intro a ha
    have := mem_weightFiltration.1 h1 a ha
    rw [weight_cast] at this
    exact_mod_cast this
  have h2' : ∀ a ∈ (z.coeff l).support, p ^ l ≤ Finsupp.weight (digitWeight p (m + 1) Finset.univ) a := by
    intro a ha
    have := mem_weightFiltration.1 h2 a ha
    have hneg : Finsupp.weight (fun v : WittCoordIdx (fun _ : ι => m + 1) =>
        -(digitWeight p (m + 1) Finset.univ v : ℤ)) a =
        -((Finsupp.weight (digitWeight p (m + 1) Finset.univ) a : ℕ) : ℤ) := by
      simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
    rw [hneg] at this
    exact_mod_cast (neg_le_neg_iff.1 this)
  refine mem_exactWeight_iff.2 fun a ha => ?_
  have hw : Finsupp.weight (digitWeight p (m + 1) Finset.univ) a = p ^ l := le_antisymm (h1' a ha) (h2' a ha)
  have h3 := scaled_weight_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
  simp only [indicator_univ, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end FiltrationHelpers

/-! ## Matrix-Inverted Unit-Denominator Evaluation (`P.M47878`) -/

section UnitEvalHelpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Project 11 · P.M47878 · lines 11–51
private theorem evalWitt_mem_weightAtMost_of_degreeBound {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : WittFamily p ι (WittCoordinatePolynomial K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, DegreeBound (digitFiltration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : WittCoordinatePolynomial K fun _ : ι => m + 1} {γ : ℝ}
    (hQ : Q ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ) :
    evalWitt K (fun _ : ι => m + 1) z Q ∈ weightAtMost p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  classical
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : evalWitt K (fun _ : ι => m + 1) z Q ∈
      (digitFiltration p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : WittCoordIdx (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine aeval_of_le_weight _ filtration_mono (fun c' => filtration_constant c')
      (fun v : WittCoordIdx (fun _ : ι => m + 1) =>
        (c : ℤ) * (digitWeight p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (digitWeight p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [digitWeight]
      rw [hw]
      exact h
    · have h1 := scaled_weight_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      simp only [indicator_univ] at h1
      have h2 : indexWeight p 1 a ≤ γ := mem_weightAtMost_iff.1 hQ a ha
      have h3 : (Finsupp.weight (digitWeight p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (digitWeight p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (digitWeight p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have hmul : Finsupp.weight
          (fun v : WittCoordIdx (fun _ : ι => m + 1) => (c : ℤ) * (digitWeight p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (digitWeight p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [hmul]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine weightAtMost_of_digitFiltration hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1)
      ≤ c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by gcongr
    _ = c * γ := by field_simp; ring

end UnitEvalHelpers

section MonomialShiftMatrix

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

-- Project 11 · P.M47878 · lines 56–113
private theorem truncate_eval_monomialShift_wittMatrix {S : Type} [CommRing S] [Algebra K S] (m N : ℕ)
    (e : Fin N → ℕ) (A : Matrix (Fin N) (Fin N) (WittVector p K)) (z : WittFamily p (Fin (N + 1)) S) (j : Fin N) :
    WittVector.truncate (m + 1)
        (WittVector.map
          (evalWitt K (fun _ : Fin (N + 1) => m + 1) z :
            WittCoordinatePolynomial K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map
            (evalWitt K (fun _ : Fin N => m + 1) (monomialShiftFamily p K m N e) :
              WittCoordinatePolynomial K (fun _ : Fin N => m + 1) →+*
                WittCoordinatePolynomial K (fun _ : Fin (N + 1) => m + 1))
            (wittMatrixFamily p K m N A j))) =
      WittVector.truncate (m + 1) (∑ k, WittVector.map (algebraMap K S) (A j k) * (z 0 ^ e k * z k.succ)) := by
  have hu : ∀ k, WittVector.truncate (m + 1)
      (WittVector.map
        (evalWitt K (fun _ : Fin (N + 1) => m + 1) z :
          WittCoordinatePolynomial K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map
          (evalWitt K (fun _ : Fin N => m + 1) (monomialShiftFamily p K m N e) :
            WittCoordinatePolynomial K (fun _ : Fin N => m + 1) →+*
              WittCoordinatePolynomial K (fun _ : Fin (N + 1) => m + 1))
          (wittVariables p (fun _ : Fin N => m + 1) K k))) =
      WittVector.truncate (m + 1) (z 0 ^ e k * z k.succ) := by
    intro k
    rw [truncate_map_congr _ (truncate_map_evalWitt_wittVariables (m + 1) (monomialShiftFamily p K m N e) k)]
    simp only [monomialShiftFamily, map_mul, map_pow, truncate_map_evalWitt_wittVariables]
  have hsum : WittVector.map
        (evalWitt K (fun _ : Fin (N + 1) => m + 1) z :
          WittCoordinatePolynomial K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map
          (evalWitt K (fun _ : Fin N => m + 1) (monomialShiftFamily p K m N e) :
            WittCoordinatePolynomial K (fun _ : Fin N => m + 1) →+*
              WittCoordinatePolynomial K (fun _ : Fin (N + 1) => m + 1))
          (wittMatrixFamily p K m N A j)) =
      ∑ k, WittVector.map (algebraMap K S) (A j k) *
        WittVector.map
          (evalWitt K (fun _ : Fin (N + 1) => m + 1) z :
            WittCoordinatePolynomial K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map
            (evalWitt K (fun _ : Fin N => m + 1) (monomialShiftFamily p K m N e) :
              WittCoordinatePolynomial K (fun _ : Fin N => m + 1) →+*
                WittCoordinatePolynomial K (fun _ : Fin (N + 1) => m + 1))
            (wittVariables p (fun _ : Fin N => m + 1) K k)) := by
    simp only [wittMatrixFamily, map_sum, map_mul, wittMap_evalWitt_C, MvPolynomial.algebraMap_eq]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, hu k]

variable {p}

private theorem degreeBound_monomialShift_wittMatrix {m N : ℕ} (r : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ r)
    (A : Matrix (Fin N) (Fin N) (WittVector p K)) (l : Fin N) :
    DegreeBound (digitFiltration p (fun _ : Fin (N + 1) => m + 1) K (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (mapFamily
        (evalWitt K (fun _ : Fin N => m + 1) (monomialShiftFamily p K m N e) :
          WittCoordinatePolynomial K (fun _ : Fin N => m + 1) →+*
            WittCoordinatePolynomial K (fun _ : Fin (N + 1) => m + 1))
        (wittMatrixFamily p K m N A) l) := by
  show DegreeBound _ _ m (WittVector.map _ (∑ k, _))
  rw [map_sum]
  refine DegreeBound.sum fun k _ => ?_
  rw [map_mul, wittMap_evalWitt_C, MvPolynomial.algebraMap_eq]
  refine (DegreeBound.mul (degreeBound_zero_wittMap_C _ (fun c => filtration_constant c) m (A l k)) ?_).congr
    (zero_add _)
  refine degreeBound_map_evalWitt_wittVariables _ (monomialShiftFamily p K m N e) k ?_
  have h := ((degreeBound_one_wittVariables (p := p) (K := K) m (0 : Fin (N + 1))).pow (e k)).mul
    (degreeBound_one_wittVariables (p := p) (K := K) m k.succ)
  refine h.mono filtration_mono ?_
  have := he k
  push_cast
  omega

end MonomialShiftMatrix

section UnitBranch

variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

-- Project 11 · P.M47878 · lines 118–232
theorem evalWitt_monomialShift_wittMatrix_mem_weightAtMost {K : Type} [Field K] (m : ℕ) (e : Fin N → ℕ)
    (he : ∀ k, e k ≤ frameMaxExponent N t) (A : Matrix (Fin N) (Fin N) (WittVector p K))
    {Q : WittCoordinatePolynomial K fun _ : Fin N => m + 1} {γ : ℝ}
    (hQ : Q ∈ weightAtMost p (fun _ : Fin N => m + 1) K 1 γ) :
    evalWitt K (fun _ : Fin N => m + 1) (monomialShiftFamily p K m N e)
        (evalWitt K (fun _ : Fin N => m + 1) (wittMatrixFamily p K m N A) Q) ∈
      weightAtMost p (fun _ : Fin (N + 1) => m + 1) K 1 ((frameMaxExponent N t + 1) * γ) := by
  rw [map_evalWitt]
  have h := evalWitt_mem_weightAtMost_of_degreeBound _ (frameMaxExponent N t + 1)
    (degreeBound_monomialShift_wittMatrix (frameMaxExponent N t) e he A) hQ
  push_cast at h
  exact h

private theorem isUnit_det_map_sigma (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hDet : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0)
    (i : Fin d) (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (hDet i f)

theorem inverseMappedMatrix_det_coeff_zero_ne_zero (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hDet : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0)
    (i : Fin d) (f : Fin q) :
    (inverseMappedMatrix p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (PrimeFieldClosure p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (isUnit_det_map_sigma p N q d σ B hDet i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold inverseMappedMatrix at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem degreeBound_homogenizedUnitTarget (M : ℤ) (i : Fin d)
    (g : UnitExponentIndex N q (frameMaxExponent N t)) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (k : Fin (N + 1)) :
    DegreeBound
      (digitFiltration p
        (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) (frameWittDepth N q t + 1) Finset.univ)
      1 (frameWittDepth N q t) (homogenizedUnitTarget p N q d t M i g a k) := by
  classical
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [homogenizedUnitTarget, Fin.cases_zero]
    exact degreeBound_one_wittVariables _ _
  · simp only [homogenizedUnitTarget, Fin.cases_succ]
    exact degreeBound_sum_wittMap_C_mul _ (fun c => filtration_constant c) _ _ fun b =>
      degreeBound_one_wittVariables _ _

theorem homogenizedUnitTarget_coeff_mem_weightAtMost (M : ℤ) (i : Fin d)
    (g : UnitExponentIndex N q (frameMaxExponent N t)) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (k : Fin (N + 1)) {l : ℕ} (hl : l < frameWittDepth N q t + 1) :
    (homogenizedUnitTarget p N q d t M i g a k).coeff l ∈
      weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (frameWittDepth N q t + 1)) := by
  classical
  have h := coeff_mem_weightAtMost_of_degreeBound (c := 1) (degreeBound_homogenizedUnitTarget p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem multiUnitRowCombination_coeff_mem_weightAtMost (i : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (j : Fin N) {l : ℕ}
    (hl : l < frameWittDepth N q t + 1) :
    (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a j).coeff l ∈
      weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (frameWittDepth N q t + 1)) := by
  classical
  have h := coeff_mem_weightAtMost_of_degreeBound (c := 1)
    (degreeBound_sum_wittMap_C_mul _ (fun c => filtration_constant c) a _ fun b =>
      degreeBound_one_wittVariables (p := p) (K := PrimeFieldClosure p)
        (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d) _ (MultiUnitElimVar.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem unitRelationErrorPoly_coeff_mem_exactWeight (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d)
    (g : UnitExponentIndex N q (frameMaxExponent N t)) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (j : Fin N) {l : ℕ} (hl : l < frameWittDepth N q t + 1) :
    (unitRelationErrorPoly p N q d t σ B M i g a j).coeff l ∈
      exactWeight p (fun _ : MultiUnitElimEqIdx N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (frameWittDepth N q t + 1)) := by
  classical
  exact coeff_mem_exactWeight_of_two_sided_bounds
    (degreeBound_sum_wittMap_C_mul _ (fun c => filtration_constant c) _ _ fun k =>
      degreeBound_sum_wittMap_C_mul _ (fun c => filtration_constant c) a _ fun b =>
        degreeBound_one_wittVariables (p := p) (K := PrimeFieldClosure p)
          (ι := MultiUnitElimEqIdx N q d (frameMaxExponent N t) × Fin d) _ _)
    (degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) _ _ fun k =>
      degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) a _ fun b =>
        degreeBound_neg_wittVariables (p := p) (K := PrimeFieldClosure p)
          (ι := MultiUnitElimEqIdx N q d (frameMaxExponent N t) × Fin d) _ _)
    hl

theorem unitTargetEval_coeff_mem_weightAtMost (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d)
    (g : UnitExponentIndex N q (frameMaxExponent N t)) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (j : Fin N) {l : ℕ} (hl : l < frameWittDepth N q t + 1) :
    (unitTargetEval p N q d t σ B M i g a j).coeff l ∈
      weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) 1
        ((frameMaxExponent N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (frameWittDepth N q t + 1))) := by
  classical
  have hX : X (⟨(j, l), hl⟩ : WittCoordIdx fun _ : Fin N => frameWittDepth N q t + 1) ∈
      weightAtMost p (fun _ : Fin N => frameWittDepth N q t + 1) (PrimeFieldClosure p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (frameWittDepth N q t + 1)) := by
    have h := variable_mem (R := PrimeFieldClosure p)
      (fun v : WittCoordIdx (fun _ : Fin N => frameWittDepth N q t + 1) =>
        (digitWeight p (frameWittDepth N q t + 1) Finset.univ v : ℤ)) ⟨(j, l), hl⟩
    have hw : (digitWeight (dep := fun _ : Fin N => frameWittDepth N q t + 1) p (frameWittDepth N q t + 1)
        Finset.univ ⟨(j, l), hl⟩ : ℤ) = (p : ℤ) ^ l := by
      simp [digitWeight]
    rw [hw] at h
    exact weightAtMost_of_digitFiltration (x := (p : ℤ) ^ l) h (le_of_eq (by push_cast; ring))
  have h1 := evalWitt_monomialShift_wittMatrix_mem_weightAtMost p N t (frameWittDepth N q t)
    (fun k => (g.2 k : ℕ)) (fun k => Nat.lt_succ_iff.mp (g.2 k).2) (inverseMappedMatrix p N q d σ B i g.1) hX
  have h2 := evalWitt_mem_weightAtMost_of_degreeBound _ 1 (degreeBound_homogenizedUnitTarget p N q d t M i g a) h1
  rw [Nat.cast_one, one_mul] at h2
  have he : (unitTargetEval p N q d t σ B M i g a j).coeff l =
      evalWitt (PrimeFieldClosure p) (fun _ : Fin (N + 1) => frameWittDepth N q t + 1)
        (homogenizedUnitTarget p N q d t M i g a)
        (evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
          (monomialShiftFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N fun k => (g.2 k : ℕ))
          (evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
            (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N (inverseMappedMatrix p N q d σ B i g.1))
            (X ⟨(j, l), hl⟩))) := by
    have hx : evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
          (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N (inverseMappedMatrix p N q d σ B i g.1))
          (X ⟨(j, l), hl⟩) =
        (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N (inverseMappedMatrix p N q d σ B i g.1) j).coeff l :=
      evalWitt_X _ _
    rw [hx]
    simp only [unitTargetEval, mapFamily, WittVector.map_coeff]
    rfl
  rw [he]
  exact h2

-- Project 11 · P.M47878 · lines 233–380
private theorem sum_inv_matrix_unit_decomp {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A)
    (β : Fin N → Fin N → A) (invM powM u : A) (e : Fin N → ℕ) (a : Fin n → A)
    (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A) (j : Fin N)
    (hm : invM * powM = 1) (hcβ : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j =
      ∑ k, c k * (u ^ e k * ∑ b, invM * a b * y' k b) +
        ∑ k, c k * invM * ∑ b, a b * (powM * ∑ l, β k l * y b l - u ^ e k * y' k b) := by
  have h1 : ∀ k, c k * (u ^ e k * ∑ b, invM * a b * y' k b) +
        c k * invM * ∑ b, a b * (powM * ∑ l, β k l * y b l - u ^ e k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u ^ e k * (invM * a b * y' k b)) +
          c k * invM * (a b * (powM * ∑ l, β k l * y b l - u ^ e k * y' k b)) =
        a b * ∑ l, c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u ^ e k * ∑ b, invM * a b * y' k b) =
        ∑ b, c k * (u ^ e k * (invM * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * invM * ∑ b, a b * (powM * ∑ l, β k l * y b l - u ^ e k * y' k b) =
        ∑ b, c k * invM * (a b * (powM * ∑ l, β k l * y b l - u ^ e k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, hcβ l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem multiUnitRelationFamily_unitCoordEqIdx (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) (g : UnitExponentIndex N q (frameMaxExponent N t)) (k : Fin N) (b : Fin (N - 1)) :
    multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)
        (unitCoordEqIdx N q d t g k b, i) =
      (M : WittVector p
          (WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)) ^
          frameMaxExponent N t *
          ∑ l,
            WittVector.map
                (C : PrimeFieldClosure p →+*
                  WittCoordinatePolynomial (PrimeFieldClosure p)
                    fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                (σ i (B g.1 k l)) *
              wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.y b l, i) -
        wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitDenom g, i) ^ (g.2 k : ℕ) *
          wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitCoord g k b, i) := by
  simp only [multiUnitRelationFamily, multiUnitSystem, multiUnitElimEquations, unitCoordEqIdx,
    multiUnitLinearFormPoly, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem truncate_unitTargetEval (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d)
    (g : UnitExponentIndex N q (frameMaxExponent N t)) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (j : Fin N) :
    WittVector.truncate (frameWittDepth N q t + 1) (unitTargetEval p N q d t σ B M i g a j) =
      WittVector.truncate (frameWittDepth N q t + 1)
        (∑ k,
          WittVector.map
              (C : PrimeFieldClosure p →+*
                WittCoordinatePolynomial (PrimeFieldClosure p)
                  fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (inverseMappedMatrix p N q d σ B i g.1 j k) *
            (wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitDenom g, i) ^ (g.2 k : ℕ) *
              ∑ b,
                WittVector.map
                    (C : PrimeFieldClosure p →+*
                      WittCoordinatePolynomial (PrimeFieldClosure p)
                        fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                    (invPowerM p N t M) *
                  WittVector.map
                    (C : PrimeFieldClosure p →+*
                      WittCoordinatePolynomial (PrimeFieldClosure p)
                        fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                    (a b) *
                  wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitCoord g k b, i))) := by
  have h := truncate_eval_monomialShift_wittMatrix p (frameWittDepth N q t) N (fun k => (g.2 k : ℕ))
    (inverseMappedMatrix p N q d σ B i g.1) (homogenizedUnitTarget p N q d t M i g a) j
  have e1 : unitTargetEval p N q d t σ B M i g a j =
      WittVector.map
        (evalWitt (PrimeFieldClosure p) (fun _ : Fin (N + 1) => frameWittDepth N q t + 1)
          (homogenizedUnitTarget p N q d t M i g a) :
          WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Fin (N + 1) => frameWittDepth N q t + 1) →+*
            WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (WittVector.map
          (evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
            (monomialShiftFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N fun k => (g.2 k : ℕ)) :
            WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1) →+*
              WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Fin (N + 1) => frameWittDepth N q t + 1))
          (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N
            (inverseMappedMatrix p N q d σ B i g.1) j)) := by
    simp only [unitTargetEval, mapFamily, AlgHom.toRingHom_eq_coe]
  have e2 : ∑ k,
        WittVector.map
            (algebraMap (PrimeFieldClosure p)
              (WittCoordinatePolynomial (PrimeFieldClosure p)
                fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1))
            (inverseMappedMatrix p N q d σ B i g.1 j k) *
          (homogenizedUnitTarget p N q d t M i g a 0 ^ (g.2 k : ℕ) * homogenizedUnitTarget p N q d t M i g a k.succ) =
      ∑ k,
        WittVector.map
            (C : PrimeFieldClosure p →+*
              WittCoordinatePolynomial (PrimeFieldClosure p)
                fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (inverseMappedMatrix p N q d σ B i g.1 j k) *
          (wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitDenom g, i) ^ (g.2 k : ℕ) *
            ∑ b,
              WittVector.map
                  (C : PrimeFieldClosure p →+*
                    WittCoordinatePolynomial (PrimeFieldClosure p)
                      fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                  (invPowerM p N t M) *
                WittVector.map
                  (C : PrimeFieldClosure p →+*
                    WittCoordinatePolynomial (PrimeFieldClosure p)
                      fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                  (a b) *
                wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitCoord g k b, i)) := by
    simp only [homogenizedUnitTarget, Fin.cases_zero, Fin.cases_succ, MvPolynomial.algebraMap_eq, map_mul]
  rw [e1, h, e2]

private theorem truncate_unitRelationError (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) (g : UnitExponentIndex N q (frameMaxExponent N t))
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (frameWittDepth N q t + 1) (unitRelationError p N q d t σ B frameSel M M₀ s j₁ j₂ i g a j) =
      WittVector.truncate (frameWittDepth N q t + 1)
        (∑ k,
          WittVector.map
              (C : PrimeFieldClosure p →+*
                WittCoordinatePolynomial (PrimeFieldClosure p)
                  fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (inverseMappedMatrix p N q d σ B i g.1 j k) *
            WittVector.map
              (C : PrimeFieldClosure p →+*
                WittCoordinatePolynomial (PrimeFieldClosure p)
                  fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (invPowerM p N t M) *
            ∑ b,
              WittVector.map
                  (C : PrimeFieldClosure p →+*
                    WittCoordinatePolynomial (PrimeFieldClosure p)
                      fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                  (a b) *
                ((M : WittVector p
                    (WittCoordinatePolynomial (PrimeFieldClosure p)
                      fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)) ^
                    frameMaxExponent N t *
                    ∑ l,
                      WittVector.map
                          (C : PrimeFieldClosure p →+*
                            WittCoordinatePolynomial (PrimeFieldClosure p)
                              fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                          (σ i (B g.1 k l)) *
                        wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.y b l, i) -
                  wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitDenom g, i) ^ (g.2 k : ℕ) *
                    wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitCoord g k b, i))) := by
  have h1 :
      WittVector.truncate (frameWittDepth N q t + 1) (unitRelationError p N q d t σ B frameSel M M₀ s j₁ j₂ i g a j) =
      WittVector.truncate (frameWittDepth N q t + 1)
        (∑ k,
          WittVector.map
              (C : PrimeFieldClosure p →+*
                WittCoordinatePolynomial (PrimeFieldClosure p)
                  fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
              (inverseMappedMatrix p N q d σ B i g.1 j k * invPowerM p N t M) *
            ∑ b,
              WittVector.map
                  (C : PrimeFieldClosure p →+*
                    WittCoordinatePolynomial (PrimeFieldClosure p)
                      fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                  (a b) *
                multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)
                  (unitCoordEqIdx N q d t g k b, i)) := by
    simp only [unitRelationError, unitRelationErrorPoly, mapFamily, AlgHom.toRingHom_eq_coe, map_sum, map_mul,
      wittMap_evalWitt_C, MvPolynomial.algebraMap_eq, truncate_map_evalWitt_wittVariables]
  have h2 :
      (∑ k,
        WittVector.map
            (C : PrimeFieldClosure p →+*
              WittCoordinatePolynomial (PrimeFieldClosure p)
                fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (inverseMappedMatrix p N q d σ B i g.1 j k * invPowerM p N t M) *
          ∑ b,
            WittVector.map
                (C : PrimeFieldClosure p →+*
                  WittCoordinatePolynomial (PrimeFieldClosure p)
                    fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                (a b) *
              multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)
                (unitCoordEqIdx N q d t g k b, i)) =
      ∑ k,
        WittVector.map
            (C : PrimeFieldClosure p →+*
              WittCoordinatePolynomial (PrimeFieldClosure p)
                fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (inverseMappedMatrix p N q d σ B i g.1 j k) *
          WittVector.map
            (C : PrimeFieldClosure p →+*
              WittCoordinatePolynomial (PrimeFieldClosure p)
                fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (invPowerM p N t M) *
          ∑ b,
            WittVector.map
                (C : PrimeFieldClosure p →+*
                  WittCoordinatePolynomial (PrimeFieldClosure p)
                    fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                (a b) *
              ((M : WittVector p
                  (WittCoordinatePolynomial (PrimeFieldClosure p)
                    fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)) ^
                  frameMaxExponent N t *
                  ∑ l,
                    WittVector.map
                        (C : PrimeFieldClosure p →+*
                          WittCoordinatePolynomial (PrimeFieldClosure p)
                            fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                        (σ i (B g.1 k l)) *
                      wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.y b l, i) -
                wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitDenom g, i) ^ (g.2 k : ℕ) *
                  wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitCoord g k b, i)) := by
    simp only [map_mul, multiUnitRelationFamily_unitCoordEqIdx]
  rw [h1, h2]

-- Project 11 · P.M47878 · lines 381–515
theorem truncate_multiUnitRowCombination_eq (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (hM : ¬ (p : ℤ) ∣ M) (hDet : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0)
    (i : Fin d) (g : UnitExponentIndex N q (frameMaxExponent N t))
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (frameWittDepth N q t + 1)
        (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a j) =
      WittVector.truncate (frameWittDepth N q t + 1)
        ((unitTargetEval p N q d t σ B M i g a +
          unitRelationError p N q d t σ B frameSel M M₀ s j₁ j₂ i g a) j) := by
  have hM0 : (M : WittVector p (PrimeFieldClosure p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (PrimeFieldClosure p)).coeff 0 = (M : PrimeFieldClosure p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p M).1 h0)
  have hm :
      WittVector.map
          (C : PrimeFieldClosure p →+*
            WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (invPowerM p N t M) *
        (M : WittVector p
            (WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)) ^
          frameMaxExponent N t = 1 := by
    have h1 : invPowerM p N t M * (M : WittVector p (PrimeFieldClosure p)) ^ frameMaxExponent N t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ hM0).pow _)
    have h2 := congrArg
      (WittVector.map (p := p)
        (C : PrimeFieldClosure p →+*
          WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1))
      h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have hcβ : ∀ l, ∑ k,
      WittVector.map
          (C : PrimeFieldClosure p →+*
            WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (inverseMappedMatrix p N q d σ B i g.1 j k) *
        WittVector.map
          (C : PrimeFieldClosure p →+*
            WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (σ i (B g.1 k l)) =
      if j = l then 1 else 0 := by
    intro l
    have hinv : inverseMappedMatrix p N q d σ B i g.1 * (B g.1).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_det_map_sigma p N q d σ B hDet i g.1)
    have h := congrArg
      (fun A =>
        WittVector.map
          (C : PrimeFieldClosure p →+*
            WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (A j l))
      hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key :
      multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a j =
      (∑ k,
        WittVector.map
            (C : PrimeFieldClosure p →+*
              WittCoordinatePolynomial (PrimeFieldClosure p)
                fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (inverseMappedMatrix p N q d σ B i g.1 j k) *
          (wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitDenom g, i) ^ (g.2 k : ℕ) *
            ∑ b,
              WittVector.map
                  (C : PrimeFieldClosure p →+*
                    WittCoordinatePolynomial (PrimeFieldClosure p)
                      fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                  (invPowerM p N t M) *
                WittVector.map
                  (C : PrimeFieldClosure p →+*
                    WittCoordinatePolynomial (PrimeFieldClosure p)
                      fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                  (a b) *
                wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitCoord g k b, i))) +
      (∑ k,
        WittVector.map
            (C : PrimeFieldClosure p →+*
              WittCoordinatePolynomial (PrimeFieldClosure p)
                fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (inverseMappedMatrix p N q d σ B i g.1 j k) *
          WittVector.map
            (C : PrimeFieldClosure p →+*
              WittCoordinatePolynomial (PrimeFieldClosure p)
                fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (invPowerM p N t M) *
          ∑ b,
            WittVector.map
                (C : PrimeFieldClosure p →+*
                  WittCoordinatePolynomial (PrimeFieldClosure p)
                    fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                (a b) *
              ((M : WittVector p
                  (WittCoordinatePolynomial (PrimeFieldClosure p)
                    fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)) ^
                  frameMaxExponent N t *
                  ∑ l,
                    WittVector.map
                        (C : PrimeFieldClosure p →+*
                          WittCoordinatePolynomial (PrimeFieldClosure p)
                            fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
                        (σ i (B g.1 k l)) *
                      wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.y b l, i) -
                wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitDenom g, i) ^ (g.2 k : ℕ) *
                  wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitCoord g k b, i))) := by
    simp only [multiUnitRowCombination]
    exact sum_inv_matrix_unit_decomp
      (fun k =>
        WittVector.map
          (C : PrimeFieldClosure p →+*
            WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (inverseMappedMatrix p N q d σ B i g.1 j k))
      (fun k l =>
        WittVector.map
          (C : PrimeFieldClosure p →+*
            WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (σ i (B g.1 k l)))
      (WittVector.map
        (C : PrimeFieldClosure p →+*
          WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (invPowerM p N t M))
      ((M : WittVector p
          (WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)) ^
        frameMaxExponent N t)
      (wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitDenom g, i))
      (fun k => (g.2 k : ℕ))
      (fun b =>
        WittVector.map
          (C : PrimeFieldClosure p →+*
            WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (a b))
      (fun b l => wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.y b l, i))
      (fun k b => wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.unitCoord g k b, i))
      j hm hcβ
  rw [key, Pi.add_apply, map_add, map_add, truncate_unitTargetEval, truncate_unitRelationError]

private theorem map_sum_wittMap_C {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ) (dep' : ι' → ℕ)
    (z : WittFamily p ι (WittCoordinatePolynomial K dep')) (c : κ → WittVector p K)
    (w : κ → WittVector p (WittCoordinatePolynomial K dep)) :
    WittVector.map
        (evalWitt K dep z : WittCoordinatePolynomial K dep →+* WittCoordinatePolynomial K dep')
        (∑ b, WittVector.map (C : K →+* WittCoordinatePolynomial K dep) (c b) * w b) =
      ∑ b,
        WittVector.map (C : K →+* WittCoordinatePolynomial K dep') (c b) *
          WittVector.map
            (evalWitt K dep z : WittCoordinatePolynomial K dep →+* WittCoordinatePolynomial K dep')
            (w b) := by
  simp only [map_sum, map_mul, wittMap_evalWitt_C, MvPolynomial.algebraMap_eq]

private theorem degreeBound_multiUnitRel_unitCoordEqIdx (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) (g : UnitExponentIndex N q (frameMaxExponent N t)) (k : Fin N) (b : Fin (N - 1)) :
    DegreeBound
      (digitFiltration p
        (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) (frameWittDepth N q t + 1) Finset.univ)
      ((frameMaxExponent N t + 1 : ℕ) : ℤ) (frameWittDepth N q t)
      (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)
        (unitCoordEqIdx N q d t g k b, i)) := by
  classical
  rw [multiUnitRelationFamily_unitCoordEqIdx, sub_eq_add_neg]
  have hM' :
      DegreeBound
        (digitFiltration p
          (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (frameWittDepth N q t + 1) Finset.univ)
        0 (frameWittDepth N q t)
        (M : WittVector p
          (WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)) := by
    rw [← map_intCast
      (WittVector.map (p := p)
        (C : PrimeFieldClosure p →+*
          WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1))
      M]
    exact degreeBound_zero_wittMap_C _ (fun c => filtration_constant c) _ _
  have h1 := (hM'.pow (frameMaxExponent N t)).mul
    (degreeBound_sum_wittMap_C_mul _ (fun c => filtration_constant c) (fun l => σ i (B g.1 k l)) _ fun l =>
      degreeBound_one_wittVariables (p := p) (K := PrimeFieldClosure p)
        (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d)
        (frameWittDepth N q t) (MultiUnitElimVar.y b l, i))
  have h2 :=
    ((degreeBound_one_wittVariables (p := p) (K := PrimeFieldClosure p)
        (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d)
        (frameWittDepth N q t) (MultiUnitElimVar.unitDenom g, i)).pow (g.2 k : ℕ)).mul
      (degreeBound_one_wittVariables (p := p) (K := PrimeFieldClosure p)
        (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d)
        (frameWittDepth N q t) (MultiUnitElimVar.unitCoord g k b, i))
  have hg : (g.2 k : ℕ) ≤ frameMaxExponent N t := Nat.lt_succ_iff.mp (g.2 k).2
  refine (h1.mono filtration_mono ?_).add (h2.mono filtration_mono ?_).neg
  · push_cast; omega
  · push_cast; omega

theorem unitRelationError_coeff_mem_weightAtMost (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) (g : UnitExponentIndex N q (frameMaxExponent N t))
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (j : Fin N) {l : ℕ}
    (hl : l < frameWittDepth N q t + 1) :
    (unitRelationError p N q d t σ B frameSel M M₀ s j₁ j₂ i g a j).coeff l ∈
      weightAtMost p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) 1
        ((frameMaxExponent N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (frameWittDepth N q t + 1))) := by
  classical
  have hz :
      DegreeBound
        (digitFiltration p
          (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (frameWittDepth N q t + 1) Finset.univ)
        ((frameMaxExponent N t + 1 : ℕ) : ℤ) (frameWittDepth N q t)
        (unitRelationError p N q d t σ B frameSel M M₀ s j₁ j₂ i g a j) := by
    simp only [unitRelationError, unitRelationErrorPoly, mapFamily, AlgHom.toRingHom_eq_coe, map_sum_wittMap_C]
    exact degreeBound_sum_wittMap_C_mul _ (fun c => filtration_constant c) _ _ fun k =>
      degreeBound_sum_wittMap_C_mul _ (fun c => filtration_constant c) a _ fun b =>
        degreeBound_map_evalWitt_wittVariables _ _ _
          (degreeBound_multiUnitRel_unitCoordEqIdx p N q d t σ B frameSel M M₀ s j₁ j₂ i g k b)
  have h := coeff_mem_weightAtMost_of_degreeBound hz hl
  push_cast at h
  exact h

end UnitBranch

/-! ## Weighted Evaluation Weight Calculus and Bounds (`P.M14774`) -/

variable {p : ℕ} [Fact p.Prime]

section WeightedEvalHelpers

variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M14774 · lines 16–80
omit [Fact p.Prime] in
theorem indexWeight_eq_sum_coordWeight (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]

theorem one_mem_weightAtMost (ω : ι → ℝ) : (1 : WittCoordinatePolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weightAtMost (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

omit [Fact p.Prime] in
theorem weightAtMost_mono {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : WittCoordinatePolynomial K dep}
    (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans hγ

theorem prod_pow_mem_weightAtMost {ω : ι → ℝ} {σ : Type} (s : Finset σ)
    (f : σ → WittCoordinatePolynomial K dep) (e : σ → ℕ) (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ weightAtMost p dep K ω (β v)) :
    ∏ v ∈ s, f v ^ e v ∈ weightAtMost p dep K ω (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weightAtMost (p := p) (K := K) (dep := dep) ω
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv]
    exact mul_mem_weightAtMost (pow_mem_weightAtMost (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

theorem evalWitt_mem_weightAtMost_of_weights {ι' : Type} {dep' : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ)
    (z : WittFamily p ι (WittCoordinatePolynomial K dep'))
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ weightAtMost p dep' K ω (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l)))
    {Q : WittCoordinatePolynomial K dep} {γ : ℝ} (hQ : Q ∈ weightAtMost p dep K W γ) :
    evalWitt K dep z Q ∈ weightAtMost p dep' K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [evalWitt, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (weightAtMost_mono ?_ (prod_pow_mem_weightAtMost a.support _ a
    (fun v => W v.1.1 * coordWeight p v) fun v _ => hz v.1.1 v.1.2 v.2))
  rw [← indexWeight_eq_sum_coordWeight]
  exact mem_weightAtMost_iff.1 hQ a ha

theorem evalWitt_mem_weightAtMost_of_subset_weights {ι' : Type} {dep' : ι' → ℕ} (ω : ι' → ℝ) (W : ι → ℝ)
    (S : Set ι) (z : WittFamily p ι (WittCoordinatePolynomial K dep'))
    (hz : ∀ l ∈ S, ∀ j < dep l,
      (z l).coeff j ∈ weightAtMost p dep' K ω (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l)))
    {Q : WittCoordinatePolynomial K dep} {γ : ℝ} (hQ : Q ∈ weightAtMost p dep K W γ)
    (hS : ∀ a ∈ Q.support, ∀ v ∈ a.support, v.1.1 ∈ S) :
    evalWitt K dep z Q ∈ weightAtMost p dep' K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [evalWitt, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (weightAtMost_mono ?_ (prod_pow_mem_weightAtMost a.support _ a
    (fun v => W v.1.1 * coordWeight p v) fun v hv => hz v.1.1 (hS a ha v hv) v.1.2 v.2))
  rw [← indexWeight_eq_sum_coordWeight]
  exact mem_weightAtMost_iff.1 hQ a ha

omit [Fact p.Prime] in
theorem indexWeight_eq_const_mul (ω : ι → ℝ) (W : ℝ) (a : WittMultiIndex dep)
    (h : ∀ v ∈ a.support, ω v.1.1 = W) :
    indexWeight p ω a = W * indexWeight p 1 a := by
  rw [indexWeight_eq_sum_coordWeight, indexWeight_eq_sum_coordWeight, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hv => by rw [h v hv, Pi.one_apply]; ring

omit [Fact p.Prime] in
theorem exactWeight_le_weightAtMost {ω : ι → ℝ} {γ : ℝ} {Q : WittCoordinatePolynomial K dep}
    (hQ : Q ∈ exactWeight p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ :=
  mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hQ a ha).le

end WeightedEvalHelpers

section FrameNumerics

variable (N q d t u : ℕ)

-- Project 11 · P.M14774 · lines 85–127
theorem frameScaleExponent_mul_frameInitialExponent :
    frameScaleExponent N q d t * frameInitialExponent N q d t =
      d * ((frameWittDepth N q t + 1) * framePolyDegreeBound N q d t + frameInitialExponent N q d t) := by
  unfold frameScaleExponent framePolyDegreeBound
  ring

theorem frameScaleExponent_pos {d : ℕ} (hd : 1 ≤ d) : 1 ≤ frameScaleExponent N q d t := by
  unfold frameScaleExponent
  simpa using Nat.mul_le_mul hd
    (Nat.le_add_left 1 ((frameWittDepth N q t + 1) * N * (frameSeriesShift N q t + frameOverheadParam N q)))

theorem four_add_four_mul_le_frameInitialExponent : 4 + 4 * d * N ≤ frameInitialExponent N q d t := by
  have hs : 1 ≤ frameSeriesShift N q t + frameOverheadParam N q := by
    unfold frameOverheadParam
    omega
  have hN : N ≤ N ^ 2 * (frameSeriesShift N q t + frameOverheadParam N q) :=
    calc N ≤ N * N := Nat.le_mul_self N
      _ = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * (frameSeriesShift N q t + frameOverheadParam N q) := Nat.mul_le_mul_left _ hs
  have h2 := Nat.mul_le_mul_left d hN
  unfold frameInitialExponent frameHeightScale
  nlinarith [Nat.zero_le ((4 * frameWittDepth N q t + 4) * (frameWittDepth N q t + 1) * (frameMaxExponent N t + 1))]

theorem frameInitialExponent_mul_le_multiUnitEvalWeightBound :
    frameInitialExponent N q d t * (frameScaleExponent N q d t + 1) + framePolyDegreeBound N q d t + 1 ≤
      multiUnitEvalWeightBound N q d t := by
  unfold multiUnitEvalWeightBound
  set S := frameInitialExponent N q d t * (frameScaleExponent N q d t + 1) + framePolyDegreeBound N q d t +
    frameTotalShiftBound N q t + frameUnitIndexCard N q t + 4
  calc frameInitialExponent N q d t * (frameScaleExponent N q d t + 1) + framePolyDegreeBound N q d t + 1
      ≤ S := by omega
    _ ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S

theorem frameWittDepth_succ_mul_polyDegreeBound_le_primeCutoff :
    (frameWittDepth N q t + 1) * framePolyDegreeBound N q d t ≤ framePrimeCutoff N q d t u := by
  have key : ∀ S : ℕ, frameWittDepth N q t + 1 ≤ S → framePolyDegreeBound N q d t ≤ S →
      (frameWittDepth N q t + 1) * framePolyDegreeBound N q d t ≤ S ^ 8 :=
    fun S h1 h2 =>
      calc (frameWittDepth N q t + 1) * framePolyDegreeBound N q d t ≤ S * S := Nat.mul_le_mul h1 h2
        _ = S ^ 2 := (sq S).symm
        _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold framePrimeCutoff
  exact key _ (by omega) (by omega)

theorem one_le_framePrimeCutoff : 1 ≤ framePrimeCutoff N q d t u := by
  unfold framePrimeCutoff
  exact Nat.one_le_pow _ _ (by omega)

theorem frameStageTargetWeight_zero_div {d : ℕ} (hd : 1 ≤ d) (h' : ℝ) :
    frameStageTargetWeight N q d t u h' 0 / d =
      (2 * frameHeightScale N q d t * frameScaleExponent N q d t + frameHeightScale N q d t + 1) *
        frameInitialExponent N q d t := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [frameStageTargetWeight]
  field_simp

end FrameNumerics

section IdealMulHelpers

variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M14774 · lines 132–162
theorem mul_le_mul_left_submodule {M M' M'' : Submodule K (WittCoordinatePolynomial K dep)} (h : M' ≤ M'') :
    M * M' ≤ M * M'' :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul hm (h hn)

theorem mul_mem_ideal_mul_weightAtMost {M : Submodule K (WittCoordinatePolynomial K dep)} {x y : ℝ}
    {F G : WittCoordinatePolynomial K dep}
    (hF : F ∈ M * weightAtMost p dep K 1 x) (hG : G ∈ weightAtMost p dep K 1 y) :
    G * F ∈ M * weightAtMost p dep K 1 (x + y) := by
  refine Submodule.mul_induction_on hF (fun m hm r hr => ?_) (fun a b ha hb => ?_)
  · rw [show G * (m * r) = m * (r * G) by ring]
    exact Submodule.mul_mem_mul hm (mul_mem_weightAtMost hr hG)
  · rw [mul_add]; exact add_mem ha hb

omit [Fact p.Prime] in
theorem mem_ideal_mul_weightAtMost_of_le {M : Submodule K (WittCoordinatePolynomial K dep)} {x y : ℝ}
    (hxy : x ≤ y) {F : WittCoordinatePolynomial K dep} (hF : F ∈ M * weightAtMost p dep K 1 x) :
    F ∈ M * weightAtMost p dep K 1 y :=
  mul_le_mul_left_submodule (fun _ h => weightAtMost_mono hxy h) hF

theorem pow_sub_pow_mul_mem_ideal_mul_weightAtMost {M : Submodule K (WittCoordinatePolynomial K dep)}
    {x y F : WittCoordinatePolynomial K dep} {c c' : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ weightAtMost p dep K 1 c) (hy : y ∈ weightAtMost p dep K 1 c)
    (hF : F ∈ weightAtMost p dep K 1 c') (h : x - y ∈ M) (T : ℕ) :
    (x ^ T - y ^ T) * F ∈ M * weightAtMost p dep K 1 ((T - 1 : ℝ) * c + c') := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [← geom_sum₂_mul, mul_comm _ (x - y), mul_assoc]
  refine Submodule.mul_mem_mul h (mul_mem_weightAtMost (Submodule.sum_mem _ fun a ha => ?_) hF)
  have ha := Finset.mem_range.1 ha
  refine weightAtMost_mono ?_ (mul_mem_weightAtMost (pow_mem_weightAtMost hx a) (pow_mem_weightAtMost hy (T - 1 - a)))
  have : ((a : ℕ) : ℝ) + ((T - 1 - a : ℕ) : ℝ) = (T - 1 : ℝ) := by
    rw [← Nat.cast_add, show a + (T - 1 - a) = T - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  nlinarith

end IdealMulHelpers

section ScaledRowObjects

variable (p) (N q d t : ℕ)

-- Project 11 · P.M14774 · lines 167–217
abbrev MultiUnitPoly : Type :=
  WittCoordinatePolynomial (PrimeFieldClosure p)
    fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1

abbrev MultiUnitEqPoly : Type :=
  WittCoordinatePolynomial (PrimeFieldClosure p)
    fun _ : MultiUnitElimEqIdx N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1

def multiUnitHeadIdx (l : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d) :
    WittCoordIdx fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1 :=
  ⟨(l, 0), Nat.succ_pos _⟩

def scaledRowFamily (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin (N + 1)) (MultiUnitPoly p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (MultiUnitPoly p N q d t))
    (wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.scale ρ, i)) fun k =>
      ∑ b,
        WittVector.map (C : PrimeFieldClosure p →+* MultiUnitPoly p N q d t) (a b) *
          wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.scaledCoord ρ k b, i)

def scaledRowEqError (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin (N + 1)) (MultiUnitEqPoly p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (MultiUnitEqPoly p N q d t)) 0 fun k =>
    ∑ b,
      WittVector.map (C : PrimeFieldClosure p →+* MultiUnitEqPoly p N q d t) (-a b) *
        wittVariables p _ (PrimeFieldClosure p) ((.inl (ρ, k, b) : MultiUnitElimEqIdx N q d (frameMaxExponent N t)), i)

variable {R : Type} [CommRing R]

def homogenizedInvEval (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d) (f : Fin q)
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1) :
    WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin (N + 1) => frameWittDepth N q t + 1 :=
  evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
    (homogenizedWittFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N)
    (evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
      (wittMatrixFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N (inverseMappedMatrix p N q d σ B i f)) P)

def scaledRowRelError (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin (N + 1)) (MultiUnitPoly p N q d t) :=
  mapFamily
    (evalWitt (PrimeFieldClosure p)
      (fun _ : MultiUnitElimEqIdx N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1))).toRingHom
    (scaledRowEqError p N q d t i ρ a)

def scaledRowLowOrderSum (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1) :
    MultiUnitPoly p N q d t :=
  ∑ I ∈ (expandAtSum p _ (PrimeFieldClosure p) (homogenizedInvEval p N q d t σ B i (frameSel ρ) P)).support with
      indexWeight p 1 I < 1,
    evalWitt (PrimeFieldClosure p) _ (scaledRowFamily p N q d t i ρ a)
        (wittDerivative p (PrimeFieldClosure p) I (homogenizedInvEval p N q d t σ B i (frameSel ρ) P)) *
      evalWitt (PrimeFieldClosure p) _ (scaledRowRelError p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ a)
        (monomial I 1)

end ScaledRowObjects

section HomogenizedChain

-- Project 11 · P.M14774 · lines 221–276
theorem wittMap_wittPseudoInv {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ)
    (y : WittVector p S) :
    WittVector.map f (wittPseudoInv p n y) = wittPseudoInv p n (WittVector.map f y) := by
  simp only [wittPseudoInv, map_sum, map_mul, map_pow, map_neg, map_sub, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem truncate_wittPseudoInv_congr {S : Type} [CommRing S] {n k : ℕ} (hn : 0 < n) {y y' : WittVector p S}
    (h : WittVector.truncate n y = WittVector.truncate n y') :
    WittVector.truncate n (wittPseudoInv p k y) = WittVector.truncate n (wittPseudoInv p k y') := by
  have hc : y.coeff 0 = y'.coeff 0 := (truncate_eq_iff_lt.1 h) 0 hn
  simp only [wittPseudoInv, map_sum, map_mul, map_pow, map_neg, map_sub, h, hc]

theorem truncate_wittPseudoInv_mul {S : Type} [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S) :
    WittVector.truncate n (wittPseudoInv p n y * y) =
      WittVector.truncate n (WittVector.teichmuller p (y.coeff 0 ^ n)) := by
  refine truncate_eq_iff_lt.2 fun j hj => ?_
  rw [mul_comm (wittPseudoInv p n y) y, map_pow]
  exact witt_pseudo_inv_spec p S n y j hj

theorem truncate_evalWitt_wittVariables {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    (z : WittFamily p ι S) (l : ι) :
    WittVector.truncate n
        (WittVector.map (evalWitt K (fun _ : ι => n) z : WittCoordinatePolynomial K (fun _ : ι => n) →+* S)
          (wittVariables p (fun _ : ι => n) K l)) =
      WittVector.truncate n (z l) :=
  truncate_eval_variables (dep := fun _ : ι => n) (K := K) z l

theorem wittMap_evalWitt_C' {K ι S : Type} [Field K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : WittFamily p ι S) (c : WittVector p K) :
    WittVector.map (evalWitt K dep z : WittCoordinatePolynomial K dep →+* S)
        (WittVector.map (C : K →+* WittCoordinatePolynomial K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (evalWitt K dep z).commutes (c.coeff j)

omit [Fact p.Prime] in
theorem wittVariables_coeff_zero {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 =
      X (⟨(l, 0), Nat.succ_pos m⟩ : WittCoordIdx fun _ : ι => m + 1) := by
  rw [wittVariables, WittVector.coeff_mk]
  exact dite_eq_left (Nat.succ_pos m)

theorem multiUnitRelationFamily_scaledCoordEq {R : Type} [CommRing R] (N q d t : ℕ)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) (k : Fin N) (b : Fin (N - 1)) :
    multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)
        ((.inl (ρ, k, b) : MultiUnitElimEqIdx N q d (frameMaxExponent N t)), i) =
      wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.scaledCoord ρ k b, i) -
        wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.scale ρ, i) *
          ∑ j,
            WittVector.map (C : PrimeFieldClosure p →+* MultiUnitPoly p N q d t) (σ i (B (frameSel ρ) k j)) *
              wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.y b j, i) := by
  simp only [multiUnitRelationFamily, multiUnitSystem, multiUnitElimEquations, multiUnitLinearFormPoly,
    eval₂_sub, eval₂_mul, eval₂_X, eval₂_sum, eval₂_C, RingHom.comp_apply]

-- Project 11 · P.M14774 · lines 282–363
variable (N q d t : ℕ) {R : Type} [CommRing R]

theorem homogenizedInvEval_eq_add_scaledRowRelError (hF : InverseSubstitutionSpec)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (hDet : (σ i (B (frameSel ρ)).det).coeff 0 ≠ 0) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1) (W : ℕ)
    (hW : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (z : WittFamily p (Fin N) S) (x : S),
      evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1) z P) :
    X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ, i)) ^ ((frameWittDepth N q t + 1) * W) *
        evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
          (multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a) P =
      evalWitt (PrimeFieldClosure p) (fun _ : Fin (N + 1) => frameWittDepth N q t + 1)
        (scaledRowFamily p N q d t i ρ a + scaledRowRelError p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ a)
        (homogenizedInvEval p N q d t σ B i (frameSel ρ) P) := by
  classical
  set z := scaledRowFamily p N q d t i ρ a + scaledRowRelError p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ a with hz
  set ε : WittVector p (MultiUnitPoly p N q d t) :=
    wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.scale ρ, i) with hε
  set x := multiUnitRowCombination p N q d t (frameWittDepth N q t + 1) i a with hx
  set Bmat : Matrix (Fin N) (Fin N) (WittVector p (PrimeFieldClosure p)) :=
    (B (frameSel ρ)).map (σ i) with hBmat
  have hdet' : Bmat.det.coeff 0 ≠ 0 := by
    rw [hBmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hDet
  set w : WittFamily p (Fin N) (MultiUnitPoly p N q d t) :=
    fun j => wittPseudoInv p (frameWittDepth N q t + 1) ε * ε * x j with hw
  have hε0 : ε.coeff 0 = X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ, i)) :=
    wittVariables_coeff_zero (frameWittDepth N q t) _
  have h1 :
      evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1) w P =
        X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ, i)) ^ ((frameWittDepth N q t + 1) * W) *
          evalWitt (PrimeFieldClosure p) _ x P := by
    have e1 :
        evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1) w =
          evalWitt (PrimeFieldClosure p) _
            (fun j => WittVector.teichmuller p (X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ, i)) ^
              (frameWittDepth N q t + 1)) * x j) := by
      refine evalWitt_congr fun j => ?_
      show WittVector.truncate (frameWittDepth N q t + 1) (wittPseudoInv p (frameWittDepth N q t + 1) ε * ε * x j) =
        WittVector.truncate (frameWittDepth N q t + 1) (WittVector.teichmuller p _ * x j)
      rw [map_mul, truncate_wittPseudoInv_mul, hε0, ← map_mul]
    rw [e1, pow_mul]
    exact hW _ _ _
  have h2 := hF p (PrimeFieldClosure p) (frameWittDepth N q t) N Bmat hdet' (MultiUnitPoly p N q d t) w P
  have hz0 : z 0 = ε := by
    simp [hz, scaledRowFamily, scaledRowRelError, scaledRowEqError, mapFamily, hε]
  have hzSucc : ∀ k : Fin N,
      WittVector.truncate (frameWittDepth N q t + 1) (z k.succ) =
      WittVector.truncate (frameWittDepth N q t + 1)
        (∑ b, WittVector.map (C : PrimeFieldClosure p →+* MultiUnitPoly p N q d t) (a b) *
          (ε * ∑ j, WittVector.map (C : PrimeFieldClosure p →+* MultiUnitPoly p N q d t) (σ i (B (frameSel ρ) k j)) *
            wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.y b j, i))) := by
    intro k
    have e2 :
        (∑ b, WittVector.map (C : PrimeFieldClosure p →+* MultiUnitPoly p N q d t) (a b) *
          (ε * ∑ j, WittVector.map (C : PrimeFieldClosure p →+* MultiUnitPoly p N q d t) (σ i (B (frameSel ρ) k j)) *
            wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.y b j, i))) =
        (∑ b, WittVector.map (C : PrimeFieldClosure p →+* MultiUnitPoly p N q d t) (a b) *
          wittVariables p _ (PrimeFieldClosure p) (MultiUnitElimVar.scaledCoord ρ k b, i)) +
        ∑ b, WittVector.map (algebraMap (PrimeFieldClosure p) (MultiUnitPoly p N q d t)) (-a b) *
          multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)
            ((.inl (ρ, k, b) : MultiUnitElimEqIdx N q d (frameMaxExponent N t)), i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [multiUnitRelationFamily_scaledCoordEq, map_neg, MvPolynomial.algebraMap_eq]
      ring
    rw [e2]
    simp only [hz, Pi.add_apply, scaledRowFamily, scaledRowRelError, scaledRowEqError, mapFamily, Fin.cases_succ,
      map_add, map_sum, map_mul, AlgHom.toRingHom_eq_coe, wittMap_evalWitt_C', truncate_evalWitt_wittVariables]
  have h3 :
      evalWitt (PrimeFieldClosure p) (fun _ : Fin N => frameWittDepth N q t + 1)
          (mapFamily
            ((evalWitt (PrimeFieldClosure p) (fun _ : Fin (N + 1) => frameWittDepth N q t + 1) z :
              WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Fin (N + 1) => frameWittDepth N q t + 1) →+*
                MultiUnitPoly p N q d t))
            (homogenizedWittFamily p (PrimeFieldClosure p) (frameWittDepth N q t) N)) =
        evalWitt (PrimeFieldClosure p) _
          (fun k => ∑ j, WittVector.map (algebraMap (PrimeFieldClosure p) (MultiUnitPoly p N q d t)) (Bmat k j) * w j) := by
    refine evalWitt_congr fun k => ?_
    show WittVector.truncate (frameWittDepth N q t + 1)
        (WittVector.map
          (evalWitt (PrimeFieldClosure p) (fun _ : Fin (N + 1) => frameWittDepth N q t + 1) z :
            WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : Fin (N + 1) => frameWittDepth N q t + 1) →+*
              MultiUnitPoly p N q d t)
          (wittPseudoInv p (frameWittDepth N q t + 1) (wittVariables p _ (PrimeFieldClosure p) 0) *
            wittVariables p _ (PrimeFieldClosure p) k.succ)) = _
    rw [map_mul, wittMap_wittPseudoInv, map_mul,
      truncate_wittPseudoInv_congr (Nat.succ_pos _) (truncate_evalWitt_wittVariables (frameWittDepth N q t + 1) z 0),
      truncate_evalWitt_wittVariables (frameWittDepth N q t + 1) z k.succ, hz0, hzSucc k, ← map_mul]
    refine congrArg (WittVector.truncate (frameWittDepth N q t + 1)) ?_
    simp only [hw, hx, multiUnitRowCombination, hBmat, Matrix.map_apply, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [homogenizedInvEval, map_evalWitt, h3,
    show inverseMappedMatrix p N q d σ B i (frameSel ρ) = Bmat⁻¹ from rfl, h2, h1]

end HomogenizedChain

/-! ## Slot-Degree Bounds and Scaled-Row Estimates (`P.M34524`) -/

section SlotDegreeBounds

variable {K : Type} [Field K]

-- Project 11 · P.M34524 · lines 15–113
omit [Fact p.Prime] in
theorem slotDegree_eq_zero_of_ne {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : WittMultiIndex dep} {l : ι}
    (h : ∀ v ∈ a.support, v.1.1 ≠ l) :
    slotDegree p a l = 0 := by
  rw [slotDegree, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hv => by rw [ite_eq_right (h v hv), smul_zero]

theorem indexWeight_le_of_relationSlotDegree {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ}
    {a : WittMultiIndex fun _ : ι => n} (u e : ι) (y : Fin N → ι) (hue : u ≠ e)
    (hy : ∀ k, y k ≠ u ∧ y k ≠ e) (hinj : Function.Injective y) {j : ℕ}
    (hs : ∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y)
    (h1 : slotDegree p a u + slotDegree p a e = p ^ j)
    (h2 : slotDegree p a u + ∑ k, slotDegree p a (y k) = p ^ j)
    (ω : ι → ℝ) (W w0 : ℝ) (hyω : ∀ k, ω (y k) = w0) (hu : ω u ≤ W) (he : ω e + w0 ≤ W) :
    indexWeight p ω a ≤ W * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  rw [indexWeight_eq_sum]
  set S : Finset ι := insert u (insert e (Finset.univ.image y)) with hS
  have hsub : ∀ l ∉ S, slotDegree p a l = 0 := fun l hl => slotDegree_eq_zero_of_ne fun v hv hv' => hl (by
    rcases hs v hv with h | h | ⟨k, hk⟩
    · rw [← hv', h]; exact Finset.mem_insert_self _ _
    · rw [← hv', h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [← hv', ← hk]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ k))))
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hsub l hl]; simp)]
  have hu' : u ∉ insert e (Finset.univ.image y) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨hue, fun ⟨k, hk⟩ => (hy k).1 hk⟩
  have he' : e ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨k, hk⟩ => (hy k).2 hk
  rw [Finset.sum_insert hu', Finset.sum_insert he', Finset.sum_image (fun k _ k' _ h => hinj h)]
  simp only [hyω]
  have hsum : (∑ k, (slotDegree p a (y k) : ℝ)) = slotDegree p a e := by
    have : ∑ k, slotDegree p a (y k) = slotDegree p a e := by omega
    exact_mod_cast this
  have hsum' : ∑ k, w0 * ((slotDegree p a (y k) : ℝ) * p / (p : ℝ) ^ n) =
      w0 * ((slotDegree p a e : ℝ) * p / (p : ℝ) ^ n) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, hsum]
  rw [hsum']
  have hpj : (slotDegree p a u : ℝ) + slotDegree p a e = (p : ℝ) ^ j := by exact_mod_cast h1
  have hp : (0 : ℝ) < p / (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hpj' : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = ((slotDegree p a u : ℝ) + slotDegree p a e) * (p / (p : ℝ) ^ n) := by
    rw [hpj, pow_succ]; ring
  rw [hpj']
  have hU : (0 : ℝ) ≤ slotDegree p a u := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ slotDegree p a e := Nat.cast_nonneg _
  have hWU := mul_nonneg (mul_nonneg (sub_nonneg.2 hu) hU) hp.le
  have hWE := mul_nonneg (mul_nonneg (sub_nonneg.2 he) hE) hp.le
  have e1 : ω u * ((slotDegree p a u : ℝ) * p / (p : ℝ) ^ n) = ω u * (slotDegree p a u : ℝ) * (p / (p : ℝ) ^ n) := by
    ring
  have e2 : ω e * ((slotDegree p a e : ℝ) * p / (p : ℝ) ^ n) = ω e * (slotDegree p a e : ℝ) * (p / (p : ℝ) ^ n) := by
    ring
  have e3 : w0 * ((slotDegree p a e : ℝ) * p / (p : ℝ) ^ n) = w0 * (slotDegree p a e : ℝ) * (p / (p : ℝ) ^ n) := by
    ring
  rw [e1, e2, e3]
  nlinarith

theorem indexWeight_of_homogenizedSlotDegree {m N : ℕ} (ω : Fin (N + 1) → ℝ) (k : Fin N) {j : ℕ}
    {a : WittMultiIndex fun _ : Fin (N + 1) => m + 1} (h0 : slotDegree p a 0 = m * p ^ j)
    (hk : slotDegree p a k.succ = p ^ j) (ho : ∀ k', k' ≠ k → slotDegree p a k'.succ = 0) :
    indexWeight p ω a = (m * ω 0 + ω k.succ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
  rw [indexWeight_eq_sum, Fin.sum_univ_succ,
    Finset.sum_eq_single k (fun k' _ hk' => by rw [ho k' hk']; simp) (by simp), h0, hk]
  push_cast
  rw [pow_succ]
  ring

theorem indexWeight_eq_sum_indicator {n N : ℕ} (ω : Fin N → ℝ) (b : WittMultiIndex fun _ : Fin N => n) :
    indexWeight p ω b = ∑ k, ω k * indexWeight p (indicatorWeight {k}) b := by
  rw [indexWeight_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [indexWeight_eq_sum, Finset.sum_eq_single k (fun l _ hl => by simp [indicatorWeight, hl]) (by simp)]
  simp [indicatorWeight]

omit [Fact p.Prime] in
theorem X_mem_weightAtMost {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : WittCoordIdx dep) :
    (X v : WittCoordinatePolynomial K dep) ∈ weightAtMost p dep K ω (ω v.1.1 * coordWeight p v) := by
  rw [X, mem_weightAtMost_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_single, one_smul]

theorem X_head_pow_mem_weightAtMost {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) (k : ℕ) :
    (X (⟨(l, 0), Nat.succ_pos m⟩ : WittCoordIdx fun _ : ι => m + 1) :
        WittCoordinatePolynomial K fun _ : ι => m + 1) ^ k ∈
      weightAtMost p (fun _ : ι => m + 1) K ω (k * (ω l / (p : ℝ) ^ m)) := by
  refine weightAtMost_mono (le_of_eq ?_) (pow_mem_weightAtMost (X_mem_weightAtMost ω _) k)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [coordWeight]
  field_simp
  ring

theorem liftForm_X_mem_weightAtMost {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) :
    liftForm p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p (fun _ : ι => m + 1) K ω (ω l) := by
  rw [liftForm, aeval_X, wittVariables_coeff_zero]
  refine weightAtMost_mono (le_of_eq ?_) (X_head_pow_mem_weightAtMost m ω l (p ^ m))
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp

end SlotDegreeBounds

section ScaledRowEstimates

variable (N q d t : ℕ) {R : Type} [CommRing R]

-- Project 11 · P.M34524 · lines 118–214
theorem scaledRowFamily_coeff_mem_weightAtMost (hL : LinearCombinationWeightSpec) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (ω : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d → ℝ) (w0 : ℝ) (wn : Fin N → ℝ)
    (h0 : ω (MultiUnitElimVar.scale ρ, i) = w0) (hn : ∀ k b, ω (MultiUnitElimVar.scaledCoord ρ k b, i) = wn k) :
    ∀ l : Fin (N + 1), ∀ j < frameWittDepth N q t + 1,
      (scaledRowFamily p N q d t i ρ a l).coeff j ∈
        weightAtMost p _ (PrimeFieldClosure p) ω
          ((Fin.cases w0 wn : Fin (N + 1) → ℝ) l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (frameWittDepth N q t + 1))) := by
  intro l j hj
  classical
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · have hc :
        (wittVariables p
            (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
            (PrimeFieldClosure p) (MultiUnitElimVar.scale ρ, i)).coeff j =
          X ⟨((MultiUnitElimVar.scale ρ, i), j), hj⟩ := by
      rw [wittVariables, WittVector.coeff_mk]
      exact dite_eq_left hj
    simp only [scaledRowFamily, Fin.cases_zero]
    rw [hc]
    refine weightAtMost_mono (le_of_eq ?_) (X_mem_weightAtMost ω _)
    simp only [coordWeight, h0]
  · simp only [scaledRowFamily, Fin.cases_succ]
    refine mem_weightAtMost_iff.2 fun a' ha' => ?_
    obtain ⟨hs, hd⟩ := hL p (PrimeFieldClosure p) _ (frameWittDepth N q t + 1) (Fin (N - 1)) a
      (fun b => (MultiUnitElimVar.scaledCoord ρ k b, i)) j hj a' ha'
    rw [indexWeight_eq_const_mul ω (wn k) a' (fun v hv => by obtain ⟨b, hb⟩ := hs v hv; rw [← hb, hn]), hd]

theorem scaledRowRelError_coeff_mem_weightAtMost (hL : LinearCombinationWeightSpec) (hR : RelationSlotDegreeSpec)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (ω : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d → ℝ) (W wy : ℝ)
    (hy : ∀ b j, ω (MultiUnitElimVar.y b j, i) = wy)
    (hu : ∀ k b, ω (MultiUnitElimVar.scaledCoord ρ k b, i) ≤ W)
    (he : ω (MultiUnitElimVar.scale ρ, i) + wy ≤ W) :
    ∀ l : Fin (N + 1), ∀ j < frameWittDepth N q t + 1,
      (scaledRowRelError p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ a l).coeff j ∈
        weightAtMost p _ (PrimeFieldClosure p) ω
          ((Fin.cases 0 (fun _ => W) : Fin (N + 1) → ℝ) l *
            ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (frameWittDepth N q t + 1))) := by
  intro l j hj
  classical
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · simp only [scaledRowRelError, scaledRowEqError, mapFamily, Fin.cases_zero, map_zero, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  simp only [scaledRowRelError, mapFamily, Fin.cases_succ, WittVector.map_coeff]
  refine evalWitt_mem_weightAtMost_of_subset_weights ω (fun _ => W)
    {x | ∃ b, x = ((.inl (ρ, k, b) : MultiUnitElimEqIdx N q d (frameMaxExponent N t)), i)} _ ?_ ?_ ?_
  · rintro _ ⟨b, rfl⟩ j' hj'
    rw [multiUnitRelationFamily_scaledCoordEq]
    refine mem_weightAtMost_iff.2 fun a' ha' => ?_
    have hue : ((MultiUnitElimVar.scaledCoord ρ k b : MultiUnitElimVar N q d (frameMaxExponent N t)), i) ≠
        (MultiUnitElimVar.scale ρ, i) := by simp
    have hy' : ∀ j : Fin N,
        ((MultiUnitElimVar.y b j : MultiUnitElimVar N q d (frameMaxExponent N t)), i) ≠
          (MultiUnitElimVar.scaledCoord ρ k b, i) ∧
        ((MultiUnitElimVar.y b j : MultiUnitElimVar N q d (frameMaxExponent N t)), i) ≠
          (MultiUnitElimVar.scale ρ, i) := fun j => by simp
    have hinj : Function.Injective fun j : Fin N =>
        ((MultiUnitElimVar.y b j : MultiUnitElimVar N q d (frameMaxExponent N t)), i) :=
      fun j j' h => by simpa using h
    obtain ⟨hs, h1, h2⟩ := hR p (PrimeFieldClosure p) _ (frameWittDepth N q t + 1) N
      (fun j => σ i (B (frameSel ρ) k j)) (MultiUnitElimVar.scaledCoord ρ k b, i) (MultiUnitElimVar.scale ρ, i)
      (fun j => (MultiUnitElimVar.y b j, i)) hue hy' hinj j' hj' a' ha'
    exact indexWeight_le_of_relationSlotDegree _ _ _ hue hy' hinj hs h1 h2 ω W wy (fun j => hy b j) (hu k b) he
  · refine mem_weightAtMost_iff.2 fun a' ha' => ?_
    obtain ⟨_, hd⟩ := hL p (PrimeFieldClosure p) _ (frameWittDepth N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : MultiUnitElimEqIdx N q d (frameMaxExponent N t)), i)) j hj a' ha'
    rw [indexWeight_eq_const_mul (fun _ => W) W a' (fun _ _ => rfl), hd]
  · intro a' ha' v hv
    obtain ⟨hs, _⟩ := hL p (PrimeFieldClosure p) _ (frameWittDepth N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : MultiUnitElimEqIdx N q d (frameMaxExponent N t)), i)) j hj a' ha'
    obtain ⟨b, hb⟩ := hs v hv
    exact ⟨b, hb.symm⟩

theorem evalWitt_wittMatrixFamily_mem_exactWeight (hL : LinearCombinationWeightSpec) {m N : ℕ}
    (A : Matrix (Fin N) (Fin N) (WittVector p (PrimeFieldClosure p)))
    {P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P ∈ exactWeight p _ (PrimeFieldClosure p) 1 D) :
    evalWitt (PrimeFieldClosure p) (fun _ : Fin N => m + 1)
        (wittMatrixFamily p (PrimeFieldClosure p) m N A) P ∈
      exactWeight p _ (PrimeFieldClosure p) 1 D := by
  have h := evalWitt_mem_exactWeight_of_scaled (fun _ : Fin N => m + 1) (fun _ : Fin N => m + 1)
    (wittMatrixFamily p (PrimeFieldClosure p) m N A) (c := 1)
    (fun l j hj => mem_exactWeight_iff.2 fun a ha => by
      obtain ⟨_, hd⟩ := hL p (PrimeFieldClosure p) (Fin N) (m + 1) (Fin N) (fun j => A l j) id j hj a ha
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem evalWitt_homogenizedWittFamily_mem_exactWeight (hS : HomogenizedSlotDegreeSpec) {m N : ℕ}
    {P' : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P' ∈ exactWeight p _ (PrimeFieldClosure p) 1 D) :
    evalWitt (PrimeFieldClosure p) (fun _ : Fin N => m + 1)
        (homogenizedWittFamily p (PrimeFieldClosure p) m N) P' ∈
      exactWeight p _ (PrimeFieldClosure p) 1 ((m + 1) * D) :=
  evalWitt_mem_exactWeight_of_scaled (fun _ : Fin N => m + 1) (fun _ : Fin (N + 1) => m + 1)
    (homogenizedWittFamily p (PrimeFieldClosure p) m N) (c := (m + 1 : ℝ))
    (fun k j hj => mem_exactWeight_iff.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (PrimeFieldClosure p) m N k j hj a ha
      rw [indexWeight_of_homogenizedSlotDegree 1 k h0 hk ho]
      simp) hP

theorem evalWitt_homogenizedWittFamily_mem_weightAtMost (hS : HomogenizedSlotDegreeSpec) {m N : ℕ}
    (ω' : Fin (N + 1) → ℝ) {P' : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => m + 1}
    {γ : ℝ} (hP : P' ∈ weightAtMost p _ (PrimeFieldClosure p) (fun k => (m : ℝ) * ω' 0 + ω' k.succ) γ) :
    evalWitt (PrimeFieldClosure p) (fun _ : Fin N => m + 1)
        (homogenizedWittFamily p (PrimeFieldClosure p) m N) P' ∈
      weightAtMost p _ (PrimeFieldClosure p) ω' γ :=
  evalWitt_mem_weightAtMost_of_weights ω' _ (homogenizedWittFamily p (PrimeFieldClosure p) m N)
    (fun k j hj => mem_weightAtMost_iff.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (PrimeFieldClosure p) m N k j hj a ha
      exact le_of_eq (indexWeight_of_homogenizedSlotDegree ω' k h0 hk ho)) hP

-- Project 11 · P.M34524 · lines 219–257
theorem scaledRowLowOrderSum_mem_weightAtMost (hL : LinearCombinationWeightSpec) (hR : RelationSlotDegreeSpec)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1)
    (ω : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d → ℝ) (w0 : ℝ) (wn : Fin N → ℝ) (W wy wLo γ : ℝ)
    (h0 : ω (MultiUnitElimVar.scale ρ, i) = w0) (hn : ∀ k b, ω (MultiUnitElimVar.scaledCoord ρ k b, i) = wn k)
    (hy : ∀ b j, ω (MultiUnitElimVar.y b j, i) = wy) (hu : ∀ k, wn k ≤ W) (he : w0 + wy ≤ W) (hWr : 0 ≤ W)
    (hLo : ∀ l, wLo ≤ (Fin.cases w0 wn : Fin (N + 1) → ℝ) l) (hLoW : wLo ≤ W)
    (hQ : homogenizedInvEval p N q d t σ B i (frameSel ρ) P ∈
      weightAtMost p _ (PrimeFieldClosure p) (Fin.cases w0 wn : Fin (N + 1) → ℝ) γ) :
    scaledRowLowOrderSum p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ a P ∈
      weightAtMost p _ (PrimeFieldClosure p) ω (γ + (W - wLo)) := by
  classical
  refine Submodule.sum_mem _ fun I hI => ?_
  have hlt := (Finset.mem_filter.1 hI).2
  have h1 := evalWitt_mem_weightAtMost_of_weights ω _ (scaledRowFamily p N q d t i ρ a)
    (scaledRowFamily_coeff_mem_weightAtMost N q d t hL i ρ a ω w0 wn h0 hn) (derivative_weightAtMost I hQ)
  have hm :
      (monomial I 1 :
        WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin (N + 1) => frameWittDepth N q t + 1) ∈
        weightAtMost p _ (PrimeFieldClosure p) (Fin.cases 0 (fun _ => W) : Fin (N + 1) → ℝ)
          (indexWeight p (Fin.cases 0 (fun _ => W) : Fin (N + 1) → ℝ) I) :=
    mem_weightAtMost_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have h2 := evalWitt_mem_weightAtMost_of_weights ω _
    (scaledRowRelError p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ a)
    (scaledRowRelError_coeff_mem_weightAtMost N q d t hL hR σ B frameSel M M₀ s j₁ j₂ i ρ a ω W wy hy
      (fun k b => (hn k b).trans_le (hu k)) (h0 ▸ he))
    hm
  refine weightAtMost_mono ?_ (mul_mem_weightAtMost h1 h2)
  have hI0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hlo : wLo * indexWeight p 1 I ≤ indexWeight p (Fin.cases w0 wn : Fin (N + 1) → ℝ) I := by
    rw [← indexWeight_eq_const_mul (fun _ => wLo) wLo I (fun _ _ => rfl)]
    exact indexWeight_mono hLo I
  have hhi : indexWeight p (Fin.cases 0 (fun _ => W) : Fin (N + 1) → ℝ) I ≤ W * indexWeight p 1 I := by
    rw [← indexWeight_eq_const_mul (fun _ => W) W I (fun _ _ => rfl)]
    refine indexWeight_mono (fun l => ?_) I
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
    · simpa using hWr
    · simp
  nlinarith

-- Project 11 · P.M34524 · lines 263–362
variable (p) in
def scaledRowTerm (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1) :
    MultiUnitPoly p N q d t :=
  (∏ ρ ∈ Finset.univ.erase ρ₀,
      liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)) ^ cn ρ) *
    X (multiUnitHeadIdx N q d t (MultiUnitElimVar.scale ρ₀, i)) ^
      (p ^ frameWittDepth N q t * (cn ρ₀ - frameInitialExponent N q d t) - (frameWittDepth N q t + 1) * W) *
    liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (PrimeFieldClosure p) (X (MultiUnitElimVar.scaledScalar ρ₀, i)) ^ frameInitialExponent N q d t *
    scaledRowLowOrderSum p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ a P

theorem sub_mul_div_pow_eq {m T W cn : ℕ} {γ : ℝ} (hW : (W : ℝ) = γ * (p : ℝ) ^ m) (hT : T ≤ cn)
    (hle : (m + 1) * W ≤ p ^ m * (cn - T)) :
    ((p ^ m * (cn - T) - (m + 1) * W : ℕ) : ℝ) / (p : ℝ) ^ m = cn - T - (m + 1) * γ := by
  have hp : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hT, Nat.cast_mul, hW]
  push_cast
  field_simp

theorem scaledRowTerm_mem_weightAtMost (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => frameWittDepth N q t + 1)
    (ω : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d → ℝ) (w0 wn wLo : ℝ)
    (h0 : ∀ ρ, ω (MultiUnitElimVar.scale ρ, i) = w0) (hn : ω (MultiUnitElimVar.scaledScalar ρ₀, i) = wn)
    (hLo : scaledRowLowOrderSum p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ a P ∈
      weightAtMost p _ (PrimeFieldClosure p) ω wLo)
    (hsum : ∑ ρ, cn ρ = frameScaleExponent N q d t * frameInitialExponent N q d t) :
    scaledRowTerm p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ cn W a P ∈
      weightAtMost p _ (PrimeFieldClosure p) ω
        (((frameScaleExponent N q d t * frameInitialExponent N q d t : ℕ) - cn ρ₀ : ℝ) * w0 +
          ((p ^ frameWittDepth N q t * (cn ρ₀ - frameInitialExponent N q d t) -
            (frameWittDepth N q t + 1) * W : ℕ) : ℝ) * (w0 / (p : ℝ) ^ frameWittDepth N q t) +
          frameInitialExponent N q d t * wn + wLo) := by
  have h1 := prod_pow_mem_weightAtMost (ω := ω) (Finset.univ.erase ρ₀)
    (fun ρ => liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
      (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)))
    cn (fun ρ => ω (MultiUnitElimVar.scale ρ, i)) fun ρ _ => liftForm_X_mem_weightAtMost (frameWittDepth N q t) ω _
  have h2 := X_head_pow_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
    (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d) (frameWittDepth N q t) ω
    (MultiUnitElimVar.scale ρ₀, i)
    (p ^ frameWittDepth N q t * (cn ρ₀ - frameInitialExponent N q d t) - (frameWittDepth N q t + 1) * W)
  have h3 := pow_mem_weightAtMost
    (liftForm_X_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
      (ι := MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d) (frameWittDepth N q t) ω
      (MultiUnitElimVar.scaledScalar ρ₀, i))
    (frameInitialExponent N q d t)
  refine weightAtMost_mono (le_of_eq ?_) (mul_mem_weightAtMost (mul_mem_weightAtMost (mul_mem_weightAtMost h1 h2) h3) hLo)
  have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
      ((frameScaleExponent N q d t * frameInitialExponent N q d t : ℕ) : ℝ) - cn ρ₀ := by
    have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
    rw [hsum] at this
    have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
        ((frameScaleExponent N q d t * frameInitialExponent N q d t : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  simp only [h0, hn, ← Finset.sum_mul, hs]

omit [Fact p.Prime] in
theorem liftForm_X_eq_head_pow {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    liftForm p (fun _ : ι => m + 1) K (X l) =
      X (⟨(l, 0), Nat.succ_pos m⟩ : WittCoordIdx fun _ : ι => m + 1) ^ p ^ m := by
  rw [liftForm, aeval_X, wittVariables_coeff_zero, Nat.add_sub_cancel]
  congr 1

theorem liftForm_powScale_sub_mem_relationSpace (u : ℕ)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) (X (MultiUnitElimVar.powScale, i)) -
      (∑ ρ,
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i))) ^ frameScaleExponent N q d t *
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.baseScale, i)) ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) := by
  have h := multiUnit_liftedRelationsMembership N q d t u p R σ B frameSel M M₀ s j₁ j₂ (.inr (.inr (.inl 0))) i
    (one_le_framePrimeCutoff N q d t u)
  simpa [multiUnitRelationFamily, multiUnitSystem, multiUnitElimEquations, map_sub, map_mul, map_pow, map_sum,
    rename_X, map_X] using h

theorem liftForm_scaledScalar_sub_mem_relationSpace (u : ℕ)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (i ρ : Fin d) :
    liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) (X (MultiUnitElimVar.scaledScalar ρ, i)) -
      liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
        (PrimeFieldClosure p) (X (MultiUnitElimVar.scale ρ, i)) *
        liftForm p (fun _ : MultiUnitElimVar N q d (frameMaxExponent N t) × Fin d => frameWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (MultiUnitElimVar.baseScale, i)) ∈
      relationSpace p (PrimeFieldClosure p) (frameWittDepth N q t + 1) (framePrimeCutoff N q d t u)
        (multiUnitRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (frameWittDepth N q t + 1)) := by
  have h := multiUnit_liftedRelationsMembership N q d t u p R σ B frameSel M M₀ s j₁ j₂ (.inr (.inl ρ)) i
    (one_le_framePrimeCutoff N q d t u)
  simpa [multiUnitRelationFamily, multiUnitSystem, multiUnitElimEquations, map_sub, map_mul, rename_X, map_X] using h

end ScaledRowEstimates

end EffectiveSubspaceReading.BranchC2MultiHelpers
