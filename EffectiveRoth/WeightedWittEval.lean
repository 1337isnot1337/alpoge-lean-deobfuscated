import Mathlib.RingTheory.WittVector.StructurePolynomial
import RationalAbc.Certificates.Construction
import RationalAbc.Weights.Coordinates

/-!
# Weighted-homogeneous Witt vector evaluation bounds

Reading edition of project 11, `P.M06306` (lines 9–17) and `P.M92421` (lines 8–206).
Defines `WeightedWittCoeffBound` and proves `weighted_witt_coeff_bound`: when a polynomial
`G : MvPolynomial ι ℤ` is weighted-homogeneous of degree `d` with respect to `w : ι → ℕ`,
the `j`-th Witt coefficient (for `j < n`) of `G` evaluated at the universal Witt vectors
`wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)` is weighted-homogeneous of exact
normalized weight `d * p ^ (j + 1) / p ^ n` with respect to the real slot weights `fun l => (w l : ℝ)`.
-/

open MvPolynomial
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace EffectiveRothReading

-- Project 11 · P.M06306 · lines 9–15
/-- Every weighted-homogeneous polynomial evaluated on universal Witt vectors has each
truncation coefficient in the corresponding exact normalized weight space. -/
def WeightedWittCoeffBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (n d j : ℕ)
      (G : MvPolynomial ι ℤ),
    G.IsWeightedHomogeneous w d → j < n →
    (aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) G).coeff j ∈
      exactWeight p (fun _ : ι => n) (PrimeFieldClosure p) (fun l => (w l : ℝ))
        ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)

namespace WeightedWittEval

-- Project 11 · P.M92421 · lines 8–17
theorem isWeightedHomogeneous_aeval {σ τ R : Type*} [CommRing R] {w : σ → ℕ} {w' : τ → ℕ}
    {φ : MvPolynomial τ ℤ} {D : ℕ} (hφ : IsWeightedHomogeneous w' φ D)
    {g : τ → MvPolynomial σ R} (hg : ∀ t, IsWeightedHomogeneous w (g t) (w' t)) :
    IsWeightedHomogeneous w (aeval g φ) D := by
  rw [φ.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R),
    ← hφ (mem_support_iff.mp ha)]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  exact IsWeightedHomogeneous.prod _ _ _ fun t _ => (hg t).pow (a t)

section Structure
variable (p : ℕ) [Fact p.Prime]

-- Project 11 · P.M92421 · lines 22–31
omit [Fact p.Prime] in
theorem isWeightedHomogeneous_prime_pow_mul_pow {σ : Type*} (W : σ → ℕ) (f : MvPolynomial σ ℤ)
    (e i m : ℕ) (hi : i ≤ m) (hf : IsWeightedHomogeneous W f (e * p ^ i)) :
    IsWeightedHomogeneous W (C (p : ℤ) ^ i * f ^ p ^ (m - i)) (e * p ^ m) := by
  rw [← C_pow]
  have h := (hf.pow (p ^ (m - i))).C_mul ((p : ℤ) ^ i)
  convert h using 1
  rw [smul_eq_mul, ← mul_assoc, mul_comm (p ^ (m - i)) e, mul_assoc, ← pow_add,
    Nat.sub_add_cancel hi]

-- Project 11 · P.M92421 · lines 33–74
theorem isWeightedHomogeneous_wittStructureInt {idx : Type} (w : idx → ℕ)
    {Φ : MvPolynomial idx ℤ} {D : ℕ} (hΦ : IsWeightedHomogeneous w Φ D) (m : ℕ) :
    IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2) (wittStructureInt p Φ m)
      (D * p ^ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hprop := wittStructureInt_prop p Φ m
  conv at hprop => lhs; rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, Finset.sum_range_succ]
  simp only [map_mul, bind₁_C_right, bind₁_X_right, map_pow, Nat.sub_self, pow_zero, pow_one]
    at hprop
  have hR : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (bind₁ (fun b => rename (Prod.mk b) (wittPolynomial p ℤ m)) Φ) (D * p ^ m) := by
    refine isWeightedHomogeneous_aeval (w' := fun b => w b * p ^ m) ?_ fun b => ?_
    · intro a ha
      have h := hΦ ha
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] at h ⊢
      rw [← h, Finset.sum_mul]
      simp only [mul_assoc]
    · rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
      simp only [map_mul, map_pow, rename_C, rename_X]
      exact isWeightedHomogeneous_prime_pow_mul_pow p _ _ (w b) i m
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (isWeightedHomogeneous_X ℤ (fun x : idx × ℕ => w x.1 * p ^ x.2) (b, i))
  have hS : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (∑ i ∈ Finset.range m, C (p : ℤ) ^ i * wittStructureInt p Φ i ^ p ^ (m - i)) (D * p ^ m) :=
    IsWeightedHomogeneous.sum _ _ _ fun i hi =>
      isWeightedHomogeneous_prime_pow_mul_pow p _ _ D i m (Finset.mem_range.mp hi).le
        (ih i (Finset.mem_range.mp hi))
  have hT : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (C (p : ℤ) ^ m * wittStructureInt p Φ m) (D * p ^ m) := by
    have heq : C (p : ℤ) ^ m * wittStructureInt p Φ m =
        bind₁ (fun b => rename (Prod.mk b) (wittPolynomial p ℤ m)) Φ -
          ∑ i ∈ Finset.range m, C (p : ℤ) ^ i * wittStructureInt p Φ i ^ p ^ (m - i) := by
      rw [← hprop]; ring
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hR hS
  intro a ha
  apply hT
  rw [← C_pow, coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ha

end Structure

section WittHomogeneous
variable {p : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R] (W : σ → ℕ)

-- Project 11 · P.M92421 · lines 81–171
def WittCoeffWeightedHomogeneous (e : ℕ) (x : WittVector p (MvPolynomial σ R)) : Prop :=
  ∀ j, IsWeightedHomogeneous W (x.coeff j) (e * p ^ j)

variable {W}

omit [Fact p.Prime] in
theorem WittCoeffWeightedHomogeneous.of_eq {e f : ℕ} {x : WittVector p (MvPolynomial σ R)}
    (hx : WittCoeffWeightedHomogeneous W e x) (h : e = f) :
    WittCoeffWeightedHomogeneous W f x := h ▸ hx

theorem wittCoeffWeightedHomogeneous_zero (e : ℕ) :
    WittCoeffWeightedHomogeneous W e (0 : WittVector p (MvPolynomial σ R)) := fun j => by
  rw [WittVector.zero_coeff]; exact isWeightedHomogeneous_zero R W _

theorem WittCoeffWeightedHomogeneous.add {e : ℕ} {x y : WittVector p (MvPolynomial σ R)}
    (hx : WittCoeffWeightedHomogeneous W e x) (hy : WittCoeffWeightedHomogeneous W e y) :
    WittCoeffWeightedHomogeneous W e (x + y) := fun j => by
  rw [WittVector.add_coeff, WittVector.peval]
  have hΦ : IsWeightedHomogeneous (fun _ : Fin 2 => e) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) e :=
    (isWeightedHomogeneous_X ℤ _ 0).add (isWeightedHomogeneous_X ℤ _ 1)
  refine isWeightedHomogeneous_aeval (isWeightedHomogeneous_wittStructureInt p _ hΦ j) ?_
  rintro ⟨b, i⟩
  fin_cases b
  · simpa using hx i
  · simpa using hy i

theorem WittCoeffWeightedHomogeneous.mul {e f : ℕ} {x y : WittVector p (MvPolynomial σ R)}
    (hx : WittCoeffWeightedHomogeneous W e x) (hy : WittCoeffWeightedHomogeneous W f y) :
    WittCoeffWeightedHomogeneous W (e + f) (x * y) := fun j => by
  rw [WittVector.mul_coeff, WittVector.peval]
  have hΦ : IsWeightedHomogeneous ![e, f] (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) (e + f) := by
    simpa using (isWeightedHomogeneous_X ℤ ![e, f] 0).mul (isWeightedHomogeneous_X ℤ ![e, f] 1)
  refine isWeightedHomogeneous_aeval (isWeightedHomogeneous_wittStructureInt p _ hΦ j) ?_
  rintro ⟨b, i⟩
  fin_cases b
  · simpa using hx i
  · simpa using hy i

theorem wittCoeffWeightedHomogeneous_intCast (c : ℤ) :
    WittCoeffWeightedHomogeneous W 0 (c : WittVector p (MvPolynomial σ R)) := fun j => by
  rw [← map_intCast (WittVector.map (Int.castRingHom (MvPolynomial σ R)) :
      WittVector p ℤ →+* WittVector p (MvPolynomial σ R)) c, WittVector.map_coeff, eq_intCast,
    ← map_intCast (C : R →+* MvPolynomial σ R), zero_mul]
  exact isWeightedHomogeneous_C W _

theorem WittCoeffWeightedHomogeneous.pow {e : ℕ} {x : WittVector p (MvPolynomial σ R)}
    (hx : WittCoeffWeightedHomogeneous W e x) (k : ℕ) :
    WittCoeffWeightedHomogeneous W (k * e) (x ^ k) := by
  induction k with
  | zero => simpa using wittCoeffWeightedHomogeneous_intCast (p := p) (W := W) 1
  | succ k ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hx

theorem wittCoeffWeightedHomogeneous_prod {ι : Type*} (s : Finset ι)
    (x : ι → WittVector p (MvPolynomial σ R)) (e : ι → ℕ)
    (hx : ∀ i ∈ s, WittCoeffWeightedHomogeneous W (e i) (x i)) :
    WittCoeffWeightedHomogeneous W (∑ i ∈ s, e i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittCoeffWeightedHomogeneous_intCast (p := p) (W := W) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self i s)).mul
      (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

theorem wittCoeffWeightedHomogeneous_sum {ι : Type*} (s : Finset ι)
    (x : ι → WittVector p (MvPolynomial σ R)) (e : ℕ)
    (hx : ∀ i ∈ s, WittCoeffWeightedHomogeneous W e (x i)) :
    WittCoeffWeightedHomogeneous W e (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using wittCoeffWeightedHomogeneous_zero (p := p) (R := R) (W := W) e
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self i s)).add
      (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

end WittHomogeneous

section Universal
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [CommRing K] (w : ι → ℕ)

-- Project 11 · P.M92421 · lines 157–205
omit [Fact p.Prime] in
theorem wittVariables_weightedHomogeneous (l : ι) :
    WittCoeffWeightedHomogeneous (fun v : WittCoordIdx dep => w v.1.1 * p ^ v.1.2)
      (w l) (wittVariables p dep K l) := fun j => by
  rw [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · exact isWeightedHomogeneous_X K (fun v : WittCoordIdx dep => w v.1.1 * p ^ v.1.2)
      (⟨(l, j), h⟩ : WittCoordIdx dep)
  · exact isWeightedHomogeneous_zero K _ _

theorem aeval_wittVariables_weightedHomogeneous {d : ℕ} (G : MvPolynomial ι ℤ)
    (hG : G.IsWeightedHomogeneous w d) :
    WittCoeffWeightedHomogeneous (fun v : WittCoordIdx dep => w v.1.1 * p ^ v.1.2)
      d (aeval (wittVariables p dep K) G) := by
  rw [G.as_sum, map_sum]
  refine wittCoeffWeightedHomogeneous_sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, eq_intCast, Finsupp.prod]
  refine ((wittCoeffWeightedHomogeneous_intCast _).mul
    (wittCoeffWeightedHomogeneous_prod a.support _ (fun l => a l * w l)
      fun l _ => (wittVariables_weightedHomogeneous K w l).pow (a l))).of_eq ?_
  rw [zero_add, ← hG (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum]
  rfl

omit [Fact p.Prime] in
theorem indexWeight_eq_weight_wittStructure (n : ℕ) (a : WittMultiIndex (fun _ : ι => n)) :
    indexWeight p (fun l => (w l : ℝ)) a =
      (p : ℝ) / (p : ℝ) ^ n *
        (Finsupp.weight (fun v : WittCoordIdx (fun _ : ι => n) => w v.1.1 * p ^ v.1.2) a : ℝ) := by
  simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum,
    Finset.mul_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ]
  ring

end Universal

end WeightedWittEval

open WeightedWittEval

-- Project 11 · P.M92421 · lines 195–205
/-- Every weighted-homogeneous polynomial evaluated on universal Witt vectors satisfies
`WeightedWittCoeffBound`. -/
theorem weighted_witt_coeff_bound : WeightedWittCoeffBound := by
  intro p _ ι _ _ w n d j G hG _
  rw [exactWeight, mem_restrictSupport_iff]
  intro a ha
  have h := aeval_wittVariables_weightedHomogeneous (p := p) (dep := fun _ : ι => n)
    (PrimeFieldClosure p) w G hG j (mem_support_iff.mp (Finset.mem_coe.mp ha))
  show indexWeight p (fun l => (w l : ℝ)) a = _
  rw [indexWeight_eq_weight_wittStructure, h]
  push_cast
  ring

end EffectiveRothReading
