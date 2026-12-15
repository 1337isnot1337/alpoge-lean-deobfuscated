/- Reading edition
Proves that Witt evaluation preserves weighted homogeneity with coordinate degrees scaled
by powers of p and translates these degrees into normalized exact weights.
-/

import P.ExplicitBounds.W.WittEvaluationExactWeightProperty

noncomputable section

namespace ArithBounds.RothTheorem2.WittHomogeneity
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem is_weighted_homogeneous_aeval2 {σ τ R : Type*} [CommRing R] {w : σ → ℕ} {w' : τ → ℕ}
    {φ : MvPolynomial τ ℤ} {D : ℕ} (hφ : IsWeightedHomogeneous w' φ D) {g : τ → MvPolynomial σ R}
    (hg : ∀ t, IsWeightedHomogeneous w (g t) (w' t)) : IsWeightedHomogeneous w (aeval g φ) D := by
  rw [φ.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R),
    ← hφ (mem_support_iff.mp ha)]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  exact IsWeightedHomogeneous.prod _ _ _ fun t _ => (hg t).pow (a t)

section Structure
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem weighted_homogeneous_ghost_term {σ : Type*} (W : σ → ℕ) (f : MvPolynomial σ ℤ) (e i m : ℕ)
    (hi : i ≤ m)
    (hf : IsWeightedHomogeneous W f (e * p ^ i)) :
    IsWeightedHomogeneous W (C (p : ℤ) ^ i * f ^ p ^ (m - i)) (e * p ^ m) := by
  rw [← C_pow]
  have h := (hf.pow (p ^ (m - i))).C_mul ((p : ℤ) ^ i)
  convert h using 1
  rw [smul_eq_mul, ← mul_assoc, mul_comm (p ^ (m - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]

theorem witt_structure_weighted_homogeneous {idx : Type}
    (w : idx → ℕ) {Φ : MvPolynomial idx ℤ} {D : ℕ}
    (hΦ : IsWeightedHomogeneous w Φ D) (m : ℕ) :
    IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2) (wittStructureInt p Φ m)
        (D * p ^ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hWittStructure := wittStructureInt_prop p Φ m
  conv at hWittStructure => lhs; rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, Finset.sum_range_succ]
  simp only [map_mul, bind₁_C_right, bind₁_X_right, map_pow, Nat.sub_self, pow_zero, pow_one]
      at hWittStructure
  have hR : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (bind₁ (fun b => rename (Prod.mk b) (wittPolynomial p ℤ m)) Φ) (D * p ^ m) := by
    refine is_weighted_homogeneous_aeval2 (w' := fun b => w b * p ^ m) ?_ fun b => ?_
    · intro a ha
      have h := hΦ ha
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] at h ⊢
      rw [← h, Finset.sum_mul]
      simp only [mul_assoc]
    · rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
      refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
      simp only [map_mul, map_pow, rename_C, rename_X]
      exact weighted_homogeneous_ghost_term p _ _ (w b) i m
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (isWeightedHomogeneous_X ℤ (fun x : idx × ℕ => w x.1 * p ^ x.2) (b, i))
  have hS : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (∑ i ∈ Finset.range m, C (p : ℤ) ^ i * wittStructureInt p Φ i ^ p ^ (m - i)) (D * p ^ m) :=
    IsWeightedHomogeneous.sum _ _ _ fun i hi =>
      weighted_homogeneous_ghost_term p _ _ D i m (Finset.mem_range.mp hi).le
          (ih i (Finset.mem_range.mp hi))
  have hT : IsWeightedHomogeneous (fun x : idx × ℕ => w x.1 * p ^ x.2)
      (C (p : ℤ) ^ m * wittStructureInt p Φ m) (D * p ^ m) := by
    have heq : C (p : ℤ) ^ m * wittStructureInt p Φ m =
        bind₁ (fun b => rename (Prod.mk b) (wittPolynomial p ℤ m)) Φ -
          ∑ i ∈ Finset.range m, C (p : ℤ) ^ i * wittStructureInt p Φ i ^ p ^ (m - i) := by
      rw [← hWittStructure]; ring
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hR hS
  intro a ha
  apply hT
  rw [← C_pow, coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ha

end Structure

section WeightedWitt
variable {p : ℕ} [Fact p.Prime] {σ R : Type*} [CommRing R] (W : σ → ℕ)

def IsWittWeightedHomogeneous (e : ℕ) (x : WittVector p (MvPolynomial σ R)) : Prop :=
  ∀ j, IsWeightedHomogeneous W (x.coeff j) (e * p ^ j)

variable {W}

omit [Fact p.Prime] in
theorem IsWittWeightedHomogeneous.of_eq2 {e f : ℕ} {x : WittVector p (MvPolynomial σ R)} (hx : IsWittWeightedHomogeneous W e x)
    (h : e = f) :
    IsWittWeightedHomogeneous W f x := h ▸ hx

theorem witt_weighted_homogeneous_zero (e : ℕ) : IsWittWeightedHomogeneous W e (0 : WittVector p (MvPolynomial σ R)) :=
    fun j => by
  rw [WittVector.zero_coeff]; exact isWeightedHomogeneous_zero R W _

theorem IsWittWeightedHomogeneous.add {e : ℕ} {x y : WittVector p (MvPolynomial σ R)} (hx : IsWittWeightedHomogeneous W e x)
    (hy : IsWittWeightedHomogeneous W e y) : IsWittWeightedHomogeneous W e (x + y) := fun j => by
  rw [WittVector.add_coeff, WittVector.peval]
  have hΦ : IsWeightedHomogeneous (fun _ : Fin 2 => e) (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) e :=
    (isWeightedHomogeneous_X ℤ _ 0).add (isWeightedHomogeneous_X ℤ _ 1)
  refine is_weighted_homogeneous_aeval2 (witt_structure_weighted_homogeneous p _ hΦ j) ?_
  rintro ⟨b, i⟩
  fin_cases b
  · simpa using hx i
  · simpa using hy i

theorem IsWittWeightedHomogeneous.mul {e f : ℕ} {x y : WittVector p (MvPolynomial σ R)} (hx : IsWittWeightedHomogeneous W e x)
    (hy : IsWittWeightedHomogeneous W f y) : IsWittWeightedHomogeneous W (e + f) (x * y) := fun j => by
  rw [WittVector.mul_coeff, WittVector.peval]
  have hΦ : IsWeightedHomogeneous ![e, f] (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) (e + f) := by
    simpa using (isWeightedHomogeneous_X ℤ ![e, f] 0).mul (isWeightedHomogeneous_X ℤ ![e, f] 1)
  refine is_weighted_homogeneous_aeval2 (witt_structure_weighted_homogeneous p _ hΦ j) ?_
  rintro ⟨b, i⟩
  fin_cases b
  · simpa using hx i
  · simpa using hy i

theorem witt_weighted_homogeneous_int_cast (c : ℤ) : IsWittWeightedHomogeneous W 0 (c : WittVector p (MvPolynomial σ R)) :=
    fun j => by
  rw [← map_intCast (WittVector.map (Int.castRingHom (MvPolynomial σ R)) :
      WittVector p ℤ →+* WittVector p (MvPolynomial σ R)) c, WittVector.map_coeff, eq_intCast,
    ← map_intCast (C : R →+* MvPolynomial σ R), zero_mul]
  exact isWeightedHomogeneous_C W _

theorem IsWittWeightedHomogeneous.pow {e : ℕ} {x : WittVector p (MvPolynomial σ R)} (hx : IsWittWeightedHomogeneous W e x)
    (k : ℕ) :
    IsWittWeightedHomogeneous W (k * e) (x ^ k) := by
  induction k with
  | zero => simpa using witt_weighted_homogeneous_int_cast (p := p) (W := W) 1
  | succ k ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hx

theorem witt_weighted_homogeneous_prod {ι : Type*} (s : Finset ι) (x : ι → WittVector p (MvPolynomial σ R))
    (e : ι → ℕ)
    (hx : ∀ i ∈ s, IsWittWeightedHomogeneous W (e i) (x i)) : IsWittWeightedHomogeneous W (∑ i ∈ s, e i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_weighted_homogeneous_int_cast (p := p) (W := W) 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self i s)).mul
        (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

theorem witt_weighted_homogeneous_sum {ι : Type*} (s : Finset ι) (x : ι → WittVector p (MvPolynomial σ R)) (e : ℕ)
    (hx : ∀ i ∈ s, IsWittWeightedHomogeneous W e (x i)) : IsWittWeightedHomogeneous W e (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using witt_weighted_homogeneous_zero (p := p) (R := R) (W := W) e
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self i s)).add
        (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

end WeightedWitt

section Universal
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [CommRing K] (w : ι → ℕ)

omit [Fact p.Prime] in
theorem witt_variable_weighted_homogeneous (l : ι) :
    IsWittWeightedHomogeneous (fun v : CoordIndex dep => w v.1.1 * p ^ v.1.2) (w l) (wittVariables p dep K l) := fun j => by
  rw [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · exact isWeightedHomogeneous_X K (fun v : CoordIndex dep => w v.1.1 * p ^ v.1.2) (⟨(l, j), h⟩ : CoordIndex dep)
  · exact isWeightedHomogeneous_zero K _ _

theorem witt_aeval_weighted_homogeneous {d : ℕ} (G : MvPolynomial ι ℤ) (hG : G.IsWeightedHomogeneous w d) :
    IsWittWeightedHomogeneous (fun v : CoordIndex dep => w v.1.1 * p ^ v.1.2) d (aeval (wittVariables p dep K) G) := by
  rw [G.as_sum, map_sum]
  refine witt_weighted_homogeneous_sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, eq_intCast, Finsupp.prod]
  refine ((witt_weighted_homogeneous_int_cast _).mul (witt_weighted_homogeneous_prod a.support _ (fun l => a l * w l)
    fun l _ => (witt_variable_weighted_homogeneous K w l).pow (a l))).of_eq2 ?_
  rw [zero_add, ← hG (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum]
  rfl

omit [Fact p.Prime] in
theorem index_weight_eq_scaled_nat_weight (n : ℕ) (a : WittMultiIndex (fun _ : ι => n)) :
    indexWeight p (fun l => (w l : ℝ)) a =
      (p : ℝ) / (p : ℝ) ^ n *
          (Finsupp.weight (fun v : CoordIndex (fun _ : ι => n) => w v.1.1 * p ^ v.1.2) a : ℝ) := by
  simp only
      [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum, smul_eq_mul,
      nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ]
  ring

end Universal

end ArithBounds.RothTheorem2.WittHomogeneity

namespace ArithBounds.RothTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial WittHomogeneity

theorem witt_aeval_coeff_exact_weight : wittEvaluationExactWeight := by
  intro p _ ι _ _ w n d j G hG _
  rw [exactWeight, mem_restrictSupport_iff]
  intro a ha
  have h := witt_aeval_weighted_homogeneous (p := p) (dep := fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) w G hG j
    (mem_support_iff.mp (Finset.mem_coe.mp ha))
  show indexWeight p (fun l => (w l : ℝ)) a = _
  rw [index_weight_eq_scaled_nat_weight, h]
  push_cast
  ring

end ArithBounds.RothTheorem2
