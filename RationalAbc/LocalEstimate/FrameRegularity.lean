import RationalAbc.OrderCost
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Regularity tests for a rational frame

A rational function is regular at a finite point if its reduced
denominator does not vanish there. At infinity the numerator degree
must be at most the denominator degree. The interpolation matrix has
a common denominator Q with one factor of order n at each node.
This file gives the regularity tests after cancelling these factors.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial Matrix
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

variable {K : Type} [Field K]

-- Project 11 · P.M28492 · line 24
def regularAt (s : OnePoint K) (r : RatFunc K) : Prop := s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0

-- Project 11 · P.M27062 · lines 12–17, 22–25, 69
abbrev embedPolynomial : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
abbrev parameter (c : K) : RatFunc K := RatFunc.X - RatFunc.C c

theorem embed_parameter (c : K) : embedPolynomial (X - C c) = parameter c := by simp
theorem embed_ne_zero {p : K[X]} (h : p ≠ 0) : embedPolynomial p ≠ 0 := RatFunc.algebraMap_ne_zero h
theorem parameter_ne_zero (c : K) : parameter c ≠ 0 := embed_parameter c ▸ embed_ne_zero (X_sub_C_ne_zero c)
theorem regular_quotient {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) : regularAt (c : OnePoint K) (embedPolynomial p / embedPolynomial q) :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem regularAt_infty {r : RatFunc K} : regularAt OnePoint.infty r ↔ r.intDegree ≤ 0 := Iff.rfl
theorem regular_polynomial (c : K) (p : K[X]) :
    regularAt (c : OnePoint K) (embedPolynomial p) := by simp [regularAt]

-- Project 11 · P.M27062 · lines 80–97
theorem intDegree_X_zpow (a : ℤ) : (RatFunc.X ^ a : RatFunc K).intDegree = a := by
  have h (n : ℕ) : (RatFunc.X ^ n : RatFunc K).intDegree = n := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]
  rcases a with n | n
  · simpa using h n
  · rw [zpow_negSucc, RatFunc.intDegree_inv, h]; rfl

theorem regular_at_infty_iff (a : ℤ) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    regularAt OnePoint.infty (RatFunc.X ^ a * (embedPolynomial p / embedPolynomial q)) ↔ a + p.natDegree ≤ q.natDegree := by
  rw [regularAt_infty, RatFunc.intDegree_mul (zpow_ne_zero _ RatFunc.X_ne_zero)
    (div_ne_zero (embed_ne_zero hp) (embed_ne_zero hq)), RatFunc.intDegree_div (embed_ne_zero hp) (embed_ne_zero hq),
    intDegree_X_zpow, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
theorem regular_at_infty (a : ℤ) {p q : K[X]} (hq : q ≠ 0) (h : a + p.natDegree ≤ q.natDegree) :
    regularAt OnePoint.infty (RatFunc.X ^ a * (embedPolynomial p / embedPolynomial q)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [regularAt]
  · exact (regular_at_infty_iff a hp hq).2 h

-- Project 11 · P.M27062 · lines 117–133
section
variable {k : ℕ} (b : Fin k → K) (n : Fin k → ℕ)
def halfModulus : K[X] := ∏ v, (X - C (b v)) ^ n v
theorem monic_halfModulus : (halfModulus b n).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _
theorem halfModulus_ne_zero : halfModulus b n ≠ 0 := (monic_halfModulus b n).ne_zero
theorem degree_halfModulus : (halfModulus b n).natDegree = ∑ v, n v := by
  rw [halfModulus, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
  simp [natDegree_pow]
variable {b}
theorem nonzero_away {s : K} (hs : ∀ v, s ≠ b v) : (halfModulus b n).eval s ≠ 0 := by
  rw [halfModulus, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun v _ => by simp [sub_eq_zero, hs v]
theorem factor_at (hb : Function.Injective b) (v : Fin k) :
    ∃ q : K[X], q.eval (b v) ≠ 0 ∧ halfModulus b n = (X - C (b v)) ^ n v * q := by
  refine ⟨∏ w ∈ Finset.univ.erase v, (X - C (b w)) ^ n w, ?_, (Finset.mul_prod_erase _ _ (Finset.mem_univ v)).symm⟩
  rw [eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  simp [sub_eq_zero, hb.eq_iff, (Finset.ne_of_mem_erase hw).symm]
end

-- Project 11 · P.M01480 · lines 14–30, 36–43, 81–90
section
variable {A : Type} [CommRing A]
def lower (α : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
def upper (β : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
def torus (t : Aˣ) : SpecialLinearGroup (Fin 2) A := ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩

private theorem determinant (g : SpecialLinearGroup (Fin 2) A) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [det_fin_two] at h

private theorem ext_four {g k : SpecialLinearGroup (Fin 2) A} (h00 : g 0 0 = k 0 0) (h01 : g 0 1 = k 0 1)
    (h10 : g 1 0 = k 1 0) (h11 : g 1 1 = k 1 1) : g = k := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem entry_product (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem upper00 (β : A) : upper β 0 0 = 1 := rfl
private theorem upper01 (β : A) : upper β 0 1 = β := rfl
private theorem upper10 (β : A) : upper β 1 0 = 0 := rfl
private theorem upper11 (β : A) : upper β 1 1 = 1 := rfl
private theorem torus00 (t : Aˣ) : torus t 0 0 = (t⁻¹ : Aˣ) := rfl
private theorem torus01 (t : Aˣ) : torus t 0 1 = 0 := rfl
private theorem torus10 (t : Aˣ) : torus t 1 0 = 0 := rfl
private theorem torus11 (t : Aˣ) : torus t 1 1 = t := rfl

/-- A determinant-one matrix fixing the first coordinate line is an
inverse scaling on that line followed, in matrix order, by a shear. -/
theorem upper_factor (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = torus t * upper β := by
  have hd : g 0 0 * g 1 1 = 1 := by linear_combination determinant g + g 0 1 * h
  refine ⟨⟨g 1 1, g 0 0, by rw [mul_comm, hd], hd⟩, g 0 1 * g 1 1, ?_⟩
  apply ext_four <;> simp only [entry_product, torus00, torus01, torus10, torus11, upper00, upper01,
    upper10, upper11, Units.inv_mk]
  · ring
  · linear_combination (-g 0 1) * hd
  · rw [h]; ring
  · ring
end

-- Project 11 · P.M33961 · line 38
def targetFrame (s : OnePoint K) : SpecialLinearGroup (Fin 2) K := s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ lower

-- Project 11 · P.M87624 · lines 12–22
def regularMatrix (s : OnePoint K) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop := ∀ i j, regularAt s (g i j)
abbrev extendMatrix (g : SpecialLinearGroup (Fin 2) K) : SpecialLinearGroup (Fin 2) (RatFunc K) :=
  SpecialLinearGroup.map (algebraMap K (RatFunc K)) g
def localPower (c : K) (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (parameter c ^ n) (pow_ne_zero n (parameter_ne_zero c))
def powerAtInfinity (K : Type) [Field K] (n : ℕ) : (RatFunc K)ˣ := Units.mk0 (RatFunc.X ^ n) (pow_ne_zero n RatFunc.X_ne_zero)

/-- At each node remove its target frame and local diagonal on
the left. At infinity remove the degree gap diagonal on the right. -/
structure PrescribedFrame {k : ℕ} (b : Fin k → K) (κ : Fin k → SpecialLinearGroup (Fin 2) K) (n : Fin k → ℕ) (G : ℕ)
    (g : SpecialLinearGroup (Fin 2) (RatFunc K)) : Prop where
  node : ∀ v, ∃ r, regularMatrix (b v : OnePoint K) r ∧ g = extendMatrix (κ v) * torus (localPower (b v) (n v)) * r
  off : ∀ s : K, (∀ v, s ≠ b v) → regularMatrix (s : OnePoint K) g
  infty : ∃ r, regularMatrix OnePoint.infty r ∧ g = r * torus (powerAtInfinity K G)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
