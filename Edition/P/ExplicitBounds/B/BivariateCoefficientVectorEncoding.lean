/- Reading edition
Encodes bivariate polynomials with separate degree bounds as finite coefficient vectors
and proves reconstruction, arithmetic closure and invertibility of the paired encoding.
-/

import Mathlib
import P.ExplicitBounds.B.BivariateInfinitesimalDerivations

noncomputable section

namespace ArithBounds

open Polynomial

variable {R : Type} [CommRing R]

def HasBidegreeBound (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def gridIndex (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def bivariateMonomial (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def bivariateCoeff (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

theorem bivariateCoeff_add (P Q : R[X][X]) (e : ℕ × ℕ) :
    bivariateCoeff (P + Q) e = bivariateCoeff P e + bivariateCoeff Q e := by
  simp [bivariateCoeff]

theorem bivariateCoeff_neg (P : R[X][X]) (e : ℕ × ℕ) : bivariateCoeff (-P) e = -bivariateCoeff P e := by
  simp [bivariateCoeff]

theorem bivariateCoeff_zero (e : ℕ × ℕ) : bivariateCoeff (0 : R[X][X]) e = 0 := by
  simp [bivariateCoeff]

theorem bivariateCoeff_sum {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    bivariateCoeff (∑ i ∈ s, f i) e = ∑ i ∈ s, bivariateCoeff (f i) e := by
  simp [bivariateCoeff]

theorem bivariateCoeff_const_mul (c : R) (P : R[X][X]) (e : ℕ × ℕ) :
    bivariateCoeff (C (C c) * P) e = c * bivariateCoeff P e := by
  simp [bivariateCoeff, coeff_C_mul]

theorem specialized_coeff_bivariate_monomial (e f : ℕ × ℕ) :
    bivariateCoeff (bivariateMonomial e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  by_cases h₁ : e₁ = f₁ <;> by_cases h₂ : e₂ = f₂ <;>
    simp [bivariateCoeff, bivariateMonomial, coeff_monomial, h₁, h₂]

theorem bivariateCoeff_map {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    bivariateCoeff (P.map (mapRingHom φ)) e = φ (bivariateCoeff P e) := by
  simp [bivariateCoeff, coeff_map]

theorem map_bivariate_monomial {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (bivariateMonomial e : R[X][X]).map (mapRingHom φ) = bivariateMonomial e := by
  simp [bivariateMonomial]

theorem gridIndex_injective (A T : ℕ) : Function.Injective (gridIndex A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [gridIndex, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem gridIndex_le {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) :
    (gridIndex A T k).1 ≤ A ∧ (gridIndex A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2,
    Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

theorem exists_expToFinsupp_eq {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) :
    ∃ k, gridIndex A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩),
    by simp [gridIndex]⟩

def ofCoeffVector (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * bivariateMonomial (gridIndex A T k)

theorem coeff_of_vector_eq_sum (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    bivariateCoeff (ofCoeffVector A T v) e = ∑ k, if gridIndex A T k = e then v k else 0 := by
  simp only [ofCoeffVector, bivariateCoeff_sum, bivariateCoeff_const_mul, specialized_coeff_bivariate_monomial, mul_ite, mul_one,
    mul_zero]

theorem coeff_of_vector_at_index (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R)
    (k : Fin ((A + 1) * (T + 1))) :
    bivariateCoeff (ofCoeffVector A T v) (gridIndex A T k) = v k := by
  rw [coeff_of_vector_eq_sum, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(gridIndex_injective A T).ne hl]
  · simp

theorem coeff_of_vector_zero_outside {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : bivariateCoeff (ofCoeffVector A T v) e = 0 := by
  rw [coeff_of_vector_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  exact hk ▸ gridIndex_le k

theorem bidegree_bound_iff_coeff_support {A T : ℕ} {P : R[X][X]} :
    HasBidegreeBound A T P ↔ ∀ e : ℕ × ℕ, bivariateCoeff P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h₁, h₂⟩ e he
    refine ⟨not_lt.mp fun h => he ?_, not_lt.mp fun h => he ?_⟩
    · simp [bivariateCoeff, coeff_eq_zero_of_natDegree_lt (h₁.trans_lt h)]
    · exact coeff_eq_zero_of_natDegree_lt ((h₂ e.1).trans_lt h)
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      by_contra hc
      exact (h (i, j) hc).1.not_gt hi
    · by_contra hc
      exact (h (i, j) hc).2.not_gt hj

theorem bidegree_bound_of_coeff_vector (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) :
    HasBidegreeBound A T (ofCoeffVector A T v) :=
  bidegree_bound_iff_coeff_support.mpr fun _ he => by_contra fun h => he (coeff_of_vector_zero_outside v h)

theorem of_coeff_vector_coeff_eq {A T : ℕ} {P : R[X][X]} (hP : HasBidegreeBound A T P) :
    ofCoeffVector A T (fun k => bivariateCoeff P (gridIndex A T k)) = P := by
  ext i j
  change bivariateCoeff _ (i, j) = bivariateCoeff P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := exists_expToFinsupp_eq (e := (i, j)) h.1 h.2
    rw [← hk, coeff_of_vector_at_index]
  · rw [coeff_of_vector_zero_outside _ h]
    by_contra hc
    exact h (bidegree_bound_iff_coeff_support.mp hP (i, j) (Ne.symm hc))

theorem eq_zero_of_indexed_coeff_zero {A T : ℕ} {P : R[X][X]} (hP : HasBidegreeBound A T P)
    (h : ∀ k, bivariateCoeff P (gridIndex A T k) = 0) : P = 0 := by
  rw [← of_coeff_vector_coeff_eq hP]
  simp [h, ofCoeffVector]

theorem bidegree_bound_zero {A T : ℕ} : HasBidegreeBound A T (0 : R[X][X]) :=
  ⟨by simp, fun _ => by simp⟩

theorem bidegree_bound_bivariate_monomial (e : ℕ × ℕ) : HasBidegreeBound e.1 e.2 (bivariateMonomial e : R[X][X]) := by
  refine bidegree_bound_iff_coeff_support.mpr fun f hf => ?_
  rw [specialized_coeff_bivariate_monomial] at hf
  split_ifs at hf with h
  · exact h ▸ ⟨le_rfl, le_rfl⟩
  · exact absurd rfl hf

theorem HasBidegreeBound.mono {A T A' T' : ℕ} {u : R[X][X]} (h : HasBidegreeBound A T u) (hA : A ≤ A')
    (hT : T ≤ T') : HasBidegreeBound A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem HasBidegreeBound.const_mul3 {A T : ℕ} {P : R[X][X]} (c : R) (hP : HasBidegreeBound A T P) :
    HasBidegreeBound A T (C (C c) * P) :=
  bidegree_bound_iff_coeff_support.mpr fun e he =>
    bidegree_bound_iff_coeff_support.mp hP e (right_ne_zero_of_mul (by rwa [bivariateCoeff_const_mul] at he))

theorem HasBidegreeBound.derivative2 {A T : ℕ} {u : R[X][X]} (h : HasBidegreeBound A T u) :
    HasBidegreeBound A T (Polynomial.derivative u) := by
  refine ⟨(natDegree_derivative_le u).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← C_add]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

theorem HasBidegreeBound.coeffDerivative {A T : ℕ} {u : R[X][X]} (h : HasBidegreeBound A T u) :
    HasBidegreeBound A T (coeffDerivative u) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [coeff_coeff_derivative, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hj), derivative_zero]
  · rw [coeff_coeff_derivative]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

theorem HasBidegreeBound.add {A T : ℕ} {u v : R[X][X]} (hu : HasBidegreeBound A T u) (hWitness : HasBidegreeBound A T v) :
    HasBidegreeBound A T (u + v) := by
  refine ⟨natDegree_add_le_of_degree_le hu.1 hWitness.1, fun i => ?_⟩
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hu.2 i) (hWitness.2 i)

theorem HasBidegreeBound.neg2 {A T : ℕ} {u : R[X][X]} (hu : HasBidegreeBound A T u) : HasBidegreeBound A T (-u) :=
  ⟨(natDegree_neg u).trans_le hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

theorem HasBidegreeBound.sub2 {A T : ℕ} {u v : R[X][X]} (hu : HasBidegreeBound A T u) (hWitness : HasBidegreeBound A T v) :
    HasBidegreeBound A T (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hWitness.neg2

theorem HasBidegreeBound.mul {A T A₂ T₂ : ℕ} {u v : R[X][X]} (hu : HasBidegreeBound A T u)
    (hWitness : HasBidegreeBound A₂ T₂ v) : HasBidegreeBound (A + A₂) (T + T₂) (u * v) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hu.1 hWitness.1), fun i => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_mul_le.trans (add_le_add (hu.2 _) (hWitness.2 _))

def encodePair (A T A' T' : ℕ) (u w : R[X][X]) :
    Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => bivariateCoeff u (gridIndex A T k))
    (fun k => bivariateCoeff w (gridIndex A' T' k))

def decodeLeft (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  ofCoeffVector A T fun k => v (Fin.castAdd _ k)

def decodeRight (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  ofCoeffVector A' T' fun k => v (Fin.natAdd _ k)

section
variable {A T A' T' : ℕ}

theorem decode_left_encode_pair {u : R[X][X]} (w : R[X][X]) (hu : HasBidegreeBound A T u) :
    decodeLeft A T A' T' (encodePair A T A' T' u w) = u := by
  simpa only [decodeLeft, encodePair, Fin.addCases_left] using of_coeff_vector_coeff_eq hu

theorem decode_right_encode_pair (u : R[X][X]) {w : R[X][X]} (hw : HasBidegreeBound A' T' w) :
    decodeRight A T A' T' (encodePair A T A' T' u w) = w := by
  simpa only [decodeRight, encodePair, Fin.addCases_right] using of_coeff_vector_coeff_eq hw

theorem encode_pair_decode (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    encodePair A T A' T' (decodeLeft A T A' T' v) (decodeRight A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [encodePair, decodeLeft, decodeRight, coeff_of_vector_at_index]

theorem smul_encode_pair (c : R) (u w : R[X][X]) :
    c • encodePair A T A' T' u w = encodePair A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [encodePair, bivariateCoeff_const_mul]

theorem encode_pair_zero : encodePair A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [encodePair, bivariateCoeff_zero]

theorem encode_pair_injective_of_bounds {u w u' w' : R[X][X]} (hu : HasBidegreeBound A T u) (hw : HasBidegreeBound A' T' w)
    (hu' : HasBidegreeBound A T u') (hw' : HasBidegreeBound A' T' w')
    (h : encodePair A T A' T' u w = encodePair A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← decode_left_encode_pair w hu, h, decode_left_encode_pair w' hu'],
    by rw [← decode_right_encode_pair u hw, h, decode_right_encode_pair u' hw']⟩

theorem bidegree_bound_decode_left (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    HasBidegreeBound A T (decodeLeft A T A' T' v) :=
  bidegree_bound_of_coeff_vector _ _ _

theorem bidegree_bound_decode_right (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    HasBidegreeBound A' T' (decodeRight A T A' T' v) :=
  bidegree_bound_of_coeff_vector _ _ _

end

end ArithBounds
