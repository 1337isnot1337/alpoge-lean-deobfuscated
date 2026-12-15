/- Reading edition
Encodes bounded bivariate differential relations and derivative syzygies as matrix kernels
and derives rank bounds after specialization to a field.
-/

import Mathlib
import P.ExplicitBounds.B.BivariateCoefficientVectorEncoding

noncomputable section

namespace ArithBounds

open Polynomial

section
variable {R : Type} [CommRing R]

def differentialRelationColumnCount (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def derivativeSyzygyColumnCount (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def differentialRelationMatrix (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (differentialRelationColumnCount a N)) R := fun o c =>
  bivariateCoeff
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun coeffs3 => iteratedWronskian G (bivariateMonomial (gridIndex (N - 1) (a * N) coeffs3)))
      (fun coeffs4 => -(G * bivariateMonomial (gridIndex (2 * N) (2 * a * N) coeffs4))) c)
    (gridIndex (3 * N) (3 * a * N) o)

def derivativeSyzygyMatrix (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (derivativeSyzygyColumnCount a N)) R := fun o c =>
  bivariateCoeff
    (Fin.addCases (motive := fun _ => R[X][X])
      (fun coeffs => bivariateMonomial (gridIndex (N - 1) (a * N) coeffs) * G)
      (fun coeffs2 => bivariateMonomial (gridIndex (N - 1) (a * N) coeffs2) * derivative G) c)
    (gridIndex (2 * N) (2 * a * N) o)

theorem ringHom_map_finAddCases {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ)
        c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

theorem map_differential_relation_matrix {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (differentialRelationMatrix a N G).map φ = differentialRelationMatrix a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, differentialRelationMatrix]
  rw [← bivariateCoeff_map]
  erw [ringHom_map_finAddCases]
  simp only [iteratedWronskian_map, map_bivariate_monomial, Polynomial.map_neg, Polynomial.map_mul]

theorem map_derivative_syzygy_matrix {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ)
    (G : R[X][X]) :
    (derivativeSyzygyMatrix a N G).map φ =
      derivativeSyzygyMatrix a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, derivativeSyzygyMatrix]
  rw [← bivariateCoeff_map]
  erw [ringHom_map_finAddCases]
  simp only [map_bivariate_monomial, Polynomial.map_mul, derivative_map]

theorem differential_matrix_mul_vec_coeff (a N : ℕ) (G : R[X][X]) (v : Fin (differentialRelationColumnCount a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (differentialRelationMatrix a N G).mulVec v o =
      bivariateCoeff (iteratedWronskian G (decodeLeft (N - 1) (a * N) (2 * N) (2 * a * N) v) -
          G * decodeRight (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (gridIndex (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)),
    differentialRelationMatrix a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [differentialRelationMatrix, Fin.addCases_left, Fin.addCases_right, decodeLeft, decodeRight,
    ofCoeffVector, iteratedWronskian_sum_const_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    bivariateCoeff_add, bivariateCoeff_sum, bivariateCoeff_neg, mul_left_comm G, bivariateCoeff_const_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring

theorem syzygy_matrix_mul_vec_coeff (a N : ℕ) (G : R[X][X])
    (v : Fin (derivativeSyzygyColumnCount a N) → R) (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (derivativeSyzygyMatrix a N G).mulVec v o =
      bivariateCoeff (decodeLeft (N - 1) (a * N) (N - 1) (a * N) v * G +
          decodeRight (N - 1) (a * N) (N - 1) (a * N) v * derivative G)
        (gridIndex (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)),
    derivativeSyzygyMatrix a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [derivativeSyzygyMatrix, Fin.addCases_left, Fin.addCases_right, decodeLeft,
    decodeRight, ofCoeffVector, Finset.sum_mul, mul_assoc, bivariateCoeff_add, bivariateCoeff_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [bivariateCoeff_const_mul, mul_comm]

end

private theorem bidegree_bound_derivative2 {R : Type} [CommRing R] {A T : ℕ} {u : R[X][X]}
    (h : HasBidegreeBound A T u) : HasBidegreeBound (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.derivative2.2⟩

section
variable {K : Type} [Field K]
variable {a N : ℕ} {G : K[X][X]}

theorem bidegree_bound_differential_residual (hG : HasBidegreeBound N (a * N) G) {u w : K[X][X]}
    (hu : HasBidegreeBound (N - 1) (a * N) u) (hw : HasBidegreeBound (2 * N) (2 * a * N) w) :
    HasBidegreeBound (3 * N) (3 * a * N) (iteratedWronskian G u - G * w) := by
  have hg := hG.derivative2
  have hu' : HasBidegreeBound (2 * N) (2 * a * N) (mixedWronskian G u) :=
    ((hg.mul hu.coeffDerivative).mono (by omega) (by ring_nf; rfl)).sub2
      ((hG.coeffDerivative.mul hu.derivative2).mono (by omega) (by ring_nf; rfl))
  have hg' : HasBidegreeBound (2 * N) (2 * a * N) (mixedWronskian G (derivative G)) :=
    ((hg.mul hg.coeffDerivative).mono (by omega) (by ring_nf; rfl)).sub2
      ((hG.coeffDerivative.mul hg.derivative2).mono (by omega) (by ring_nf; rfl))
  exact (((hg.mul hu').mono (by omega) (by ring_nf; rfl)).sub2
    ((hu.mul hg').mono (by omega) (by ring_nf; rfl))).sub2
      ((hG.mul hw).mono (by omega) (by ring_nf; rfl))

theorem bidegree_bound_derivative_combination (hG : HasBidegreeBound N (a * N) G) {x y : K[X][X]}
    (hx : HasBidegreeBound (N - 1) (a * N) x) (hy : HasBidegreeBound (N - 1) (a * N) y) :
    HasBidegreeBound (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (by ring_nf; rfl)).add
    ((hy.mul hG.derivative2).mono (by omega) (by ring_nf; rfl))

theorem differential_mul_vec_eq_zero_iff (hG : HasBidegreeBound N (a * N) G)
    (v : Fin (differentialRelationColumnCount a N) → K) :
    (differentialRelationMatrix a N G).mulVec v = 0 ↔
      SatisfiesDifferentialEquation G (decodeLeft (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (decodeRight (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  refine ⟨fun h => sub_eq_zero.mp ?_, fun h => funext fun o => ?_⟩
  · refine eq_zero_of_indexed_coeff_zero (bidegree_bound_differential_residual hG (bidegree_bound_decode_left v)
      (bidegree_bound_decode_right v)) fun o => ?_
    rw [← differential_matrix_mul_vec_coeff, h, Pi.zero_apply]
  · rw [differential_matrix_mul_vec_coeff, sub_eq_zero.mpr h, bivariateCoeff_zero, Pi.zero_apply]

theorem syzygy_mul_vec_eq_zero_iff (hG : HasBidegreeBound N (a * N) G)
    (v : Fin (derivativeSyzygyColumnCount a N) → K) :
    (derivativeSyzygyMatrix a N G).mulVec v = 0 ↔
      decodeLeft (N - 1) (a * N) (N - 1) (a * N) v * G +
        decodeRight (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  refine ⟨fun h => ?_, fun h => funext fun o => ?_⟩
  · refine eq_zero_of_indexed_coeff_zero (bidegree_bound_derivative_combination hG (bidegree_bound_decode_left v)
      (bidegree_bound_decode_right v)) fun o => ?_
    rw [← syzygy_matrix_mul_vec_coeff, h, Pi.zero_apply]
  · rw [syzygy_matrix_mul_vec_coeff, h, bivariateCoeff_zero, Pi.zero_apply]

theorem rank_add_finrank_ker_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

theorem two_le_finrank_of_linearIndependent_pair {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) :
    2 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩)) : Submodule.span K (Set.range ![x, y]) ≤ p)
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

theorem one_le_finrank_of_mem_ne_zero {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : Submodule K V) {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end

theorem specialized_relation_rank_bounds :
    ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
      HasBidegreeBound N (a * N) (G.map (mapRingHom φ)) →
      ((∀ u w : K[X][X], HasBidegreeBound (N - 1) (a * N) u → HasBidegreeBound (2 * N) (2 * a * N) w →
        SatisfiesDifferentialEquation (G.map (mapRingHom φ)) u w →
          w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
        differentialRelationColumnCount a N ≤ ((differentialRelationMatrix a N G).map φ).rank + 1) ∧
      (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], HasBidegreeBound (N - 1) (a * N) u →
        HasBidegreeBound (2 * N) (2 * a * N) w →
        SatisfiesDifferentialEquation (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative
          (G.map (mapRingHom φ))) →
        ((differentialRelationMatrix a N G).map φ).rank + 2 ≤ differentialRelationColumnCount a N) ∧
      ((∀ x y : K[X][X], HasBidegreeBound (N - 1) (a * N) x → HasBidegreeBound (N - 1) (a * N) y →
          x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
        derivativeSyzygyColumnCount a N ≤ ((derivativeSyzygyMatrix a N G).map φ).rank) ∧
      (∀ x y : K[X][X], HasBidegreeBound (N - 1) (a * N) x → HasBidegreeBound (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
        ((derivativeSyzygyMatrix a N G).map φ).rank < derivativeSyzygyColumnCount a N) := by
  intro a N R _ G K _ φ _ hG
  rw [map_differential_relation_matrix, map_derivative_syzygy_matrix]
  set H := G.map (mapRingHom φ)
  have hFirstMatrix := rank_add_finrank_ker_eq (differentialRelationMatrix a N H)
  have hSecondMatrix := rank_add_finrank_ker_eq (derivativeSyzygyMatrix a N H)
  have hMemFirstKerIff : ∀ v, v ∈ LinearMap.ker (differentialRelationMatrix a N H).mulVecLin ↔
      SatisfiesDifferentialEquation H (decodeLeft (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (decodeRight (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, differential_mul_vec_eq_zero_iff hG]
  have hMemSecondKerIff : ∀ v, v ∈ LinearMap.ker (derivativeSyzygyMatrix a N H).mulVecLin ↔
      decodeLeft (N - 1) (a * N) (N - 1) (a * N) v * H +
        decodeRight (N - 1) (a * N) (N - 1) (a * N) v * derivative H = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, syzygy_mul_vec_eq_zero_iff hG]
  have hg := bidegree_bound_derivative2 hG
  set g : Fin (differentialRelationColumnCount a N) → K :=
    encodePair (N - 1) (a * N) (2 * N) (2 * a * N) (derivative H) 0
  have hgKer : g ∈ LinearMap.ker (differentialRelationMatrix a N H).mulVecLin := by
    refine (hMemFirstKerIff g).mpr ?_
    rw [decode_left_encode_pair _ hg, decode_right_encode_pair _ bidegree_bound_zero, SatisfiesDifferentialEquation,
      iteratedWronskian_derivative_self, mul_zero]
  refine ⟨fun h => ?_, fun hd u w hu hw hR hNonzero => ?_, fun h => ?_, fun x y hx hy hxy hNonzero => ?_⟩
  · have hle : LinearMap.ker (differentialRelationMatrix a N H).mulVecLin ≤ K ∙ g := fun v hWitness => by
      obtain ⟨hw0, c, hc⟩ := h _ _ (bidegree_bound_decode_left v) (bidegree_bound_decode_right v) ((hMemFirstKerIff v).mp hWitness)
      have e := encode_pair_decode (A := N - 1) (T := a * N) (A' := 2 * N)
        (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← smul_encode_pair] at e
      exact Submodule.mem_span_singleton.mpr ⟨c, e⟩
    have := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({g} : Set _))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at this
    omega
  · set p : Fin (differentialRelationColumnCount a N) → K := encodePair (N - 1) (a * N) (2 * N) (2 * a * N) u w
    have hWitness : p ∈ LinearMap.ker (differentialRelationMatrix a N H).mulVecLin :=
      (hMemFirstKerIff p).mpr (by rwa [decode_left_encode_pair _ hu, decode_right_encode_pair _ hw])
    have hli : LinearIndependent K ![p, g] := by
      refine linearIndependent_fin2.mpr ⟨fun h0 => hd ?_, fun c hc => ?_⟩
      · exact (encode_pair_injective_of_bounds hg bidegree_bound_zero bidegree_bound_zero bidegree_bound_zero
          (h0.trans encode_pair_zero.symm)).1
      · have huw := encode_pair_injective_of_bounds (hg.const_mul3 c) (bidegree_bound_zero.const_mul3 c) hu hw
          ((smul_encode_pair c _ _).symm.trans hc)
        rcases hNonzero with h | h
        · exact h (huw.2.symm.trans (mul_zero _))
        · exact h c huw.1.symm
    have := two_le_finrank_of_linearIndependent_pair _ hWitness hgKer hli
    omega
  · have hbot : LinearMap.ker (derivativeSyzygyMatrix a N H).mulVecLin = ⊥ := by
      refine eq_bot_iff.mpr fun v hWitness => (Submodule.mem_bot K).mpr ?_
      obtain ⟨hx0, hy0⟩ := h _ _ (bidegree_bound_decode_left v) (bidegree_bound_decode_right v) ((hMemSecondKerIff v).mp hWitness)
      have e := encode_pair_decode (A := N - 1) (T := a * N) (A' := N - 1)
        (T' := a * N) v
      rw [hx0, hy0, encode_pair_zero] at e
      exact e.symm
    rw [hbot, finrank_bot] at hSecondMatrix
    omega
  · set q : Fin (derivativeSyzygyColumnCount a N) → K := encodePair (N - 1) (a * N) (N - 1) (a * N) x y
    have hWitness : q ∈ LinearMap.ker (derivativeSyzygyMatrix a N H).mulVecLin :=
      (hMemSecondKerIff q).mpr (by rwa [decode_left_encode_pair _ hx, decode_right_encode_pair _ hy])
    have hQNeZero : q ≠ 0 := fun h0 => by
      obtain ⟨rfl, rfl⟩ := encode_pair_injective_of_bounds hx hy bidegree_bound_zero bidegree_bound_zero
        (h0.trans encode_pair_zero.symm)
      simp at hNonzero
    have := one_le_finrank_of_mem_ne_zero _ hWitness hQNeZero
    omega

end ArithBounds
