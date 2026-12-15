/- Reading edition
Defines products of (X − node)ᵇ over earlier nodes and bounds their degrees. Shows that
after translation they give lower node factors and that lower projections kill their
binomial images while selections factor.
-/

module
public import P.Zeta.N.NodeFactorDefinitions

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.LowerNodeFactorization

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial ZetaTheory.Probabilistic.StackedRelative

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def lowerNodePoly (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X - Polynomial.C (F.node w)) ^ b

theorem natDegree_lowerNodePoly_add_lt (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) (j : ℕ) (hj : j < e') :
    (lowerNodePoly F b m).natDegree + j < e := by
  have h1 : (lowerNodePoly F b m).natDegree ≤ k * b := by
    unfold lowerNodePoly
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => b) fun w _ => ?_).trans ?_
    · exact (Polynomial.natDegree_pow_le_of_le b (Polynomial.natDegree_X_sub_C_le (F.node w))).trans
        (Nat.mul_one b).le
    · rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right b ((Finset.card_le_univ _).trans (Fintype.card_fin k).le)
  calc (lowerNodePoly F b m).natDegree + j < k * b + e' := Nat.add_lt_add_of_le_of_lt h1 hj
    _ = e' + k * b := Nat.add_comm _ _
    _ ≤ e := he

theorem sum_binomShift_mul_coeff2 (c : ℤ) (b N : ℕ) (f : ℤ[X]) (hf : f.natDegree < N) (a : Fin b) :
    ∑ n : Fin N, binomShiftMatrix c b N a n * f.coeff n = (f.comp (Polynomial.X + Polynomial.C c)).coeff a := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) N hf,
    Polynomial.finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [binomShiftMatrix, Matrix.of_apply]
  ring

theorem nodeBinom_mul_multMatrix_apply (q : ℤ[X]) (b : ℕ) {e' e : ℕ}
    (hq : ∀ i : Fin e', (q * Polynomial.X ^ (i : ℕ)).natDegree < e) (j : Fin b) (v : Fin k) (i : Fin e') :
    (F.taylorCoeffMatrix2 b e * multMatrix q e' e) (j, v) i =
      ((q * Polynomial.X ^ (i : ℕ)).comp (Polynomial.X + Polynomial.C (F.node v))).coeff j := by
  rw [Matrix.mul_apply, ← sum_binomShift_mul_coeff2 (F.node v) b e _ (hq i) j]
  rfl

theorem natDegree_lowerNodePoly_mul_lt (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) (i : Fin e') :
    (lowerNodePoly F b m * Polynomial.X ^ (i : ℕ)).natDegree < e := by
  have h1 := natDegree_lowerNodePoly_add_lt F b he m i i.2
  have h2 : (lowerNodePoly F b m * Polynomial.X ^ (i : ℕ)).natDegree ≤ (lowerNodePoly F b m).natDegree + i := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_X_pow]
  omega

theorem lowerNodePoly_comp_shift (b : ℕ) (m : Fin k) :
    (lowerNodePoly F b m).comp (Polynomial.X + Polynomial.C (F.node m)) = lowerNodeFactor F b m := by
  unfold lowerNodePoly lowerNodeFactor
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.C_sub]
  ring

theorem coeff_comp_shift_mul_pow (c : ℤ) (D P : ℤ[X])
    (hDSubsetP : D.comp (Polynomial.X + Polynomial.C c) = P) (b i j : ℕ) (hj : j < b) :
    ((D * Polynomial.X ^ i).comp (Polynomial.X + Polynomial.C c)).coeff j =
      ∑ r ∈ Finset.range b, (P * Polynomial.X ^ r).coeff j * (((i.choose r : ℕ) : ℤ) * c ^ (i - r)) := by
  rw [Polynomial.mul_comp, hDSubsetP, Polynomial.X_pow_comp, mul_comm P, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.range (j + 1) ⊆ Finset.range b := fun x hx => by
    have := Finset.mem_range.1 hx
    exact Finset.mem_range.2 (by omega)
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.1 hr
    rw [Polynomial.coeff_X_add_C_pow, Polynomial.coeff_mul_X_pow', if_pos (by omega)]
    ring
  · intro r _ hr
    have hr' : ¬ r < j + 1 := fun h => hr (Finset.mem_range.2 h)
    rw [Polynomial.coeff_mul_X_pow', if_neg (by omega), zero_mul]

theorem low_mul_nodeBinom_mul_eq_zero (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) :
    low (Fin b) m * F.taylorCoeffMatrix2 b e * multMatrix (lowerNodePoly F b m) e' e = 0 := by
  rw [Matrix.mul_assoc]
  ext ⟨j, v⟩ i
  simp only [low, Matrix.diagonal_mul, Matrix.zero_apply]
  rw [nodeBinom_mul_multMatrix_apply F _ b (natDegree_lowerNodePoly_mul_lt F b he m) j v i]
  split_ifs with hWitness
  · rw [one_mul]
    have hRootPowDvd : (Polynomial.X - Polynomial.C (F.node v)) ^ b ∣ lowerNodePoly F b m :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hWitness⟩)
    have hX : (Polynomial.X : ℤ[X]) ^ b ∣
        (lowerNodePoly F b m * Polynomial.X ^ (i : ℕ)).comp (Polynomial.X + Polynomial.C (F.node v)) := by
      obtain ⟨s, hs⟩ := hRootPowDvd
      rw [hs, mul_assoc, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
      exact dvd_mul_right _ _
    exact (Polynomial.X_pow_dvd_iff.1 hX) j j.2
  · rw [zero_mul]

theorem coordSelect_mul_nodeBinom_eq (b : ℕ) {e' e : ℕ} (he : e' + k * b ≤ e) (m : Fin k) :
    coordSelect (Fin b) m * F.taylorCoeffMatrix2 b e * multMatrix (lowerNodePoly F b m) e' e =
      multMatrix (lowerNodeFactor F b m) b b * binomShiftMatrix (F.node m) b e' := by
  rw [Matrix.mul_assoc]
  ext j i
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [coordSelect, selectionMatrix, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [nodeBinom_mul_multMatrix_apply F _ b (natDegree_lowerNodePoly_mul_lt F b he m) j m i,
    coeff_comp_shift_mul_pow (F.node m) _ _ (lowerNodePoly_comp_shift F b m) b i j j.2, Finset.sum_range]
  rfl

end ZetaTheory.Probabilistic.LowerNodeFactorization
