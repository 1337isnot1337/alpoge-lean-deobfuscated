/- Reading edition
Expands integer polynomials in base the node product polynomial, builds Taylor tangent and
witness matrices, shows their product is block lower triangular with nonzero determinant,
and bounds their entries.
-/

module
public import P.Zeta.N.NodePolynomialJetCoordinateMaps
public import P.Zeta.C.CoefficientAbsSumBounds
public import P.Zeta.W.WeightedPolynomialHeight

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone

namespace NodeDegreeBounds

namespace NodeDigits

theorem div_by_monic_div_by_monic {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) (f : ℤ[X]) :
    f /ₘ p /ₘ q = f /ₘ (p * q) := by
  refine ((div_modByMonic_unique (f /ₘ p /ₘ q) (f %ₘ p + p * (f /ₘ p %ₘ q)) (Polynomial.Monic.mul hp hq) ⟨?_, ?_⟩).1).symm
  · have e1 := modByMonic_add_div f p
    have e2 := modByMonic_add_div (f /ₘ p) q
    linear_combination e1 + p * e2
  · have h1 : degree (f %ₘ p) < degree (p * q) :=
      (degree_modByMonic_lt f hp).trans_le (degree_le_mul_left p (Polynomial.Monic.ne_zero hq))
    have h2 : degree (p * (f /ₘ p %ₘ q)) < degree (p * q) := by
      rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_eq_bot.not.mpr (Polynomial.Monic.ne_zero hp)) (degree_modByMonic_lt _ hq)
    exact (degree_add_le _ _).trans_lt (max_lt h1 h2)

variable {k : ℕ} (node : Fin k → ℤ)

theorem node_product_monic : (nodePoly2 node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)

theorem node_cofactor_monic (v : Fin k) : (nodePolyExcept node v).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)

theorem node_product_nat_degree : (nodePoly2 node).natDegree = k := by
  unfold nodePoly2
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem node_cofactor_nat_degree (v : Fin k) : (nodePolyExcept node v).natDegree = k - 1 := by
  unfold nodePolyExcept
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (node w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

theorem digit_expansion_add_rem (f : ℤ[X]) (N : ℕ) :
    ∑ j ∈ Finset.range N, nodePolyDigit node f j * nodePoly2 node ^ j + nodePoly2 node ^ N * (f /ₘ nodePoly2 node ^ N) = f := by
  induction N with
  | zero => simp [divByMonic_one]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have e := modByMonic_add_div (f /ₘ nodePoly2 node ^ N) (nodePoly2 node)
    rw [div_by_monic_div_by_monic (Polynomial.Monic.pow (node_product_monic node) N) (node_product_monic node), ← pow_succ] at e
    have hd : nodePolyDigit node f N = (f /ₘ nodePoly2 node ^ N) %ₘ nodePoly2 node := rfl
    rw [← hd] at e
    linear_combination ih + nodePoly2 node ^ N * e

theorem sum_node_poly_digit_mul_pow_eq {f : ℤ[X]} (b : ℕ) (hf : f.natDegree < 2 * b * k) :
    ∑ j ∈ Finset.range (2 * b), nodePolyDigit node f j * nodePoly2 node ^ j = f := by
  have hm : (nodePoly2 node ^ (2 * b)).Monic := Polynomial.Monic.pow (node_product_monic node) _
  have h0 : f /ₘ nodePoly2 node ^ (2 * b) = 0 := by
    rw [divByMonic_eq_zero_iff hm]
    refine degree_lt_degree ?_
    rw [Polynomial.Monic.natDegree_pow (node_product_monic node), node_product_nat_degree]
    simpa [mul_comm, mul_assoc, mul_left_comm] using hf
  have := digit_expansion_add_rem node f (2 * b)
  rwa [h0, mul_zero, add_zero] at this

theorem digit_coeff_sum_eq (f : ℤ[X]) (j : ℕ) :
    ∑ i : Fin k, (nodePolyDigit node f j).coeff i • (Polynomial.X : ℤ[X]) ^ (i : ℕ) = nodePolyDigit node f j := by
  have hd : (nodePolyDigit node f j).degree < (k : ℕ) := by
    have := degree_modByMonic_lt (f /ₘ nodePoly2 node ^ j) (node_product_monic node)
    rwa [degree_eq_natDegree (Polynomial.Monic.ne_zero (node_product_monic node)), node_product_nat_degree] at this
  simp_rw [smul_X_eq_monomial]
  rw [sum_fin (fun i c => monomial i c) (fun i => monomial_zero_right i) hd]
  exact sum_monomial_eq _

theorem taylor_X_sub_C (a : ℤ) : taylor a (Polynomial.X - C a) = Polynomial.X := by
  rw [map_sub, taylor_X, taylor_C, add_sub_cancel_right]

theorem tangent_mul_vec_eq_taylor_coeff (b : ℕ) (c : Fin (2 * b) × Fin k → ℤ) (mv : Fin (2 * b) × Fin k) :
    (nodeJetMatrix node b *ᵥ c) mv = (taylor (node mv.2)
      (∑ row2 : Fin (2 * b) × Fin k, c row2 • ((Polynomial.X : ℤ[X]) ^ (row2.2 : ℕ) * nodePoly2 node ^ (row2.1 : ℕ)))).coeff mv.1 := by
  simp only [mulVec, dotProduct, nodeJetMatrix, Matrix.of_apply, map_sum, map_smul, finset_sum_coeff, coeff_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem chart_witness_sum_eq (b : ℕ) (mv : Fin (2 * b) × Fin k) :
    ∑ row2 : Fin (2 * b) × Fin k, interpolationDigitMatrix node b row2 mv • ((Polynomial.X : ℤ[X]) ^ (row2.2 : ℕ) * nodePoly2 node ^ (row2.1 : ℕ)) =
      (Polynomial.X - C (node mv.2)) ^ (mv.1 : ℕ) * nodePolyExcept node mv.2 ^ (2 * b) := by
  set g := (Polynomial.X - C (node mv.2)) ^ (mv.1 : ℕ) * nodePolyExcept node mv.2 ^ (2 * b) with hg
  have hDegreeLtTwoBK : g.natDegree < 2 * b * k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := mv.2.pos; omega⟩
    have hm := mv.1.isLt
    rw [hg, Polynomial.Monic.natDegree_mul (Polynomial.Monic.pow (monic_X_sub_C _) _)
      (Polynomial.Monic.pow (node_cofactor_monic node _) _), Polynomial.Monic.natDegree_pow (monic_X_sub_C _),
      natDegree_X_sub_C, Polynomial.Monic.natDegree_pow (node_cofactor_monic node _), node_cofactor_nat_degree, Nat.add_sub_cancel,
      mul_one]
    have e : 2 * b * (k' + 1) = 2 * b * k' + 2 * b := by ring
    rw [e]
    omega
  rw [Fintype.sum_prod_type]
  simp only [interpolationDigitMatrix, Matrix.of_apply]
  rw [← hg]
  calc ∑ j : Fin (2 * b), ∑ i : Fin k, (nodePolyDigit node g j).coeff i • ((Polynomial.X : ℤ[X]) ^ (i : ℕ) * nodePoly2 node ^ (j : ℕ))
      = ∑ j : Fin (2 * b), nodePolyDigit node g j * nodePoly2 node ^ (j : ℕ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [← smul_mul_assoc]
        rw [← Finset.sum_mul, digit_coeff_sum_eq]
    _ = g := by
        rw [Fin.sum_univ_eq_sum_range (fun j => nodePolyDigit node g j * nodePoly2 node ^ j)]
        exact sum_node_poly_digit_mul_pow_eq node b hDegreeLtTwoBK

theorem jet_mul_interp_eq_blockDiagonal (b : ℕ) :
    nodeJetMatrix node b * interpolationDigitMatrix node b = Matrix.of fun mv hMove2 : Fin (2 * b) × Fin k =>
      if mv.2 = hMove2.2 then
        multMatrix (Polynomial.taylor (node mv.2) (nodePolyExcept node mv.2 ^ (2 * b))) (2 * b) (2 * b) mv.1 hMove2.1
      else 0 := by
  ext mv hMove2
  have hcol : (nodeJetMatrix node b * interpolationDigitMatrix node b) mv hMove2 = (nodeJetMatrix node b *ᵥ fun row2 => interpolationDigitMatrix node b row2 hMove2) mv := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol, tangent_mul_vec_eq_taylor_coeff, chart_witness_sum_eq, Matrix.of_apply]
  split_ifs with hWitness
  · rw [← hWitness, taylor_mul, taylor_pow, taylor_X_sub_C, multMatrix, mul_comm]
  · have hmem : mv.2 ∈ Finset.univ.erase hMove2.2 := Finset.mem_erase.mpr ⟨hWitness, Finset.mem_univ _⟩
    have hsplit : nodePolyExcept node hMove2.2 = (Polynomial.X - C (node mv.2)) * ∏ w ∈ (Finset.univ.erase hMove2.2).erase mv.2,
        (Polynomial.X - C (node w)) := (Finset.mul_prod_erase _ (fun w => Polynomial.X - C (node w)) hmem).symm
    have hX : taylor (node mv.2) ((Polynomial.X - C (node hMove2.2)) ^ (hMove2.1 : ℕ) * nodePolyExcept node hMove2.2 ^ (2 * b)) =
        Polynomial.X ^ (2 * b) * (taylor (node mv.2) (Polynomial.X - C (node hMove2.2)) ^ (hMove2.1 : ℕ) *
          taylor (node mv.2) (∏ w ∈ (Finset.univ.erase hMove2.2).erase mv.2, (Polynomial.X - C (node w))) ^ (2 * b)) := by
      rw [hsplit, taylor_mul, taylor_pow, taylor_pow, taylor_mul, taylor_X_sub_C]
      ring
    rw [hX, coeff_X_pow_mul', if_neg (not_le.mpr mv.1.isLt)]

theorem mult_matrix_det2 (p : ℤ[X]) (n : ℕ) : (multMatrix p n n).det = p.coeff 0 ^ n := by
  rw [det_of_isLowerTriangular]
  · have hd : ∀ i : Fin n, multMatrix p n n i i = p.coeff 0 := fun i => by
      simp [multMatrix, coeff_mul_X_pow']
    simp [hd]
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    simp [multMatrix, coeff_mul_X_pow', not_le.mpr hij']

theorem nodePolyExcept_eval_ne_zero (hinj : Function.Injective node) (v : Fin k) : (nodePolyExcept node v).eval (node v) ≠ 0 := by
  unfold nodePolyExcept
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hw).1 (hinj h).symm

theorem tangent_mul_witness_det_ne_zero (hinj : Function.Injective node) (b : ℕ) :
    (nodeJetMatrix node b * interpolationDigitMatrix node b).det ≠ 0 := by
  have hProductBlockDiagonal : nodeJetMatrix node b * interpolationDigitMatrix node b = blockDiagonal fun v =>
      multMatrix (taylor (node v) (nodePolyExcept node v ^ (2 * b))) (2 * b) (2 * b) := by
    rw [jet_mul_interp_eq_blockDiagonal]
    ext mv hMove2
    simp [blockDiagonal_apply]
  rw [hProductBlockDiagonal, det_blockDiagonal, Finset.prod_ne_zero_iff]
  intro v _
  rw [mult_matrix_det2, taylor_coeff_zero, eval_pow]
  exact pow_ne_zero _ (pow_ne_zero _ (nodePolyExcept_eval_ne_zero node hinj v))

end NodeDigits

open NodeDigits

variable {k : ℕ} (node : Fin k → ℤ)

theorem tangent_entries_bounded {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ) (x y : Fin (2 * b) × Fin k) :
    |nodeJetMatrix node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) :=
  CoeffSumBounds.abs_tangent_entry_le node hH hn b x y

theorem witness_entries_bounded {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ) (x y : Fin (2 * b) × Fin k) :
    |interpolationDigitMatrix node b x y| ≤ (4 * H : ℤ) ^ (20 * k * b) :=
  WeightedHeight.abs_chartWitness_entry_le node hH hn b x y

theorem tangent_mul_witness_block_diag (b : ℕ) :
    nodeJetMatrix node b * interpolationDigitMatrix node b = Matrix.of fun mv hMove2 : Fin (2 * b) × Fin k =>
      if mv.2 = hMove2.2 then
        multMatrix (Polynomial.taylor (node mv.2) (nodePolyExcept node mv.2 ^ (2 * b))) (2 * b) (2 * b) mv.1 hMove2.1
      else 0 :=
  jet_mul_interp_eq_blockDiagonal node b

theorem tangent_mul_vec_injective (hinj : Function.Injective node) (b : ℕ) : Function.Injective (nodeJetMatrix node b).mulVec := by
  refine Matrix.mulVec_injective_of_det_ne_zero fun h => tangent_mul_witness_det_ne_zero node hinj b ?_
  rw [det_mul, h, zero_mul]

theorem witness_mul_vec_injective (hinj : Function.Injective node) (b : ℕ) : Function.Injective (interpolationDigitMatrix node b).mulVec := by
  refine Matrix.mulVec_injective_of_det_ne_zero fun h => tangent_mul_witness_det_ne_zero node hinj b ?_
  rw [det_mul, h, mul_zero]

end NodeDegreeBounds

end ZetaTheory.Probabilistic
