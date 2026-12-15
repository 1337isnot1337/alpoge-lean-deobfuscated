/- Reading edition
Expands quadratic heights of integer combinations and combines product estimates,
independence and a height lower bound with constant 1/d to obtain a parameterized lattice
bound.
-/

module

public import P.Consequences.E.ExplicitArithmeticCorollaryStatements

@[expose] public section

namespace ArithmeticResults

open StatementData Real

section Pairing

variable {G : Type*} [AddCommGroup G] {h : G → ℝ}

private lemma quad_zero
    (growthLabelVertex : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) : h 0 = 0 := by
  have := growthLabelVertex 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma quad_three_add
    (growthLabelVertex : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) (x y z : G) :
    h (x + y + z) = h (x + y) + h (y + z) + h (x + z) - h x - h y - h z := by
  have p2 := growthLabelVertex (x + y) z
  have hStep16 := growthLabelVertex (x + z) y
  have hSucc := growthLabelVertex x (y - z)
  have hAux12 := growthLabelVertex y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at hStep16
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at hSucc
  linarith

private lemma quad_linear_in_combination
    (growthLabelVertex : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) (z : G) :
    h ((∑ i, v i • P i) + z) - h (∑ i, v i • P i) - h z =
      ∑ i, (v i : ℝ) * (h (P i + z) - h (P i) - h z) := by
  let φ : G →+ ℝ := AddMonoidHom.mk' (fun x => h (x + z) - h x - h z) fun x y => by
    have := quad_three_add growthLabelVertex x y z
    linarith
  have := map_sum φ (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at this
  exact this

private lemma quad_sum_expand
    (growthLabelVertex : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) :
    h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) := by
  have h0 := quad_zero growthLabelVertex
  have hSBasic := growthLabelVertex (∑ i, v i • P i) (∑ i, v i • P i)
  rw [sub_self, h0] at hSBasic
  have e1 := quad_linear_in_combination growthLabelVertex v P (∑ i, v i • P i)
  have e2 : ∀ i, h (P i + ∑ i, v i • P i) - h (P i) - h (∑ i, v i • P i) =
      ∑ j, (v j : ℝ) * (h (P j + P i) - h (P j) - h (P i)) := by
    intro i
    have := quad_linear_in_combination growthLabelVertex v P (P i)
    rw [add_comm (P i)]
    linarith
  have hQuadraticForm : 2 * h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ) := by
    rw [show 2 * h (∑ i, v i • P i) = h ((∑ i, v i • P i) + ∑ i, v i • P i) -
      h (∑ i, v i • P i) - h (∑ i, v i • P i) by linarith, e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (P j) (P i)]
    ring
  have hHalf2 : ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) =
      (∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hHalf2]
  linarith

end Pairing

private lemma mul_pow_le_prod {k : ℕ} (a : Fin k → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ l, μ ≤ a l) (l : Fin k) : a l * μ ^ (k - 1) ≤ ∏ m, a m := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ l)]
  have hcard : (Finset.univ.erase l).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.trans (ha l))
  rw [← hcard, ← Finset.prod_const]
  gcongr with m hm
  all_goals first | exact hμ | exact ha _

private lemma not_torsion_of_linearIndependent {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (hWitness : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro ht
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have hsum : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, natCast_zsmul]
    exact hnx
  have hZeroTerm := Fintype.linearIndependent_iff.mp hP _ hsum
  refine hWitness (funext fun i => ?_)
  rcases mul_eq_zero.mp (hZeroTerm i) with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h

private lemma one_le_two_mul_log_two : (1 : ℝ) ≤ 2 * log 2 := by
  have := Real.log_two_gt_d9
  linarith

theorem lattice_bound_of_inv_height_bound : RegulatorBasisBoundFromHeightInputs := by
  intro d s hImported growthLabelVertex hLattice5 hHermitian k
  obtain ⟨hc, hl⟩ := hLattice5
  set c : ℝ := 1 / (d : ℝ) with hcEq
  have hd : (0 : ℝ) < d := by
    rcases (d.cast_nonneg : (0 : ℝ) ≤ d).lt_or_eq with h | h
    · exact h
    · rw [hcEq, ← h, div_zero] at hc
      exact absurd hc (lt_irrefl 0)
  have hcd : c * d = 1 := by rw [hcEq]; field_simp
  have hμ₀ : 0 < c * log 2 := mul_pos hc (log_pos one_lt_two)
  intro W hΔ hMin2 P hP
  obtain ⟨A₀, B₀, e, hdisc, hReductionBound, -, hHeightBound4⟩ := hImported W hΔ hMin2
  have hParallelogram : ∀ x y,
      canonicalHeight5 (W.baseChange ℚ) (x + y) + canonicalHeight5 (W.baseChange ℚ) (x - y) =
      2 * canonicalHeight5 (W.baseChange ℚ) x + 2 * canonicalHeight5 (W.baseChange ℚ) y := by
    intro x y
    simp only [hHeightBound4, map_add, map_sub]
    exact growthLabelVertex A₀ B₀ hdisc (e x) (e y)
  have hsize : log 2 ≤ shortCurveHeight A₀ B₀ := by
    unfold shortCurveHeight
    exact log_le_log two_pos (le_max_right _ _)
  have hμ : c * log 2 ≤ c * shortCurveHeight A₀ B₀ := mul_le_mul_of_nonneg_left hsize hc.le
  have hHeightLower2 : ∀ v : Fin k → ℤ, v ≠ 0 →
      c * shortCurveHeight A₀ B₀ ≤ canonicalHeight5 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v hWitness
    rw [hHeightBound4]
    refine hl A₀ B₀ hdisc hReductionBound _ fun ht => not_torsion_of_linearIndependent hP hWitness ?_
    have ht' : IsOfFinAddOrder (e (∑ i, v i • P i)) := ht
    exact (Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective).mp ht'
  let mulSpec : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    (canonicalHeight5 (W.baseChange ℚ) (P i + P j) - canonicalHeight5 (W.baseChange ℚ) (P i) -
      canonicalHeight5 (W.baseChange ℚ) (P j)) / 2
  have hEvalEq6 : ∀ v : Fin k → ℤ, ∑ i, ∑ j, mulSpec i j * (v i : ℝ) * (v j : ℝ) =
      canonicalHeight5 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v
    rw [quad_sum_expand hParallelogram v P]
    rfl
  have hsymm : mulSpec.IsSymm := by
    ext i j
    simp only [mulSpec, Matrix.transpose_apply, Matrix.of_apply, add_comm (P i) (P j)]
    ring
  obtain ⟨U, hU⟩ := hHermitian k mulSpec (c * shortCurveHeight A₀ B₀) hsymm (hμ₀.trans_le hμ)
    fun v hWitness => (hHeightLower2 v hWitness).trans_eq (hEvalEq6 v).symm
  let Q : Fin k → (W.baseChange ℚ).toAffine.Point := fun l =>
    ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have hAction4 : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have hz : ∀ i, (U : Matrix (Fin k) (Fin k) ℤ) l i = 0 := fun i => congrFun hl i
    have h1 : ((U : Matrix (Fin k) (Fin k) ℤ) *
        ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)) l l = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hz] at h1
  have hQ : ∀ l, c * shortCurveHeight A₀ B₀ ≤ canonicalHeight5 (W.baseChange ℚ) (Q l) :=
    fun l => hHeightLower2 _ (hAction4 l)
  have hProdBound : ∀ l, canonicalHeight5 (W.baseChange ℚ) (Q l) * (c * shortCurveHeight A₀ B₀) ^ (k - 1) ≤
      (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * mulSpec.det := by
    intro l
    refine (mul_pow_le_prod (fun m => canonicalHeight5 (W.baseChange ℚ) (Q m))
      (hμ₀.trans_le hμ).le hQ l).trans ?_
    exact (Finset.prod_congr rfl fun m _ => (hEvalEq6 _).symm).trans_le hU
  have hInvSmul : ∀ i,
      P i = ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l • Q l := by
    intro i
    have hinv : ∀ m, ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l *
        (U : Matrix (Fin k) (Fin k) ℤ) l m = if i = m then 1 else 0 := by
      intro m
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    simp only [Q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hinv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨Q, le_antisymm ?_ ?_, fun l => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hInvSmul i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hreg : heightPairingDet2 (W.baseChange ℚ) P = mulSpec.det := rfl
    have hhNonneg2 : 0 ≤ canonicalHeight5 (W.baseChange ℚ) (Q l) := (hμ₀.trans_le hμ).le.trans (hQ l)
    have hStep17 : canonicalHeight5 (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * mulSpec.det :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ₀.le hμ _) hhNonneg2).trans (hProdBound l)
    have hDetAux4 : 0 ≤ mulSpec.det := by
      have hFourthPower : (0 : ℝ) < (4 / 3 : ℝ) ^ (k * (k - 1) / 2) := by positivity
      have := (mul_nonneg hhNonneg2 (pow_pos hμ₀ (k - 1)).le).trans hStep17
      exact nonneg_of_mul_nonneg_right (by linarith) hFourthPower
    have hPowBound8 : (4 / 3 : ℝ) ^ (k * (k - 1) / 2) ≤ 2 ^ (k * (k - 1) / 2) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hBase4 : (1 : ℝ) ≤ (c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1) := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      have : c * log 2 * (2 * d) = 2 * log 2 := by
        calc c * log 2 * (2 * d) = (c * d) * (2 * log 2) := by ring
          _ = 2 * log 2 := by rw [hcd, one_mul]
      rw [this]
      exact one_le_two_mul_log_two
    rw [hreg]
    simp only [regulatorBasisHeightConstant]
    push_cast
    calc canonicalHeight5 (W.baseChange ℚ) (Q l)
        ≤ canonicalHeight5 (W.baseChange ℚ) (Q l) * ((c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1)) :=
          le_mul_of_one_le_right hhNonneg2 hBase4
      _ = canonicalHeight5 (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1) := by
          ring
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * mulSpec.det * (2 * d) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hStep17 (by positivity)
      _ ≤ 2 ^ (k * (k - 1) / 2) * mulSpec.det * (2 * d) ^ (k - 1) := by
          gcongr
      _ = 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1) * mulSpec.det := by ring

end ArithmeticResults
