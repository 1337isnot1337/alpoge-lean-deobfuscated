/- Reading edition
Defines coefficient bounds for polynomials under absolute values, proves product, power
and sum stability, and bounds the height of a root of a composed homogeneous binary form.
-/

import P.AdditionalResults.L.LayeredBinaryFormCoefficientSystems

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.T
open SupplementaryConditions.K
open ArithmeticBackground (Qbar)
open MvPolynomial hiding funext
open Matrix hiding map
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (CoordSpace K N)}

section
variable {v : AbsoluteValue L ℝ} {w B B' : ℝ} {n : ℕ} {p q : Polynomial L}
def IsPlaneNorm (v : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) (p : Polynomial L) : Prop := ∀ i ≤ n, v (p.coeff i) ≤ B
theorem IsPlaneNorm.normBound_nonneg (a : IsPlaneNorm v n B p) : 0 ≤ B := (v.nonneg _).trans (a 0 n.zero_le)
theorem IsPlaneNorm.mul (h : IsAdmissibleExtension v w) (a : IsPlaneNorm v n B p) (b : IsPlaneNorm v n B' q) : IsPlaneNorm v n (w ^ n * (B * B')) (p * q) := fun i c => by
  rw [Polynomial.coeff_mul]
  refine h.2 _ _ _ _ _ (mul_nonneg a.normBound_nonneg b.normBound_nonneg) ((Finset.Nat.card_antidiagonal i).trans_le
    (c.trans_lt Nat.lt_two_pow_self)) fun x y => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 y
  exact (map_mul v _ _).trans_le (mul_le_mul (a _ (by omega)) (b _ (by omega)) (v.nonneg _) a.normBound_nonneg)
theorem IsPlaneNorm.X_pow3 (k : ℕ) : IsPlaneNorm v n 1 (Polynomial.X ^ k) := fun i _ => by
  rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
theorem IsPlaneNorm.pow (h : IsAdmissibleExtension v w) (a : IsPlaneNorm v n B p) (k : ℕ) : IsPlaneNorm v n ((w ^ n * B) ^ k) (p ^ k) := by
  induction k with
  | zero => simpa using IsPlaneNorm.X_pow3 (v := v) (n := n) 0
  | succ k ih => rw [pow_succ', pow_succ', mul_assoc]; exact a.mul h ih
theorem IsPlaneNorm.sum2 (h : IsAdmissibleExtension v w) {ι : Type} [Fintype ι] {c : ι → L} {f : ι → Polynomial L} {j : ℕ} (d : Fintype.card ι ≤ j)
    (hBNonneg27 : 0 ≤ B) (hBOne : 0 ≤ B') (a : ∀ x, v (c x) ≤ B) (b : ∀ x, IsPlaneNorm v n B' (f x)) : IsPlaneNorm v n (w ^ j * (B * B')) (∑ x, c x • f x) :=
  fun i e => by
    rw [Polynomial.finsetSum_coeff]
    exact h.2 _ _ _ _ _ (mul_nonneg hBNonneg27 hBOne) (d.trans Nat.lt_two_pow_self.le) fun x _ =>
      ((congrArg v (Polynomial.coeff_smul _ _ _)).trans (map_mul v _ _)).trans_le
        (mul_le_mul (a x) (b x i e) (v.nonneg _) hBNonneg27)
theorem IsPlaneNorm.exists_root_of_pow_eq (h : IsAdmissibleExtension v w) (a : IsPlaneNorm v n B p) (d : p.natDegree ≤ n) {u : L} (z : p.eval u = 0) (i) :
    v ((p.leadingCoeff • ![u, 1]) i) ≤ w ^ n * B := by
  have l := (a _ d).trans (le_mul_of_one_le_left a.normBound_nonneg (one_le_pow₀ (n := n) h.1))
  fin_cases i
  swap
  · simpa using l
  change v (_ * u) ≤ _
  rcases le_or_gt (v u) 1 with c | c
  · exact (map_mul v _ _).trans_le ((mul_le_of_le_one_right (v.nonneg _) c).trans l)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at z
  refine le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans c) p.natDegree)
  rw [← map_pow, ← map_mul, mul_right_comm, Polynomial.leadingCoeff, ← z, neg_mul, v.map_neg, Finset.sum_mul, mul_assoc]
  refine h.2 _ _ _ _ _ (mul_nonneg a.normBound_nonneg (v.nonneg _)) ((Finset.card_range _).trans_le (d.trans Nat.lt_two_pow_self.le))
    fun i e => ?_
  have := Finset.mem_range.1 e
  rw [mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul (a _ (by omega)) (pow_le_pow_right₀ c.le this) (by positivity) a.normBound_nonneg
end
def auxiliaryDegree2 (k m : ℕ) : ℕ := 3 * (m * k) + (k + 1) ^ 3 + (m * k + (m + 1) ^ 2) * k
theorem height_root_le_of_composition {q : ProjPolynomial Qbar 2} (h : q.IsHomogeneous k) (c : LayeredIndex m → Qbar) (n : bind₁ (combinedForm c) q ≠ 0) {t : CoordSpace Qbar 1}
    (z : eval t (bind₁ (combinedForm c) q) = 0) : absLogHeight2 t ≤ auxiliaryDegree2 k m + (absLogHeight2 (fun α : q.support => q.coeff α) + k * absLogHeight2 c) := by
  obtain ⟨L, _, _, j, x, y, hx, hy⟩ := SupplementaryConditions.X.exists_common_numberField (fun α : q.support => q.coeff α) (Sum.elim c t)
  obtain rfl : c = j ∘ y ∘ .inl := funext fun i => congrFun hy (.inl i)
  obtain rfl : t = j ∘ y ∘ .inr := funext fun i => congrFun hy (.inr i)
  generalize y ∘ .inl = c at n z ⊢
  generalize y ∘ .inr = t at z ⊢
  have d : ∀ α : q.support, α.1 0 + α.1 1 + α.1 2 = k := fun α => by
    rw [← Fin.sum_univ_three, ← Finsupp.degree_eq_sum]
    exact by_contra fun w => mem_support_iff.1 α.2 (h.coeff_eq_zero w)
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ α : q.support, x α • (combinedForm c 0 ^ α.1 0 * combinedForm c 1 ^ α.1 1 * combinedForm c 2 ^ α.1 2) := ⟨_, rfl⟩
  have e : bind₁ (combinedForm (j ∘ c)) q = map j G := by
    conv_lhs => rw [q.as_sum, ← Finset.sum_coe_sort]
    rw [hG, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_three, congrFun hx α]
    simp [smul_eq_C_mul, map_layeredForm]
  have u : G.IsHomogeneous (m * k) := hG ▸ IsHomogeneous.sum _ _ _ fun α _ => (homogeneousSubmodule _ L _).smul_mem _ (by
    rw [← d α, mul_add, mul_add]; exact (((layeredForm_isHomogeneous c 0).pow _).mul ((layeredForm_isHomogeneous c 1).pow _)).mul ((layeredForm_isHomogeneous c 2).pow _))
  rw [e, eval_map_comp2, map_eq_zero] at z
  rw [e, map_ne_zero_iff _ (map_injective j j.injective), ← Polynomial.homogenize_eq_of_isHomogeneous u rfl] at n
  rw [hx, SupplementaryConditions.X.absHeight_of_numberField, SupplementaryConditions.X.absHeight_of_numberField, SupplementaryConditions.X.absHeight_of_numberField]
  change logHouse t ≤ _ + (logHouse x + _ * logHouse c)
  rw [← logHouse_pow]
  refine le_trans ?_ (add_le_add_right (logHouse_mul_le2 x (c ^ k)) _)
  obtain t1 | t1 := eq_or_ne (t 1) 0
  · obtain t0 | t0 := eq_or_ne (t 0) 0
    · exact (logHouse_le_of_signed_entries (by simp [t0, t1])).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    refine le_trans (logHouse_le_of_signed_entries (x := t 0 • (0 : Unit → L) ^ 0) (by simp [t1])) ?_
    rw [logHouse_smul _ t0, logHouse_pow, Nat.cast_zero, zero_mul]
    exact add_nonneg (Nat.cast_nonneg _) (logHouse_nonneg2 _)
  have tt : t = t 1 • ![t 0 / t 1, 1] := funext (Fin.forall_fin_two.2 ⟨(mul_div_cancel₀ _ t1).symm, (mul_one _).symm⟩)
  rw [tt, eval_smul_of_isHomogeneous2 u, mul_eq_zero, or_iff_right (pow_ne_zero _ t1)] at z
  have p0 : aeval ![Polynomial.X, 1] G ≠ 0 := fun w => n (by rw [w, Polynomial.homogenize_zero])
  have key : ∀ v w, IsAdmissibleExtension v w → ∀ i, v (((aeval ![Polynomial.X, 1] G).leadingCoeff • ![t 0 / t 1, 1]) i) ≤
      w ^ auxiliaryDegree2 k m * ⨆ a : _ × _, v (x a.1 * (c ^ k) a.2) := fun v w a i => by
    have hA1 := a.1
    have : Nonempty q.support := not_isEmpty_iff.1 fun _ => p0 (by rw [hG, Fintype.sum_empty, map_zero])
    obtain ⟨α, hα⟩ := Finite.exists_max fun α => v (x α)
    obtain ⟨β, hβ⟩ := Finite.exists_max fun β => v (c β)
    have b : ∀ i, IsPlaneNorm v (m * k) (w ^ (m + 1) ^ 2 * (v (c β) * 1)) (aeval ![Polynomial.X, 1] (combinedForm c i)) := fun i => by
      simp only [combinedForm, map_sum, map_smul]
      refine IsPlaneNorm.sum2 a (by simp) (v.nonneg _) zero_le_one (fun _ => hβ _) fun μ => ?_
      unfold combinedGeneratorSystem
      split_ifs
      · simpa using IsPlaneNorm.X_pow3 (v := v) (n := m * k) (μ 0)
      · exact fun _ _ => by simp
    refine (IsPlaneNorm.exists_root_of_pow_eq a (n := m * k) (B := w ^ (k + 1) ^ 3 * (v (x α) * (w ^ (m * k) * w ^ (m * k) *
      (w ^ (m * k) * (w ^ (m + 1) ^ 2 * (v (c β) * 1))) ^ k))) ?_ (by
        simpa using aeval_natDegree_le G u.totalDegree_le ![Polynomial.X, 1] (n := 1) (by simp [Fin.forall_fin_two]))
      (by rw [← z, ← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
          exact congrArg (aeval · G) (funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩))) i).trans
      (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (Finite.le_ciSup _ (α, β)) (by positivity)))
    · simp only [hG, map_sum, map_smul, map_mul, map_pow]
      refine IsPlaneNorm.sum2 a (by
        simpa using Fintype.card_le_of_injective (fun (α : q.support) i => (⟨α.1 i, by
          have := d α; fin_cases i <;> simp <;> omega⟩ : Fin (k + 1))) fun α β e => Subtype.ext (Finsupp.ext fun i =>
            congrArg Fin.val (congrFun e i))) (v.nonneg _) (by positivity) hα fun α => ?_
      convert (((b 0).pow a (α.1 0)).mul a ((b 1).pow a (α.1 1))).mul a ((b 2).pow a (α.1 2)) using 1
      generalize w ^ (m * k) = W
      rw [← d α]; ring
    · rw [map_mul, Pi.pow_apply, map_pow, auxiliaryDegree2]; ring
  have hLeadNe := Polynomial.leadingCoeff_ne_zero.2 p0
  rw [tt, logHouse_smul _ t1, ← logHouse_smul _ hLeadNe]
  classical
  simpa only [Fintype.sum_unique, Nat.cast_one, one_mul] using logHouse_le_of_place_bounds2 ((aeval ![Polynomial.X, 1] G).leadingCoeff • ![t 0 / t 1, 1])
    (fun (_ : Unit) (a : _ × _) => x a.1 * (c ^ k) a.2) (fun _ w => hLeadNe (by
      have := key .trivial 2 admissible_two 1
      simp only [show ∀ a : _ × _, x a.1 * (c ^ k) a.2 = 0 from congrFun w, map_zero, Real.iSup_const_zero, mul_zero] at this
      exact (mul_one _).symm.trans ((AbsoluteValue.nonpos_iff _).1 this)))
    (fun _ => 1) (auxiliaryDegree2 k m) fun v w a i => by simpa only [Fintype.prod_unique, pow_one] using key v w a i

end SupplementaryConditions.T
