/- Reading edition
Develops the truncated sum of absolute coefficients, multiplicative bound predicates
closed under products and powers, and uses them to bound tangent coordinate entries by a
power of 4H.
-/

module
public import P.Zeta.N.NodePolynomialJetCoordinateMaps

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.NodeDegreeBounds.CoeffSumBounds

open ZetaTheory.Probabilistic.NodeDegreeBounds Polynomial

def partialCoeffAbsSum (N : ℕ) (f : ℤ[X]) : ℤ := ∑ n ∈ Finset.range N, |f.coeff n|

theorem coeffAbsSum_nonneg3 (N : ℕ) (f : ℤ[X]) : 0 ≤ partialCoeffAbsSum N f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem partial_coeff_abs_sum_add_le (N : ℕ) (f g : ℤ[X]) : partialCoeffAbsSum N (f + g) ≤ partialCoeffAbsSum N f + partialCoeffAbsSum N g := by
  unfold partialCoeffAbsSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact abs_add_le _ _

theorem coeffAbsSum_C_mul (N : ℕ) (a : ℤ) (f : ℤ[X]) : partialCoeffAbsSum N (C a * f) = |a| * partialCoeffAbsSum N f := by
  unfold partialCoeffAbsSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [coeff_C_mul, abs_mul]

theorem coeffAbsSum_X_mul_le (N : ℕ) (f : ℤ[X]) : partialCoeffAbsSum N (X * f) ≤ partialCoeffAbsSum N f := by
  unfold partialCoeffAbsSum
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', coeff_X_mul_zero, abs_zero, add_zero, Finset.sum_range_succ]
    simp_rw [coeff_X_mul]
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem coeffAbsSum_one_le (N : ℕ) : partialCoeffAbsSum N 1 ≤ 1 := by
  unfold partialCoeffAbsSum
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp [coeff_one]

def mulBounded (N : ℕ) (p : ℤ[X]) (c : ℤ) : Prop :=
  ∀ f : ℤ[X], partialCoeffAbsSum N (p * f) ≤ c * partialCoeffAbsSum N f

theorem mulBounded_one (N : ℕ) : mulBounded N 1 1 := fun f => by rw [one_mul, one_mul]

theorem mulBounded.mul {N : ℕ} {p q : ℤ[X]} {c d : ℤ} (hp : mulBounded N p c) (hq : mulBounded N q d)
    (hc : 0 ≤ c) : mulBounded N (p * q) (c * d) := fun f => by
  rw [mul_assoc, mul_assoc]
  exact (hp _).trans (mul_le_mul_of_nonneg_left (hq f) hc)

theorem mulBounded.mono {N : ℕ} {p : ℤ[X]} {c c' : ℤ} (hp : mulBounded N p c) (h : c ≤ c') :
    mulBounded N p c' := fun f =>
  (hp f).trans (mul_le_mul_of_nonneg_right h (coeffAbsSum_nonneg3 N f))

theorem mulBounded.pow {N : ℕ} {p : ℤ[X]} {c : ℤ} (hp : mulBounded N p c) (hc : 0 ≤ c) (e : ℕ) :
    mulBounded N (p ^ e) (c ^ e) := by
  induction e with
  | zero => simpa using mulBounded_one N
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hp (pow_nonneg hc e)

theorem mulBounded.abelianProd {N : ℕ} {ι : Type*} (s : Finset ι) (p : ι → ℤ[X]) (c : ι → ℤ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hp : ∀ i ∈ s, mulBounded N (p i) (c i)) :
    mulBounded N (∏ i ∈ s, p i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mulBounded_one N
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
        (fun i hi => hp i (Finset.mem_insert_of_mem hi)))
      (hc a (Finset.mem_insert_self a s))

theorem mulBounded_X_add_C (N : ℕ) (a : ℤ) : mulBounded N (X + C a) (1 + |a|) := fun f => by
  rw [add_mul, add_mul, one_mul, ← coeffAbsSum_C_mul]
  exact (partial_coeff_abs_sum_add_le N _ _).trans (add_le_add (coeffAbsSum_X_mul_le N f) le_rfl)

variable {k : ℕ} (node : Fin k → ℤ)

theorem taylor_nodePoly_eq_prod (r : ℤ) : taylor r (nodePoly2 node) = ∏ w, (X + C (r - node w)) := by
  rw [taylor_apply, nodePoly2, prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

theorem abs_tangent_entry_le {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ)
    (x y : Fin (2 * b) × Fin k) : |nodeJetMatrix node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) := by
  have hOneLeH : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have hTwoHNonneg : (0 : ℤ) ≤ 2 * H + 1 := by linarith
  have hShiftBound : ∀ (N : ℕ) (a : ℤ), |a| ≤ 2 * H → mulBounded N (X + C a) (2 * H + 1) :=
    fun N a ha => (mulBounded_X_add_C N a).mono (by linarith)
  obtain ⟨⟨m, hm⟩, v⟩ := x
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := y
  have hnAbs := abs_le.1 (hn v)
  have hf : ∀ w ∈ (Finset.univ : Finset (Fin k)),
      mulBounded (m + 1) (X + C (node v - node w)) (2 * H + 1) := by
    intro w _
    apply hShiftBound
    have hw := abs_le.1 (hn w)
    rw [abs_le]
    constructor <;> linarith
  have hP := mulBounded.abelianProd (N := m + 1) Finset.univ (fun w => X + C (node v - node w))
    (fun _ => (2 * H + 1 : ℤ)) (fun _ _ => hTwoHNonneg) hf
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hP
  have hB : mulBounded (m + 1) (taylor (node v) (X ^ i * nodePoly2 node ^ j))
      ((2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j) := by
    rw [taylor_mul, taylor_X_pow, taylor_pow, taylor_nodePoly_eq_prod]
    exact ((hShiftBound _ _ (by rw [abs_le]; constructor <;> linarith)).pow hTwoHNonneg i).mul
      (hP.pow (pow_nonneg hTwoHNonneg k) j) (pow_nonneg hTwoHNonneg i)
  have hc : (0 : ℤ) ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j := by positivity
  have hcoeff : |(taylor (node v) (X ^ i * nodePoly2 node ^ j)).coeff m|
      ≤ partialCoeffAbsSum (m + 1) (taylor (node v) (X ^ i * nodePoly2 node ^ j)) :=
    Finset.single_le_sum (f := fun n => |(taylor (node v) (X ^ i * nodePoly2 node ^ j)).coeff n|)
      (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ m)
  have h1 := hB 1
  rw [mul_one] at h1
  have hidx : i + k * j ≤ 6 * k * b := by
    have h := Nat.mul_le_mul_left k (show j + 1 ≤ 2 * b by omega)
    nlinarith
  calc |nodeJetMatrix node b (⟨m, hm⟩, v) (⟨j, hj⟩, ⟨i, hi⟩)|
      = |(taylor (node v) (X ^ i * nodePoly2 node ^ j)).coeff m| := rfl
    _ ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j :=
      hcoeff.trans (h1.trans (mul_le_of_le_one_right hc (coeffAbsSum_one_le _)))
    _ = (2 * H + 1) ^ (i + k * j) := by rw [pow_add, pow_mul]
    _ ≤ (4 * H : ℤ) ^ (i + k * j) := pow_le_pow_left₀ hTwoHNonneg (by linarith) _
    _ ≤ (4 * H : ℤ) ^ (6 * k * b) := pow_le_pow_right₀ (by linarith) hidx

end ZetaTheory.Probabilistic.NodeDegreeBounds.CoeffSumBounds
