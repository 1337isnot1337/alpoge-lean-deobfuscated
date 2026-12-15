import RationalAbc.LocalEstimate.SourceBudget
import RationalAbc.LocalEstimate.BoxNodes

/-!
# The source estimate on the interpolation tuple

Project 11, P.M87778:14–25, P.M29632:67–100,151–164 and P.M40186:78–99.
The raw comparison tests all tuples coupled up to J^(−1/3), outside
at most J⁵ primes. We need only the smaller tolerance 100 J^(−1/2).
The label mass bound turns the raw distance error into λ/Q⁶⁰.

First narrow these budgets. Then transport tests by the inverse
of a frame permutation, preserving the same exceptional set. We
assume that source has the same degree as the initial object y and
satisfies the distance identity. Both raw estimates concern y.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.Preliminary.Selection
open IntegerFrame ResidueSampling

variable {A : ArithmeticData} {n b C Q : ℕ} {S : SizeWitness A n} {J t : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → A.Ω → ℤ}
  {a : σ × Fin n → ℝ≥0} {y source : A.Global}

private theorem source_error {q s : ℝ} (hq : 100 ≤ q) (power : q ^ 200 ≤ t)
    (lo : 0 ≤ s) (hi : s ≤ q ^ 28) :
    4 * s / t ^ 3 + (1 + s) / t ^ 4 ≤ 1 / q ^ 60 := by
  have qp : 0 < q := by linarith
  have one : 1 ≤ q := by linarith
  have ht : 1 ≤ t := (one_le_pow₀ one).trans power
  have first : 4 * s / t ^ 3 ≤ 4 * s / t :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (le_self_pow₀ ht (by decide))
  have next : (1 + s) / t ^ 4 ≤ (1 + s) / t :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (le_self_pow₀ ht (by decide))
  refine (add_le_add first next).trans ?_
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (4 * s + (1 + s)) * q ^ 60 ≤ 6 * q ^ 28 * q ^ 60 := by
        gcongr
        linarith only [hi, one_le_pow₀ (n := 28) one]
    _ = 6 * q ^ 88 := by ring
    _ ≤ q * q ^ 88 := by gcongr; linarith
    _ ≤ t := by rw [← pow_succ']; exact (pow_le_pow_right₀ one (by decide)).trans power

private theorem source_tolerance (pre : Preconditions S b C J t Q) :
    100 * tolerance J ≤ J ^ (-1 / 3 : ℝ) := by
  have q : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have ht : 100 ≤ t := q.trans
    ((le_self_pow₀ (by linarith : (1 : ℝ) ≤ Q) (by decide : 200 ≠ 0)).trans pre.power)
  have jp : 0 < J := by linarith [pre.scale.J_large]
  have root : (J ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = J := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul jp.le]
    norm_num
  have high : t ≤ J ^ (1 / 6 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
    rw [root]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ t) (by omega)).trans pre.scale.short_power_le
  have split : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_add jp]; norm_num
  rw [split]
  exact mul_le_mul_of_nonneg_right (ht.trans high) (Real.rpow_nonneg jp.le _)

theorem CloseOn.source_comparison (pre : Preconditions S b C J t Q)
    (mass : ∑ x, (a x : ℝ) ≤ (Q : ℝ) ^ 28)
    (raw : CloseOn S Z a y (S.lam * (4 * (∑ x, (a x : ℝ)) / t ^ 3 +
      (1 + ∑ x, (a x : ℝ)) / t ^ 4)) (J ^ (-1 / 3 : ℝ)) (J ^ 5)) :
    CloseOn S Z a y ((S.lam : ℝ) / (Q : ℝ) ^ 60) (100 * tolerance J) (J ^ 6) := by
  have err := source_error (by exact_mod_cast pre.large : (100 : ℝ) ≤ Q)
    pre.power (Finset.sum_nonneg fun i _ => (a i).2) mass
  obtain ⟨bad, count, good⟩ := raw
  refine ⟨bad, count.trans (pow_le_pow_right₀ (by linarith [pre.scale.J_large]) (by decide)),
    fun P hP outside E test => ?_⟩
  refine (good P hP outside E ⟨test.1, test.2.trans (source_tolerance pre)⟩).trans ?_
  exact (mul_le_mul_of_nonneg_left err S.lam.2).trans_eq (mul_one_div _ _)

/-- Pass to the frame Z ∘ r at the same time as moving y to source.
A test on this frame becomes a test on Z after precomposition by r⁻¹. -/
theorem source_on_frame (pre : Preconditions S b C J t Q)
    (z : σ → ℝ) (hz : ∀ i, z i ∈ S.sizes) (mass : ∑ x, (a x : ℝ) ≤ (Q : ℝ) ^ 28)
    (degree : A.degree y ≤ (1 + 3 / √t) * weightedReference S z a +
      (S.lam : ℝ) ^ 2 * J / t ^ 13)
    (raw : CloseOn S Z a y (S.lam * (4 * (∑ x, (a x : ℝ)) / t ^ 3 +
      (1 + ∑ x, (a x : ℝ)) / t ^ 4)) (J ^ (-1 / 3 : ℝ)) (J ^ 5))
    (h : fromArithmetic A = Coordinates.experiment) (loc : ∀ i, A.localMap (Z i))
    (r : Equiv.Perm A.Ω) (hr : Reindexes h r) (hi : Reindexes h r.symm)
    (invariant : A.degree source = A.degree y)
    (move : ∀ P ∈ S.primes, ∀ E : σ → A.Ω → ZMod ((P : ℕ) ^ n),
      A.uniform (fun ω i => E i ω) →
      A.distance P (A.reduce P source) (S.ζ P E a) =
        A.distance P (A.reduce P y) (S.ζ P (fun i => E i ∘ r.symm) a)) :
    A.degree source ≤ weightedReference S z a + (S.lam : ℝ) / (Q : ℝ) ^ 60 * S.lam * J ∧
      A.degree source ≤ J ^ (5 / 4 : ℝ) ∧
      CloseOn S (fun i => Z i ∘ r) a source ((S.lam : ℝ) / (Q : ℝ) ^ 60)
        (100 * tolerance J) (J ^ 6) := by
  obtain ⟨upper, cap⟩ := source_bounds pre z a hz mass degree
  obtain ⟨bad, count, good⟩ := CloseOn.source_comparison pre mass raw
  refine ⟨invariant.trans_le upper, invariant.trans_le cap, bad, count, ?_⟩
  intro P hP outside E test
  have back := @Reindexes.coupled (fromArithmetic A) h r.symm σ _ _ ((P : ℕ) ^ n) _
    (fun i => Z i ∘ r) E (100 * tolerance J) hi
    (fun i => hr.local_map (Z := Z i) (loc i)) test.1 test.2
  rw [move P hP E test.1]
  exact good P hP outside (fun i => E i ∘ r.symm)
    ⟨back.1, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using back.2⟩

end RationalAbcReading.Preliminary.Selection
