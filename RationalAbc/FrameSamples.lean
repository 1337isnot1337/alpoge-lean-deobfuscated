import RationalAbc.FirstPrime
import RationalAbc.TupleCoupling

/-!
# Uniform residues from the integer frame

A law at variation distance zero from an independent box has the
same remainder bound as that box. Couple the entire tuple at once.
Its probability of any mismatch is at most the sum of the marginal
boundary errors.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

open MeasureTheory ResidueSampling

-- Project 11 · P.M63113 · lines 16–20
-- Transport to the coordinate space only for comparing laws. All
-- later uses of the sample retain the original arithmetic data A.
def BoxTuple {σ : Type} [Fintype σ] {X : Experiment} (h : X = Coordinates.experiment)
    (Z : σ → X.Ω → ℤ) (z : σ → ℝ) : Prop :=
  let U : σ → Coordinates.Outcome → ℤ :=
    (congrArg (fun Y : Experiment => σ → Y.Ω → ℤ) h).mp Z
  (∀ α, Coordinates.IsLocal (U α)) ∧
    variation (Coordinates.measure.map fun ω α => U α ω) (Measure.pi fun α => boxLaw (z α)) ≤ 0

-- Project 11 · P.M40161 · lines 167–184
-- Project 11 · P.M43777 · lines 67–84
theorem BoxTuple.couple {σ : Type} [Fintype σ] [DecidableEq σ] {X : Experiment}
    {h : X = Coordinates.experiment} {Z : σ → X.Ω → ℤ} {z : σ → ℝ}
    (hz : BoxTuple h Z z) (q : ℕ) [NeZero q] :
    ∃ E : σ → X.Ω → ZMod q, (X.uniform fun ω α => E α ω) ∧
      X.probability (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ ∑ α, 2 * q / Real.exp (z α) := by
  subst X
  obtain ⟨hl, hbox⟩ := hz
  obtain ⟨E, hu, he⟩ := Coordinates.couple_tuple (q := q) (Z := Z) hl
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hd := Coordinates.variation_remainders_via (Z := Z) hl (fun _ => (q : ℤ))
    (fun _ => by exact_mod_cast hq) (Measure.pi fun α => boxLaw (z α))
  have h₁ := variation_remainders_le_sum z (fun _ => q) (fun _ => hq)
  refine ⟨E, hu, he.trans (hd.trans ?_)⟩
  exact (add_le_add hbox h₁).trans (by
    rw [zero_add]
    exact Finset.sum_le_sum fun α _ => variation_remainder_le (z α) hq)

variable {A : ArithmeticData} {T : RuleSystem} {S : SizeWitness A T.n}
  {b C Q : ℕ} {J t : ℝ} {B : IntegerFrame (T := T) S J}

theorem localComposition_of_coordinates (h : fromArithmetic A = Coordinates.experiment) :
    LocalComposition A := by
  intro Γ _ E f hE
  exact Coordinates.post_of_coordinates h hE f

-- Project 11 · P.M40161 · lines 171–181
-- With two labels per coordinate it suffices to use J⁻² per
-- residue before summing. This is stronger than the target J⁻¹ᐟ².
private theorem residue_bound (pre : Preconditions S b C J t Q)
    {P : Nat.Primes} (hP : P ∈ S.primes) {z : ℝ} (hz : t ^ 2 ≤ z) :
    (((P : ℕ) ^ T.n : ℕ) : ℝ) / Real.exp z ≤ (J ^ 2)⁻¹ := by
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  have hp : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have hlog : Real.log (P : ℕ) ≤ 11 * t :=
    (S.prime_bounds P hP).2.trans_eq pre.num.logCap
  have hmul := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg T.n)
  have hscale := mul_le_mul_of_nonneg_right pre.scale.parameters.2.1
    (show 0 ≤ t by linarith [pre.t_large])
  have hsmall : (T.n : ℝ) * Real.log (P : ℕ) - z ≤ -(2 * Real.log J) := by
    linarith [pre.t_large, pre.scale.log_le]
  have h := Real.exp_le_exp.2 hsmall
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hp, Real.exp_neg,
    two_mul, Real.exp_add, Real.exp_log hJ, ← sq] at h
  simpa only [Nat.cast_pow] using h

-- Project 11 · P.M97351 · lines 170–182
-- Project 11 · P.M40161 · lines 167–184
theorem IntegerFrame.samples_of_box {h : fromArithmetic A = Coordinates.experiment}
    (pre : Preconditions S b C J t Q) (bounds : FrameBounds T Q)
    {z : Label T.dep → ℝ} (box : BoxTuple h B.Z z) (hz : ∀ α, t ^ 2 ≤ z α) :
    B.HasSamples := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hJ : 0 < J := by linarith [pre.scale.J_large]
  have hJ1 : 1 ≤ J := by linarith [pre.scale.J_large]
  have hcard : (Fintype.card (WittCoordIdx T.dep) : ℝ) ≤ Q := by exact_mod_cast bounds.count
  have count : 2 * (Fintype.card (Label T.dep) : ℝ) ≤ J := by
    simp only [Label, Fintype.card_prod, Fintype.card_bool]
    push_cast
    nlinarith [pre.power_le_J (by norm_num : 2 ≤ 200)]
  apply exception_none
  intro P hP
  obtain ⟨E, hu, hm⟩ := box.couple ((P : ℕ) ^ T.n)
  refine ⟨E, hu, hm.trans ?_⟩
  calc
    _ ≤ ∑ _α : Label T.dep, 2 * (J ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro α _
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (residue_bound pre hP (hz α)) (by norm_num)
    _ = 2 * (Fintype.card (Label T.dep) : ℝ) * (J ^ 2)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ J * (J ^ 2)⁻¹ := mul_le_mul_of_nonneg_right count (by positivity)
    _ = J ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; field_simp
    _ ≤ IntegerFrame.tolerance J := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)

end Selection

end RationalAbcReading.Preliminary
