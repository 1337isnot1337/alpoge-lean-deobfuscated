/- Reading edition
Shows approximate sequence equivalence is stable under joins, computes the rescaled
asymptotic Gram pairing of tagged images as a block-minimum quadratic form, and bounds
their norms linearly in the scale.
-/

module
public import P.Auxiliary.C.ControlledApproximationOfReductions
public import P.Auxiliary.P.PrimeFilterEntropyLimits
public import P.Auxiliary.T.TaggedLimitBasicHelpers
import P.Auxiliary.L.LambdaScaleAsymptotics
import P.Auxiliary.O.OppositeFiltrationsAndCellSplits

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.TaggedLimits
open MetricCone
variable {R : GrowthScale} {S : FinitePlace2 R} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem equiv_of_dist_le_little_o {w w' : S.PrimeFiltrationFamily} {e : ℕ × Nat.Primes →
    ℝ} (he : e =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.indexedPrimeFilter, dist (w p) (w' p) ≤ e p) : S.ControlledApprox w w' := by
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [h, isLittleO_iff.1 he hc] with p hp hp'
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans ((Real.le_norm_self _).trans hp')

theorem controlledApprox_box {w₁ w₂ v₁ v₂ : S.PrimeFiltrationFamily} (h : S.ControlledApprox w₁ w₂) (h' : S.ControlledApprox v₁ v₂) :
    S.ControlledApprox (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  equiv_of_dist_le_little_o (IsLittleO.add h h') (.of_forall fun _ => dist_box_eq_of_compatible _ _ _ _)

theorem controlledApprox_tags_unit {Z : Unit → IntegerProcess} {E E'} (h : R.PrimePowerApproximation Z E) (h' : R.PrimePowerApproximation Z E') (a) :
    S.ControlledApprox (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have lim := ((tendsto_entropy_sub_unit_reps h h').sqrt.const_mul (4 * ∑ j, (a ((), j) : ℝ)))
  rw [Real.sqrt_zero, mul_zero] at lim
  refine equiv_of_dist_le_little_o (((isLittleO_one_iff ℝ).2 lim).mul_isBigO (isBigO_refl (fun p => (S.lam p.1 :
      ℝ)) _)
    |>.congr_right fun _ => one_mul _) ?_
  filter_upwards [S.scheme_tensor_admissible, h.1, h'.1] with p hz u u'
  refine (hz.mod (E p ()) (E' p ()) a (nondegenerate_unit u) (nondegenerate_unit u')).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)}

theorem tendsto_inner_zeta (hE : ∀ᶠ p in R.indexedPrimeFilter, Uniform2 fun ω α => E p α ω) (a b) :
    Tendsto (fun p => MetricCone.pairing2 (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.indexedPrimeFilter
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * blockMinGram σ R.n S.κ x y * b y)) := by
  have sum (κ : ℝ) : ∑ x, ∑ y, (a x : ℝ) * blockMinGram σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * blockMinGram σ R.n 1 x y * b y) * κ := by
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [gram_scale σ R.n κ x y]
    ring
  rw [sum S.κ]
  refine ((S.tendstoKappa.comp R.tendsto_fst_primesFilter).const_mul _).congr' ?_
  filter_upwards [S.scheme_tensor_admissible, hE] with p hz u
  rw [Function.comp_apply, hz.gram _ a b u, sum (S.numerator p.1), mul_div_assoc]

theorem eventually_lam_pos : ∀ᶠ p in R.indexedPrimeFilter, (0 : ℝ) < S.lam p.1 :=
  ((FiltrationApproximation.tendsto_lambda_atTop S).comp R.tendsto_fst_primesFilter).eventually_gt_atTop 0

theorem norm_zeta_le (hE : ∀ᶠ p in R.indexedPrimeFilter, Uniform2 fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.indexedPrimeFilter, MetricCone.norm2 (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  set L := ∑ x, ∑ y, (a x : ℝ) * blockMinGram σ R.n S.κ x y * a y
  refine ⟨√(L + 1), ?_⟩
  filter_upwards [(tendsto_inner_zeta hE a a).eventually (gt_mem_nhds (lt_add_one L)), eventually_lam_pos (S :=
      S)]
    with p hp pos
  rw [div_lt_iff₀ (pow_pos pos 2), MetricCone.pairing2, dist_self] at hp
  have one : 0 ≤ L + 1 := by nlinarith [sq_nonneg (MetricCone.norm2 (S.ζ p (E p) a)), pow_pos pos 2]
  refine (pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt one]
  linarith

theorem exists_point_of_approx {y : ℕ → S.A.M.F} (adm : S.IsAdmissibleExtension y) (hE : ∀ᶠ p in R.indexedPrimeFilter,
    Uniform2 fun ω α => E p α ω) {a}
    (controlled_approx_of_same_point : S.ControlledApprox (fun p => S.A.restrictValue p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X,
        S.DegreeCompatible y x.1 := by
  obtain ⟨c, hc⟩ := norm_zeta_le (S := S) hE a
  have close (ε : ℝ) (hε : 0 < ε) := eventually_exists_prime (hc.and ((isLittleO_iff.1 controlled_approx_of_same_point hε).and
    ((eventually_lam_pos (S := S)).and (S.scheme_tensor_admissible.and hE))))
  obtain ⟨x, rep⟩ := adm.exists_measurable_rep ⟨c + 1, (close 1 one_pos).mono fun i ⟨P, hn, hd, _⟩ => by
    rw [← ArithmeticModel.norm_reduce P, add_mul, one_mul]
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] at hd
    exact (dist_triangle _ (S.ζ (i, P) (E (i, P)) a) 0).trans (by unfold MetricCone.norm2 at hn; linarith)⟩
  refine ⟨⟨x, rep.pairModel_property fun ε hε => ?_⟩, rep⟩
  set A : ℝ≥0 := (4 * c ^ 2 / ε).toNNReal + 1
  have hA : (0 : ℝ) < A := by positivity
  have hTailBound : 2 * c ^ 2 / A ≤ ε / 2 := by
    have : 4 * c ^ 2 / ε ≤ A := by
      simp only [A, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal']
      linarith [le_max_left (4 * c ^ 2 / ε) 0]
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hA]
    linarith
  refine ⟨A, (close (ε / 4) (by positivity)).mono fun i ⟨P, hn, hd, pos, hz, u⟩ => ?_⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg pos.le] at hd
  rw [Filtration2.dist_truncate_eq_of_measure_eq (ArithmeticModel.measure_reduce P (y i)).symm]
  have tail := dist_truncate_zeta_le hz u a (A := A) (t :=
      S.lam i) (by exact_mod_cast hA) (by exact_mod_cast pos)
    (by rw [NNReal.coe_natCast]; exact hn)
  rw [NNReal.coe_natCast] at tail
  have := mul_le_mul_of_nonneg_right hTailBound pos.le
  linarith [dist_truncate_le (S.A.restrictValue P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.TaggedLimits
