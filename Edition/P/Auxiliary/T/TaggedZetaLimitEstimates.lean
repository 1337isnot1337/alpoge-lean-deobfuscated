/- Reading edition
Shows controlled approximation is stable under boxes and tag choices, computes limiting
normalised inner products of tagged elements via a Gram form, bounds their norms by λ, and
produces limit points.
-/

module

public import P.Auxiliary.P.PrimeReductionApproximationAndLimits
public import P.Auxiliary.P.PrimeFilterEntropyDecay
public import P.Auxiliary.Z.ZetaSingletonAndTruncationLemmas
import P.Auxiliary.C.ConeNormalizationGrowthEstimates
import P.Auxiliary.O.OppositeFiltrationsAndStepDistances

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.TaggedLimits
open MetricCone
variable {R : GrowthScale} {S : FinitePlace2 R} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem controlledApprox_box {w₁ w₂ v₁ v₂ : S.PrimeFiltrationFamily} (h : S.ControlledApprox w₁ w₂) (h' : S.ControlledApprox v₁ v₂) :
    S.ControlledApprox (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (le_abs_self _)))) (h.add h')

theorem controlledApprox_tags_unit {Z : Unit → IntegerProcess} {E E'} (h : R.PrimePowerApproximation Z E) (h' : R.PrimePowerApproximation Z E') (a) :
    S.ControlledApprox (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(PrimeCoordinates.H fun ω => E p () ω - E' p () ω)) =o[R.indexedPrimeFilter] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (tendsto_entropy_sub_unit_reps h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.indexedPrimeFilter).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.scheme_tensor_admissible, h.1, h'.1] with p hζ hE hRenamed
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (nondegenerate_unit hE) (nondegenerate_unit hRenamed)).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)}

theorem tendsto_inner_zeta (hE : ∀ᶠ p in R.indexedPrimeFilter, Uniform2 fun ω α => E p α ω) (a b) :
    Tendsto (fun p => MetricCone.pairing2 (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.indexedPrimeFilter
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * blockMinGram σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * blockMinGram σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * blockMinGram σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, gram_scale σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.tendstoKappa.comp R.tendsto_fst_primesFilter).const_mul _).congr' ?_
  filter_upwards [S.scheme_tensor_admissible, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.numerator p.1), mul_div_assoc, Function.comp_apply]

theorem eventually_lam_pos : ∀ᶠ p in R.indexedPrimeFilter, (0 : ℝ) < S.lam p.1 :=
  (R.tendsto_fst_primesFilter.eventually (FiltrationApproximation.eventually_one_le_lam S)).mono fun _ h => one_pos.trans_le h

theorem norm_zeta_le (hE : ∀ᶠ p in R.indexedPrimeFilter, Uniform2 fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.indexedPrimeFilter, MetricCone.norm2 (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * blockMinGram σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(tendsto_inner_zeta hE a a).eventually_le_const (lt_add_one _), eventually_lam_pos (S := S)] with p hp pos
  rw [MetricCone.inner_self, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

theorem exists_point_of_approx {y : ℕ → S.A.M.F} (adm : S.IsAdmissibleExtension y) (hE : ∀ᶠ p in R.indexedPrimeFilter, Uniform2 fun ω α => E p α ω) {a}
    (controlled_approx_of_same_point : S.ControlledApprox (fun p => S.A.restrictValue p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.DegreeCompatible y x.1 := by
  obtain ⟨c, hc⟩ := norm_zeta_le (S := S) hE a
  obtain ⟨x, rep⟩ := adm.exists_measurable_rep ⟨1 + c, by
    filter_upwards [eventually_exists_prime (hc.and (controlled_approx_of_same_point.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← ArithmeticModel.norm_reduce P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.pairModel_property fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [eventually_exists_prime ((S.scheme_tensor_admissible.and hE).and
    ((hc.and (controlled_approx_of_same_point.def (show 0 < ε / 3 by positivity))).and (eventually_lam_pos (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := dist_truncate_zeta_le hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := dist_truncate_le (S.A.restrictValue P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [Filtration2.dist_truncate_eq_of_measure_eq (ArithmeticModel.measure_reduce P (y i))] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.TaggedLimits
