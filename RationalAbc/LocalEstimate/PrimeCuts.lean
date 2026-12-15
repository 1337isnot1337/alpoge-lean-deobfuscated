import RationalAbc.LocalEstimate.PrimeArithmetic
import RationalAbc.LocalEstimate.GaussianCuts
import RationalAbc.LiftRecurrence

/-!
# The two cut inequalities for a prime fibre

Reading of project 11, P.M88351:131–164 and P.M99433:99–115.
The distribution law uses the squared norm of the filtration. The
Gram formula identifies this variance with the numerical variance
in the rank model. Only positive variance is used in the cut estimates.

Here the two laws are parameters. GaussianFromSampling later proves
them from the sampling clause. Given compatibility with reduction,
the peak density controls step variation and a shift controls the cut
comparison. The identity of lengths comes from PrimeArithmetic.length_eq.
-/

noncomputable section
open scoped NNReal Real
open ProbabilityTheory RationalAbcReading.Lifts
namespace RationalAbcReading.LocalGeometry
open LinearSystems MetricCone Preliminary
namespace PrimeGeometry.Estimates.PrimeArithmetic

local instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.property⟩

variable (A : PrimeArithmetic)

/-- Assume the two laws used at P.M88351:131–143 for exact families at positive variance. -/
def GaussianLaws : Prop :=
  ∀ (P : Nat.Primes) {n : ℕ} (ζ : PrimeFamily A.W P n) (κ : ℝ), A.arithmetic.exactFamily P (n := n) ζ κ →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → Sampling.Sample → ZMod ((P : ℕ) ^ n))
      (a : σ × Fin n → ℝ≥0), Sampling.UniformSample (fun ω α => E α ω) → 0 < Selection.gramVariance κ a →
      (ζ E a).distribution = gaussianReal 0 (coneNorm (ζ E a) ^ 2).toNNReal ∧
      coneInner (ζ E a) (ζ E a) = Selection.gramVariance κ a

theorem local_rank (P : Nat.Primes) : Selection.RankValuation (A.geometry.rank P) :=
  ⟨(ValuedLattice.strict (L := (A.W P).M.Sub Unit)).monotone,
   ValuedLattice.valuation_sup_add_inf (L := (A.W P).M.Sub Unit)⟩

variable {D : Selection.RankReduction A.geometry}

/-- The reduction agrees with taking the same cut in the fibre. -/
structure StepMap (D : Selection.RankReduction A.geometry) where
  step : A.Global → ℝ → D.carrier
  commutes : ∀ P y u, D.red P (step y u) = (A.reduce P y).step u

def cuts (normal : A.GaussianLaws) (B : A.StepMap D) : Selection.CutGeometry D where
  step := B.step
  triangle P x y z := dist_triangle_right (show (A.W P).M.UnitFiltration from x) z y
  anti P z := (show (A.W P).M.UnitFiltration from z).anti
  exactCuts := by
    intro P n ζ κ hζ σ _ _ E a hE
    dsimp only
    intro hv
    obtain ⟨law, gram⟩ := normal P ζ κ hζ E a hE hv
    let w : (A.W P).M.UnitFiltration := ζ E a
    let v := Selection.gramVariance κ a
    have hvar : coneNorm w ^ 2 = v := by
      rw [← coneInner_self]
      exact gram
    have law' : w.distribution = gaussianReal 0 v.toNNReal := by
      rw [← hvar]
      exact law
    have hv' : 0 < v.toNNReal := Real.toNNReal_pos.mpr hv
    have hv0 : 0 < v := hv
    constructor
    · intro u u'
      have h := GaussianCuts.gaussian_step _ w _ hv' law'
      change |val (w.step u) - val (w.step u')| ≤ |u - u'| / √(2 * Real.pi * v)
      rw [h, h, Real.coe_toNNReal _ hv0.le, mul_comm (2 * Real.pi), Real.sqrt_mul hv0.le]
      exact GaussianCuts.tail_lipschitz _ _ _ (Real.sqrt_pos.mpr hv0)
    · intro y e r u hr hd
      erw [B.commutes P y u]
      have bound := GaussianCuts.gaussian_cut_bound _ (A.reduce P y) w _ e r u hv' hr law' hd
      rw [Real.coe_toNNReal _ hv0.le] at bound
      exact bound

/-- The size witness and the integer grid enter as separate hypotheses. -/
theorem sampled_rules_of_sizes (normal : A.GaussianLaws) (B : A.StepMap D)
    (sizes : SizeConstruction (CertifiedSizes A.arithmetic))
    (grid : Selection.GridSupply (A.cuts normal B) A.experiment_eq) :
    RawRuleEstimate sampledLengthModel explicitGrowth :=
  A.sampled_rules (explicit_raw_rule_estimate (CertifiedSizes A.arithmetic) sizes
    (Selection.selection_from_sizes (Selection.rank_selection_of_grid grid)))

/-- Instead of supposing a size witness, use the induction on the order. -/
theorem sampled_rules_of_recurrence {G : Levels.Geometry A.arithmetic}
    {M : Levels.LocalModel G} {K : Levels.Cutoffs G} {U : Levels.PrimeSystems M}
    (normal : A.GaussianLaws) (B : A.StepMap D)
    (read : Levels.ReadsLevels M K A.experiment_eq) (inputs : Levels.RecurrenceInputs K U)
    (hc : A.arithmetic.heightBound 2000)
    (degree_nn : ∀ {y}, A.arithmetic.regular y → 0 ≤ A.arithmetic.degree y)
    (exchange : ExchangeLaw A.arithmetic)
    (grid : Selection.GridSupply (A.cuts normal B) A.experiment_eq) :
    RawRuleEstimate sampledLengthModel explicitGrowth :=
  A.sampled_rules_of_sizes normal B
    (Levels.size_construction_of_recurrence read inputs hc degree_nn exchange) grid

end PrimeGeometry.Estimates.PrimeArithmetic
end RationalAbcReading.LocalGeometry
