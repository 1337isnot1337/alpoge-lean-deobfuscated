import RationalAbc.LocalEstimate.PathEstimates
import RationalAbc.LocalEstimate.SectionSelection
import RationalAbc.LocalEstimate.SectionPoint
import RationalAbc.LocalEstimate.SectionResidues
import RationalAbc.LocalEstimate.FiltrationCone
import RationalAbc.FrameSamples

/-!
# A path built from a single family of affine jets

Project 11, P.M04019:137–203. Each rational jet at −i controls the
step degrees, residue comparison and translated coefficients. Its
degree data must match F via initial and steps. The fixed inputs
need admissible steps and equal node degrees. Since every −i misses
the k distinct nodes of magnitude ≤ k, these nodes enumerate 1,…,k.

At P ∈ S.primes we use the integral step and four-point laws, exchange
for the restriction, compatible reductions and an image-loss bound.
The node distance bound allows J⁶ exceptions. Other inputs include
90 ≤ S.c₀, source degree ≤ J^(5/4), arithmetic degree laws, both
reference bounds, integral realizations, endpoint laws and regularity.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LocalEstimate UniformTransfer WeightedCount.Support Preliminary.ResidueSampling
open Preliminary.Selection.IntegerFrame Preliminary.Exchange
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
namespace PrimeCosts.Congruence
open SectionCosts

local instance (P : Nat.Primes) : Fact (P : ℕ).Prime := ⟨P.property⟩

-- Use the canonical filtration geometry stored in PrimeArithmetic.
local instance (A : PrimeArithmetic) (P : Nat.Primes) : MetricSpace (A.arithmetic.Fibre P) :=
  inferInstanceAs (MetricSpace (A.W P).M.UnitFiltration)
local instance (A : PrimeArithmetic) (P : Nat.Primes) : MetricCone (A.arithmetic.Fibre P) :=
  inferInstanceAs (MetricCone (A.W P).M.UnitFiltration)
local instance (A : PrimeArithmetic) (P : Nat.Primes) : HadamardSpace (A.arithmetic.Fibre P) :=
  inferInstanceAs (HadamardSpace (A.W P).M.UnitFiltration)

variable {A : PrimeArithmetic} {U : UnitModel A} {L : Levels.Geometry A.arithmetic}
  {T : RuleSystem} {S : SizeWitness A.arithmetic T.n} {J t : ℝ} {Q b C k ρ : ℕ}
  {B : IntegerFrame (T := T) S J} {z : T.ι → ℤ} {l : T.ι} {s : WittCoordIdx T.dep → ℝ≥0}
  {G : ValuedSpace.{0} ℚ} {D : DegreeData G}

/-- BoxTuple.node_comparison can supply nodes given its box and distance
hypotheses, matching budgets and the resulting node data u. -/
def Path.of_jets (pre : Preconditions S b C J t Q) (model : Levels.LocalModel L)
    (cost : 90 ≤ S.c₀) (hk : k = Q ^ 122) (radius : ρ = ⌊t ^ (b + 16)⌋₊)
    (digit : WittCoordIdx T.dep) (slot : slotOf digit = l)
    (tuple : Label T.dep → A.arithmetic.Ω → ℤ)
    (agrees : Agrees A.arithmetic tuple (shearInteger z B.Z) (tolerance J))
    (source : A.Global) (F : ℕ → A.Global) (reference : ℝ)
    (upper : A.degree source ≤ reference + (S.lam : ℝ) / (Q : ℝ) ^ 60 * S.lam * J)
    (lower : (k : ℝ) * (reference - 3 * ((S.lam : ℝ) / (Q : ℝ) ^ 9) * S.lam * J) ≤
      A.degree (F 0))
    (regular : ∀ i : ℕ, ∀ c : ℤ, U.P.regular (U.step (F i) c))
    (x : ℝ) (gap : x ≤ -t ^ 2)
    (a : Label T.dep × Fin T.n → ℝ≥0) (weights_eq : a = weights T.dep s 0)
    (ha : ∑ i, (a i : ℝ) ≤ (Q : ℝ) ^ 28)
    (hint : interlaced (fun j => a ((digit, false), j)) (fun j => a ((digit, true), j)))
    (N : Fin k → ℤ) (inj : Function.Injective N) (bound : ∀ v, |N v| ≤ k)
    (away : ∀ (i : ℕ) v, -(i : ℤ) ≠ N v)
    (law : D.Laws) (prod : D.Products) (hd : A.degree source ≤ J ^ (5 / 4 : ℝ))
    (E : ∀ i : ℕ, AffineJet G N ρ (-(i : ℤ))) (integral : ∀ p, IntegralPath D U F E p)
    (fixed : ∀ i v, (E i).z (N v : ℚ) = (E 0).z (N v : ℚ))
    (adm : ∀ v c, D.admissible (((E 0).z (N v : ℚ)).step c))
    (same : ∀ v, D.nodeDegree ((E 0).z (N v : ℚ)) = A.degree source)
    (initial : A.degree (F 0) = D.nodeDegree (E 0).x)
    (steps : ∀ i c, U.d.deg (U.step (F i) c) = D.degree ((E i).x.step c))
    (anti : ∀ i, Antitone (U.step (F i)))
    (low : ∀ i, U.step (F i) (-((k * ρ : ℕ) : ℝ)) = ⊤)
    (high : U.step (F 0) (((k * ρ : ℕ) : ℝ) + 1) = ⊥)
    (u : ∀ P, Fin k → (A.W P).M.UnitFiltration)
    (nodes : S.exceptAtMost (J ^ 6) fun P => ∀ v W,
      A.arithmetic.coupled ((P : ℕ) ^ T.n) (undo tuple (digit, false) (digit, true) (-N v)) W
        (100 * tolerance J - 2 * k * Real.exp x) →
        A.arithmetic.distance P (u P v) (S.ζ P W a) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60)
    (Y : Nat.Primes → Type) [∀ P, MetricSpace (Y P)] [∀ P, MetricCone (Y P)]
    (I : ∀ P : Nat.Primes, ProjectiveInterpolation (AlgebraicClosure (ZMod (P : ℕ))) (A.arithmetic.Fibre P) (Y P))
    (read : ∀ P ∈ S.primes, ProjectiveInterpolation.IntegralJetSteps (M := (A.W P).M) (I P))
    (four : ∀ P ∈ S.primes, (I P).FourPointProbe)
    (cone : ∀ P, ConeOperations (model.fibre P))
    (add_eq : ∀ P x y, (model.fibre P).add x y = x ⊞₂ y)
    (exchange : ∀ P ∈ S.primes, ∀ err,
      A.arithmetic.exchange P (S.ζ P) S.κ (digit, false) (digit, true) a k err →
      IndexedExchange ((I P).restrictToResidues (cone P) (add_eq P)
        (localComposition_of_coordinates A.experiment_eq))
        (S.ζ P) S.κ (digit, false) (digit, true) a k err)
    (red : ∀ P, FieldReduction G (A.W P).M)
    (input : ∀ P ∈ S.primes, ∀ v c, (red P).red Unit (((E 0).z (N v : ℚ)).step c) =
      (u P v).step c)
    (output : ∀ P ∈ S.primes, ∀ i c, (red P).red Unit ((E i).x.step c) = (A.reduce P (F i)).step c)
    (comparison : ∀ P ∈ S.primes, ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (r : Matrix κ ι ℤ) (V : G.Sub ι),
      (A.W P).M.rel ((red P).red _ (V.map (r.map (Int.castRingHom ℚ))))
        (((red P).red _ V).map (r.map (Int.castRingHom (AlgebraicClosure (ZMod (P : ℕ)))))) ≤
          D.loss r V P) :
    Path U B Q z l s := by
  have post : LocalComposition A.arithmetic := localComposition_of_coordinates A.experiment_eq
  let R := fun P => (I P).restrictToResidues (cone P) (add_eq P) post
  have fixedBox : ∀ i, cutBox N ρ (E i).z = cutBox N ρ (E 0).z := by
    intro i
    simp only [cutBox, fixed i]
  have select := select_of_jets pre hk radius law prod source E integral
    (fun v w h => inj ((Int.cast_inj (α := ℚ)).mp h)) bound
    (fun i v h => away i v (by exact_mod_cast h)) fixedBox adm same initial (steps 0) anti low high
  refine Path.of_estimates pre model hk digit slot tuple agrees source F reference upper lower
    regular x gap ?_ select
  intro i height
  have point := at_query (α := (digit, false)) (γ := (digit, true))
    (Z := tuple) (p := 100 * tolerance J - 2 * k * Real.exp x)
    pre cost A.experiment_eq model cone R hk radius hd (by simp) ha hint exchange
    N inj bound i (away i) height u (F i) nodes
    (fun P hP distinct w => (I P).stable_residues (four P hP) (cone P) (add_eq P)
      post distinct (u P) w ((-(i : ℤ) : ℤ) : ZMod (P : ℕ)))
    law prod (E i) (fun v c => by rw [fixed i v]; exact adm v c)
    (fun v => by rw [fixed i v]; exact same v)
    (fun P : Nat.Primes => AlgebraicClosure (ZMod (P : ℕ))) (fun P => (A.W P).M) red
    (fun P hP distinct _ => residue_realization (E i) (red P) (I P) (read P hP)
      distinct (u P) (A.reduce P (F i)) (fun v c => by rw [fixed i v]; exact input P hP v c)
      (output P hP i)) comparison
  rw [← weights_eq]
  refine ⟨fun c => ?_, point.2⟩
  rw [steps i]
  exact point.1 c

end PrimeCosts.Congruence
end RationalAbcReading.LocalGeometry
