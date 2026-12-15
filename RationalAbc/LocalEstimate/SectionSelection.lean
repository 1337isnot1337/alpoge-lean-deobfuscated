import RationalAbc.LocalEstimate.SectionLocal

/-!
# Selecting a congruence level from affine jets

The selection field of Congruence.Path (project 11, P.M40186:185–198)
uses every jet for the local coefficient inclusions and the jet at
zero for the global sum of row losses. Witness bounds allow averaging
over any requested interval. We assume a common box, admissible node
steps of equal filtration degree and realizations at every prime.

The k distinct integer nodes have size at most k and avoid all −i.
Degree laws must match the initial filtration and its step degrees.
Assume antitone steps, the low endpoint for all i and the high one at
zero. Degree and distance bounds for moving queries are separate.
-/

noncomputable section
open scoped NNReal ENNReal Real
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection

variable {A : PrimeArithmetic} {U : UnitModel A} {F : ℕ → A.Global}
  {G : ValuedSpace.{0} ℚ} {D : DegreeData G} {k ρ : ℕ} {N : Fin k → ℤ}
  {n : ℕ} {S : SizeWitness A.arithmetic n} {J t : ℝ} {Q b C : ℕ}

theorem select_of_jets (pre : Preconditions S b C J t Q)
    (hk : k = Q ^ 122) (radius : ρ = ⌊t ^ (b + 16)⌋₊)
    (law : D.Laws) (prod : D.Products) (source : A.Global)
    (E : ∀ i : ℕ, AffineJet G N ρ (-(i : ℤ))) (B : ∀ p, IntegralPath D U F E p)
    (inj : Function.Injective (fun v => (N v : ℚ))) (bound : ∀ v, |N v| ≤ k)
    (away : ∀ (i : ℕ) v, ((-(i : ℤ) : ℤ) : ℚ) ≠ (N v : ℚ))
    (fixed : ∀ i, cutBox N ρ (E i).z = cutBox N ρ (E 0).z)
    (adm : ∀ v a, D.admissible (((E 0).z (N v : ℚ)).step a))
    (same : ∀ v, D.nodeDegree ((E 0).z (N v : ℚ)) = A.degree source)
    (initial : A.degree (F 0) = D.nodeDegree (E 0).x)
    (steps : ∀ a, U.d.deg (U.step (F 0) a) = D.degree ((E 0).x.step a))
    (anti : ∀ i, Antitone (U.step (F i)))
    (low : ∀ i, U.step (F i) (-((k * ρ : ℕ) : ℝ)) = ⊤)
    (high : U.step (F 0) (((k * ρ : ℕ) : ℝ) + 1) = ⊥) :
    ∀ (i u g m : ℕ) (a₀ : ℤ), 0 < i → u ∣ i → 0 < m →
      ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + m ∧
        (m : ℝ) * cost U.P u g (U.step (F 0) c) (U.step (F i) ((c : ℝ) - g * k)) ≤
          k * A.degree source - A.degree (F 0) + J := by
  have positive : 0 < k * ρ := by
    have hQ : 1 ≤ Q := by have := pre.large; omega
    have ht : 1 ≤ t := (one_le_pow₀ (Nat.one_le_cast.mpr hQ)).trans pre.power
    rw [hk, radius]
    exact Nat.mul_pos (one_le_pow₀ hQ) (Nat.floor_pos.mpr (one_le_pow₀ ht))
  obtain ⟨box, _⟩ := DegreeData.common_degree law prod N (E 0).z (E 0).levels adm same
  let L : LocalLoss U k (k * ρ) F := Evaluation.localLoss
    (fun p => ((B p).coefficients law box fixed inj away).evaluation) anti low high
  have link : ∀ j p, L.loss j p = (E 0).atZeroLoss D j p :=
    fun j p => (B p).loss_eq inj (away 0) j
  let W := (E 0).wordDegrees law prod positive inj (away 0) bound source L adm same initial steps link
  exact W.select pre hk (by rw [radius])

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
