import RationalAbc.LocalEstimate.IndexedEstimate
import RationalAbc.LocalEstimate.CongruenceCoupling
import RationalAbc.LocalEstimate.NormalizedComparison

/-!
# The residue comparison before numerical simplification

Project 11, P.M56624:42–71 at (−s,1). Fix a prime in the witness set.
Assume a distance estimate at every node for every allowed coupling.
Suppose also that reducing the global output is close to interpolating
the values u. We compare the reduction of y scaled by 1/k with the
residue family at the same coupling threshold as the nodes.

The exchange predicate of the arithmetic model must imply the explicit
indexed exchange law for the chosen interpolation. At −s, assume a
distance bound for changing the fixed node values u to arbitrary z.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
open RationalAbcReading.Lifts Preliminary Preliminary.Exchange Preliminary.Selection
open Preliminary.ResidueSampling Preliminary.Selection.IntegerFrame

variable {A : ArithmeticData} {n k : ℕ} {S : SizeWitness A n}
  {L : Levels.Geometry A} {σ : Type} [Fintype σ] [DecidableEq σ]
  {α γ : σ} {a : σ × Fin n → ℝ≥0} {Z : σ → A.Ω → ℤ} {e p : ℝ}

/-- P.M56624:42–71. Pull a coupling at (−s,1) back to the original tuple.
Then push it forward to each node to apply the simultaneous node estimate. -/
theorem compare_at_prime (h : fromArithmetic A = Coordinates.experiment)
    (model : Levels.LocalModel L) {P : Nat.Primes} (hp : P ∈ S.primes)
    [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] [HadamardSpace (A.Fibre P)]
    (cone : ConeOperations (model.fibre P)) (I : Interpolation (model.fibre P))
    (hn : 0 < n) (hk : 0 < k) (hmin : 2 * k + 8 ≤ S.minPrime)
    (ne : α ≠ γ) (hint : interlaced (fun j => a (α, j)) (fun j => a (γ, j)))
    (exchange : ∀ err, A.exchange P (S.ζ P) S.κ α γ a k err →
      IndexedExchange I (S.ζ P) S.κ α γ a k err)
    (N : Fin k → ℤ) (s : ℤ) (u : Fin k → A.Fibre P) (y : A.Global) {b : ℝ}
    (nodes : ∀ v E, A.coupled ((P : ℕ) ^ n) (undo Z α γ (-N v)) E p →
      A.distance P (u v) (S.ζ P E a) ≤ e)
    (inj : Function.Injective fun v => (N v : ZMod (P : ℕ)))
    (output : A.distance P (A.reduce P y)
      (I.indexed (fun v => (N v : ZMod (P : ℕ))) u ((-s : ℤ) : ZMod (P : ℕ))) ≤ b)
    (stable : ∀ z : Fin k → A.Fibre P,
      A.distance P (I.indexed (fun v => (N v : ZMod (P : ℕ))) u ((-s : ℤ) : ZMod (P : ℕ)))
        (I.indexed (fun v => (N v : ZMod (P : ℕ))) z ((-s : ℤ) : ZMod (P : ℕ))) ≤
        ∑ v, A.distance P (u v) (z v))
    (E' : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (couple : A.coupled ((P : ℕ) ^ n) (undo Z α γ s) E' p) :
    A.distance P (A.reduce P (L.scale (k : ℝ≥0)⁻¹ y)) (S.ζ P E' a) ≤
      (k * e + b) / k + √(2 * (weightedMoment n S.κ (fun j => a (α, j)) -
        weightedMoment n S.κ (fun j => a (γ, j)) + S.exchangeError k (∑ q, (a q : ℝ))) / k) := by
  letI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  obtain ⟨E, hE, rfl⟩ := coupled_preimage h ne s couple
  have law := exchange _ (S.exchange P hp α γ a k ne hint hmin)
  rw [L.reduce_scale, ← model.scale_eq P]
  have atPoint : ((-s : ℤ) : ZMod (P : ℕ)) * residue P (1 : ZMod ((P : ℕ) ^ n)) =
      residue P ((-s : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    simpa only [Int.cast_one, mul_one] using
      (show ((-s : ℤ) : ZMod (P : ℕ)) * residue P ((1 : ℤ) : ZMod ((P : ℕ) ^ n)) =
        residue P ((-s : ℤ) : ZMod ((P : ℕ) ^ n)) by rw [residue_integer hn, residue_integer hn,
          Int.cast_one, mul_one])
  have bound := indexed_estimate (e₀ := e) (b := b) cone (localComposition_of_coordinates h) I
    (model.witness_rules S hp) ne law hk hE.1
    (fun v => (N v : ZMod ((P : ℕ) ^ n))) 1 ((-s : ℤ) : ZMod ((P : ℕ) ^ n))
    ((-s : ℤ) : ZMod (P : ℕ)) (by simpa only [residue_integer hn] using inj)
    isUnit_one atPoint u (A.reduce P y)
    (fun v => nodes v _ (coupled_add h ne (N v) hE))
    (by simpa only [residue_integer hn] using output)
    (by simpa only [residue_integer hn] using stable)
  simpa only [one_mul] using bound.2.1

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
