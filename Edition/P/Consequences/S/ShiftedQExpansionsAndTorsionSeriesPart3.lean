/- Reading edition
Defines convergence of shifted q-expansions and constructs explicit power series indexed
by a residue vector using roots of unity and finite coefficient sums.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Complex

def hasShiftedQExpansion (p A : ℕ) (f : ℍ → ℂ) (φ : PowerSeries ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun n => PowerSeries.coeff n φ * Function.Periodic.qParam p τ ^ n)
    (Function.Periodic.qParam p τ ^ A * f τ)

noncomputable def torsionCoordinateSeries (p a : ℕ) (w : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun N =>
    (if N = 0 then 1 / 12 + (if a = 0 then w / (1 - w) ^ 2 else 0) else 0) +
    (if 0 < a ∧ a ∣ N ∧ 0 < N then ((N / a : ℕ) : ℂ) * w ^ (N / a) else 0) +
    ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (k : ℂ) *
      ((if p * n * k + k * a = N then w ^ k else 0) +
        (if p * n * k = N + k * a then w⁻¹ ^ k else 0) -
        (if p * n * k = N then 2 else 0))

noncomputable def torsionVectorSeries (p : ℕ) [NeZero p] (v : Fin 2 → ZMod p) : PowerSeries ℂ :=
  torsionCoordinateSeries p (v 1).val (rootOfUnity p ^ (v 0).val)⁻¹

end ArithmeticResults
