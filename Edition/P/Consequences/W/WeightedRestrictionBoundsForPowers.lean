/- Reading edition
Derives weighted coefficient restrictions for polynomial powers from restrictions on the
original coefficients and an exponential bound on support size.
-/

module
public import P.Consequences.L.LocalBoundsPipelineStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2

private lemma pow_mem_zero_weight2 {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : LeveledWeightedFiltration R M L)
    {a : R} {ρ : ℝ} {l : ℕ} (ha : a ∈ S.V 0 ρ l) (p : ℕ) : a ^ p ∈ S.V 0 (p * ρ) (p * l) := by
  induction p with
  | zero => simpa using S.one_mem
  | succ p ih =>
    have h := S.mul_mem 0 0 (p * ρ) ρ (p * l) l (a ^ p) a ih ha
    rw [add_zero] at h
    rw [pow_succ]
    convert h using 2 <;> push_cast <;> ring

theorem weighted_restriction_pow : PowerCoeffLocalBound := by
  intro _ hc F M J A _ _ _ L S wt u H ρ l n p hcard hcoeff β
  obtain ⟨S', -, -, hBounds2, hout⟩ := hc F M L S n J wt
  have hmem : segmentPoint u H ∈ S'.V 0 ρ (l + n) :=
    hBounds2 0 ρ l (segmentPoint u H) (fun β => by simpa using hcoeff β) hcard
  have hPowBound8 : segmentPoint u (H ^ p) ∈ S'.V 0 (p * ρ) (p * (l + n)) := by
    simpa [segmentPoint, map_pow] using pow_mem_zero_weight2 S' hmem p
  simpa using hout 0 (p * ρ) (p * (l + n)) (segmentPoint u (H ^ p)) hPowBound8 β

end ArithmeticResults.Curves2
