/- Reading edition
P.M39229 · What follows when the height inequality has computable constants?

HeightFunctions.IsEffective says that EliminationBound e C (P.M78463, described in P.M82562)
holds for some computable functions e and C. It is a hypothesis here. The last theorem (source
lines 32–37) derives two statements about all period lattices Λ of abelian varieties A over
number fields K with [K : ℚ] ≤ n, |disc K| ≤ n, dim A ≤ n and good reduction at the places above
primes p > n:
  ComputablePeriodPresentations. There is a computable H such that each Λ has Ω and an invertible
  N as in P.M11919: N z ∈ Λ implies z ∈ L(Ω), and z ∈ L(Ω) implies (H n)! N z ∈ Λ. The theta
    vector of Ω at level 8 is proportional to a vector over a number field. Its projective
    multiplicative height and the field degree are at most H n. The quotients of the theta
    constants are roots of nonzero polynomials from a computable list R n.
  FinitelyManyPeriodLattices. Up to invertible complex linear maps there are at most B n lattices
    Λ in each dimension, for a computable B.

1. P.M38581 turns the hypothesis into computable M and C with UniformThetaHeightBound M C (line
   33).
2. The lattice quotient (lines 34–35). P.M29779 and P.M69945 give the fields, and P.M42683 then bounds the
   number of principal polarizations. P.M98207 and P.M85154 give the other two hypotheses of the
   first theorem of P.M85304. It gives Ω and N with (P n)! L(Ω) ⊆ N⁻¹Λ ⊆ L(Ω) for a computable P.
   Thus (P n)! annihilates the quotient, whose order divides ((P n)!)^(2g).
3. The heights (lines 16–30 and 36). P.M48846 uses the same parameter to bound K and A and
   to specify a factorial annihilating the quotient. Apply it at n + P n, since (P n)! divides
   (n + P n)!. The sum H (n + P n) + P n is then a common bound.
4. The number of lattices (line 37) comes from the second theorem of P.M85304 and from P.M60084.

P.M82562 needs no computable constants, but there the dimension and the degree of K are bounded
by a fixed b. Here they may grow with n.

Here good reduction means that inertia at a place above p fixes the prime-to-p torsion
(P.M77920 114–121).
-/

import P.Periods.C.ComputablePeriodLatticePresentations
import P.Periods.I.IsogenyIndexAndLatticeFiniteness
import P.Periods.T.ThetaHeightBoundsForPolarizationClasses
import P.Periods.F.FourfoldPeriodFieldDegreeBounds
import P.Periods.E.EffectiveEightfoldPeriodLatticeTransfer
import P.Periods.C.CountingPeriodLatticesFromThetaHeights
import P.Periods.C.ComputableDivisibleThetaLevels
import P.Periods.C.ComputableBoundsFromFourfoldBlocks
import P.Periods.C.ComputableEndomorphismIdempotentBound
import P.Periods.E.EffectiveThetaHeightBoundTransfer

namespace PeriodLatticeRealization

open Matrix

theorem computable_period_presentations_of_bounds (p : UniformIsogenyIndexBound) (q : ComputableFixedThetaBounds) : ComputablePeriodPresentations := by
  obtain ⟨P, hP, p⟩ := p
  obtain ⟨H, R, hH, hR, q⟩ := q
  refine ⟨fun n => H (n + P n) + P n, fun n => R (n + P n), by fun_prop, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, N, s, d, a, b⟩ := p n K A σ U t u hK hA good x
  replace b (k) (z) (hz : z ∈ periodLattice3 Ω) : (k + P n).factorial • N *ᵥ z ∈ u.ker := by
    obtain ⟨c, e⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (P n) k)
    rw [e, mul_nsmul]
    exact nsmul_mem (b z hz) c
  obtain ⟨⟨L, _, i, y, κ, e, deg, ht⟩, hSpec⟩ := q (n + P n) K A σ U t u Ω N
    ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩ (hA.trans le_self_add)
    (fun w E c => good w E (le_self_add.trans_lt c)) x s d (fun z o => (a z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (b n _ ⟨m, rfl⟩)
  exact ⟨Ω, N, s, d, a, b _, ⟨L, ‹_›, i, y, κ, e, deg.trans le_self_add, ht.trans (Nat.cast_le.2 le_self_add)⟩, hSpec⟩

theorem tangent_implies_period_presentations : TangentImpliesPeriodPresentations := fun h =>
  have ⟨_, _, hM, hC, h, level⟩ := exists_computable_divisible_levels h
  have p := uniform_isogeny_index_bound_of_components (effective_bound_of_theta_height_data (fourfold_field_bound_of_transfer effective_eightfold_lattice_transfer) hM hC h level)
    generatedBySmallTrace_of_finite idempotent_bounded
  ⟨computable_period_presentations_of_bounds p (effective_bound_of_period_transfer effective_fixed_period_transfer hM hC h),
    finitely_many_period_lattices p (chart_counting_of_fixed_transfer effective_fixed_period_transfer hM hC h level)⟩

end PeriodLatticeRealization
