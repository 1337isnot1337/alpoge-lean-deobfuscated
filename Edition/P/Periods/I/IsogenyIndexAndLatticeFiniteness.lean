/- Reading edition
P.M85304 · How do three bounds control the exponent of a lattice quotient?

For a number n consider the period lattices Λ of all abelian varieties A over number fields K
with [K : ℚ] ≤ n, |disc K| ≤ n, dim A ≤ n and good reduction at the places above primes p > n.
This is HoldsForBoundedPeriodLattices n. L(Ω) is the lattice of all Ω m + m' with m, m' integral.

The first theorem (source lines 21–34) gives a computable function H. For every such Λ in ℂ^g
there are Ω, symmetric with positive definite imaginary part, and an invertible complex matrix N,
both of size g = dim A, such that
  N z ∈ Λ implies z ∈ L(Ω),    and z ∈ L(Ω) implies (H n)! N z ∈ Λ.
It assumes three statements, each with its own computable function:
  C  UniformPolarizationFiniteness (P.M42683),
  S  SmallTraceGenerationBound (P.M98207),
  F  IdempotentSplittingBound (P.M85154).

1. C gives a matrix W of size 8g such that Λ is a direct summand of L(W), in the sense of
   IsSiegelLatticeEmbedding. P.M40100 gives the matrix j for multiplication by i, with the
   principal polarization −J, where J is as in P.M40100 (lines 26–27). C also says that four
   copies of j satisfy FinitelyManyPolarizations with the number C n.
2. The size of j is 16g ≤ 16n. Put t = C n + 16n, which is at least this size and at least C n.
   By S, some nonzero multiple of each element of End(j) is a sum of elements ±T of End(j) with
   trace(T E⁻¹ Tᵀ E) ≤ S t, where E = −J (lines 31–32).
3. For an integral idempotent e in End(j), F supplies an alternating integral form G with
   G e = G. If G x is integral then k e x is integral for k = (F (S t + 16n))! (P.M65233 26–28).
   P.M27224 applies this to the projection onto the summand Λ to obtain Ω and N (lines 33–34).
So H n = F (S (C n + 16n) + 16n), as in line 25. Lines 10–19 allow the polarization count and
the trace bound in steps 1 and 2 to increase. The inclusions above mean that (H n)! annihilates
L(Ω)/N⁻¹Λ. The order of the quotient can be larger than its exponent.

The second theorem (lines 36–55) assumes the conclusion of the first and, from P.M60084,
HasComputableLatticeCount. That counts, up to invertible complex linear maps, the lattices Λ with
data bounded by n for which Ω and N with n! in place of (H n)! are already known. Put n' = n + H
n. The conditions on K and A become weaker when n is replaced by n', and (H n)! divides n'!. So
every Λ above is counted at n', and B n' classes in each dimension are enough, for a computable
function B. For g > n the set is empty.

P.M39229 combines both theorems. P.M11919 uses lines 15–19.

Here good reduction means that inertia at a place above p fixes the prime-to-p torsion
(P.M77920 114–121).
-/

import P.Periods.P.PolarizationsOnPeriodLatticeRetracts
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules

namespace PeriodLatticeRealization

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

theorem FinitelyManyPolarizations.mono (h : FinitelyManyPolarizations j N) (le : N ≤ k) : FinitelyManyPolarizations j k := by
  intro F hF
  obtain ⟨a, b, ne, h⟩ := h (fun i => F (i.castLE (Nat.succ_le_succ le))) fun i => hF _
  exact ⟨_, _, fun h => ne (Fin.castLE_injective _ h), h⟩

theorem GeneratedBySmallTrace.mono (h : GeneratedBySmallTrace j E t) (le : t ≤ k) : GeneratedBySmallTrace j E k := by
  intro T hT
  obtain ⟨n, hn, h⟩ := h T hT
  refine ⟨n, hn, AddSubgroup.closure_mono (fun S hS => ?_) h⟩
  exact ⟨hS.1, hS.2.trans (by exact_mod_cast le)⟩

theorem uniform_isogeny_index_bound_of_components (c : UniformPolarizationFiniteness) (s : SmallTraceGenerationBound) (f : IdempotentSplittingBound) : UniformIsogenyIndexBound := by
  obtain ⟨C, hC, c⟩ := c
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨F, hF, f⟩ := f
  refine ⟨fun n => F (S (C n + 16 * n) + 16 * n), by fun_prop, fun n K _ A σ U t u hK hd good hu => ?_⟩
  obtain ⟨Ω, fac, hOmega⟩ := c n K A σ U t u hK hd good hu
  obtain ⟨j, hj, pr⟩ := exists_polarized_complex_structure fac.1
  have card : Fintype.card (Fin (8 * AbelianVarietyGalois.dim A) ⊕ Fin (8 * AbelianVarietyGalois.dim A)) ≤ 16 * n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have span := s _ j _ (C n + 16 * n) (card.trans (Nat.le_add_left _ _)) pr
    ((hOmega j hj).mono (Nat.le_add_right _ _))
  exact fac.exists_bounded_period_realization hj (Nat.factorial_ne_zero _)
    (f _ j _ _ (card.trans (Nat.le_add_left _ _)) pr (span.mono (Nat.le_add_right _ _)))

theorem finitely_many_period_lattices (p : UniformIsogenyIndexBound) (c : HasComputableLatticeCount) : FinitelyManyPeriodLattices := by
  obtain ⟨H, hH, p⟩ := p
  obtain ⟨B, hB, c⟩ := c
  have ex : ∀ n g, ∃ S : Finset (AddSubgroup (Fin g → ℂ)), S.card ≤ B (n + H n) ∧ (g ≤ n →
      ∀ Λ, IsArithmeticallyBoundedPeriodLattice (n + H n) Λ → ∃ Λ' ∈ S, ComplexLinearlyEquivalent Λ Λ') := by
    intro n g
    by_cases h : g ≤ n
    · obtain ⟨S, h1, h2⟩ := c (n + H n) g (h.trans (Nat.le_add_right _ _))
      exact ⟨S, h1, fun _ => h2⟩
    · exact ⟨∅, Nat.zero_le _, fun h' => absurd h' h⟩
  choose S card all using ex
  refine ⟨fun n => B (n + H n), by fun_prop, fun n => ⟨S n, card n, fun K _ A σ U t u hK hd good hu => ?_⟩⟩
  obtain ⟨Ω, N, sg, det, h1, h2⟩ := p n K A σ U t u hK hd good hu
  refine all n _ hd _ ⟨K, inferInstance, A, σ, U, t, u, Ω, N, rfl,
    ⟨hK.1.trans (Nat.le_add_right _ _), hK.2.trans (Nat.le_add_right _ _)⟩,
    fun w E h => good w E (lt_of_le_of_lt (Nat.le_add_right _ _) h), hu, sg, det, h1, fun z hz => ?_, rfl⟩
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (H n) n)
  have h3 : u ((H n).factorial • N *ᵥ z) = 0 := h2 z hz
  rw [map_nsmul] at h3
  rw [hq, mul_nsmul, h3, nsmul_zero]

end PeriodLatticeRealization
