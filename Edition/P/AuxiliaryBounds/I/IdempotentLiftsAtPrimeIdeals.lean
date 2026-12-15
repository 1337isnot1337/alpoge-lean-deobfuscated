/- Reading edition
Packages a sequence of approximate idempotents congruent to one modulo powers of a prime
ideal and vanishing at other primes over P, with residue degree and placement data, and
shows complements remain idempotent sequences.
-/

module
public import P.AuxiliaryBounds.R.ResidueLiftOfSubobjectsViaIdempotents
public import P.ZeroEstimates.U.UnramifiedPrimeFactorization
public import P.Auxiliary.D.DeterminantPadicValuationOfMatrixMaps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

structure PrimeIdempotentData (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) where
  ε : ℕ → 𝓞 L
  hε : IsApproxIdempotentSeq P ε
  hkAux4 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N
  hε0 : ∀ (N : ℕ) (ideal2 : Ideal (𝓞 L)), ideal2.IsPrime → ((P : ℕ) : 𝓞 L) ∈ ideal2 → ideal2 ≠ 𝔓 → ε N ∈ ideal2 ^ N
  u : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  u' : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  hu : IsIdempotentFamily2 (h.A.pl P).T h.ω ε u
  hu' : IsIdempotentFamily2 (h.A.pl P).T h.ω (fun N => 1 - ε N) u'
  hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ residueDegree2 L P 𝔓
  placeData : ScalarStableDescent (h.A.pl P).T h.ω P 𝔓 u (residueDegree2 L P 𝔓)
  a : placeData.T'.GroupAction2 (finiteRenamingGroup CoordSlot)
  ha : ∀ (g : finiteRenamingGroup CoordSlot) {κ : Type} [Fintype κ], ∀ S ∈ placeData.T'.C κ,
    placeData.J κ (a.app g S) = (h.A.localAction P).app g (placeData.J κ S)

theorem isIdempotentSeq_one_sub {O : Type} [CommRing O] {P : ℕ} {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε) :
    IsApproxIdempotentSeq P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · have h1 : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
    rw [h1]
    exact (hε N).1
  · have h2 : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
    rw [h2]
    exact neg_mem (hε N).2

theorem PrimeIdempotentData.nonempty_of_card_le2 {P : Nat.Primes} (hP : Good L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hPMem2 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) : Nonempty (h.PrimeIdempotentData P 𝔓) := by
  obtain ⟨ε, hε, hkAux4, hε0⟩ := exists_approxIdempotentSeq_of_prime hP 𝔓 hPMem2
  obtain ⟨val, hValSpec, hValIdeal⟩ := exists_valuation_prime_eq_one hP 𝔓 hPMem2
  obtain ⟨hf, hcard⟩ := residueDegree_pos_and_card_quotient (L := L) 𝔓 hPMem2
  obtain ⟨u, hu⟩ := exists_idempotentFamily (h.A.pl P).T h.ω (h.A.place_tree_compatible P) hε
  obtain ⟨u', hu'⟩ := exists_idempotentFamily (h.A.pl P).T h.ω (h.A.place_tree_compatible P) (isIdempotentSeq_one_sub hε)
  obtain ⟨placeData, -⟩ := exists_placeData_with_val (h.A.pl P).T h.ω (h.A.place_tree_compatible P) hε 𝔓 val hValSpec hValIdeal hkAux4 hε0 hu
    (residueDegree2 L P 𝔓) hf hcard (fun p hp => AuxiliaryTheory.SubmoduleGrowthTheory.rel_base_map_eq_padicValInt_det h.A P hp)
  obtain ⟨a, ha⟩ := exists_restricted_groupAction (h.A.place_tree_compatible P) hε hu placeData (h.A.localAction P)
  exact ⟨⟨ε, hε, hkAux4, hε0, u, u', hu, hu', hcard, placeData, a, ha⟩⟩

end Ext

end ZeroEstimates.Field
