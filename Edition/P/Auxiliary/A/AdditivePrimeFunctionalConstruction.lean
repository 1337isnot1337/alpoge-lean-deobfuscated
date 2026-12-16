/- Reading edition
For additive diagonally normalized J and primes P, log-weighted selection builds
additive normalized Δ from subadditive doubling q keeping prime axioms and defect bound.
-/

module

public import P.Auxiliary.S.SchemeUltralimitsAndPrimeAxioms
import P.Auxiliary.W.WeightedAdditiveFunctionalSelection
import P.Auxiliary.T.TransportEntropyBoundSubmonoid
import P.Auxiliary.T.TransferOfLocalSchemeAxioms

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

open SchemeFunctionalExtension in
theorem exists_additive_prime_functionals (I : Finset BinaryIndex) (E : Finset ℝ) (J : Functional BinaryIndex)
    (hAddJ : IsSumAdditive I E J)
    (hdiag : IsDiagonalNormalized I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → Functional BinaryIndex)
    (hq : ∀ ℓ ∈ P, LocalPrimeAxioms I E (q ℓ) J ℓ ∧ IsSumSubadditive I E (q ℓ) ∧ IsDoubling I E (q ℓ))
        (hDefectBound : HasDefectEntropyBound I E J P q) :
    ∃ Δ : ℕ → Functional BinaryIndex, (∀ ℓ ∈ P, LocalPrimeAxioms I E (Δ ℓ) J ℓ ∧ IsSumAdditive I E (Δ ℓ) ∧
        IsDiagonalNormalized I E (Δ ℓ)) ∧
      HasDefectEntropyBound I E J P Δ := by
  classical
  have hw : ∀ ℓ : P, 0 < Real.log (ℓ : ℕ) := fun ℓ => Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  have hW : ∑ ℓ : P, Real.log (ℓ : ℕ) = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ => Real.log ℓ
  have hmono : ∀ ℓ : P, IsSchemeMonotone I E (q ℓ) := fun ℓ => (hq ℓ ℓ.2).1.mono
  have hDiagBound : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x : ρ → PartitionPath BinaryIndex} (hx : ∀ j,
      Local2 I E (x j)) (β : ρ → ℝ),
      (SchemeFunctionalExtension.mkSchemeClass (is_standard_diagonal hx β), (∑ ℓ : P, Real.log (ℓ : ℕ)) * ∑ j, β j) ∈
        entropyBoundSubmonoid hAddJ hdiag (∑ ℓ ∈ P, Real.log ℓ) ∧ ∀ ℓ : P, q ℓ (PathScheme.diagonal x β) ≤ ∑ j, β j := fun hx β =>
    ⟨⟨⟨is_standard_diagonal hx β⟩, rfl, hW ▸ admissible_entropy_bound_diagonal hdiag hx β⟩,
      fun ℓ => ((hq ℓ ℓ.2).1.le _ (is_standard_diagonal hx β)).trans_eq (hdiag _ β hx)⟩
  obtain ⟨D, hrel, hB⟩ := exists_weighted_additive_of_common (B := entropyBoundSubmonoid hAddJ hdiag (∑ ℓ ∈ P, Real.log ℓ)) hw
    (fun ℓ => classFunctional (q ℓ))
    (fun ℓ a b => a.inductionOnRepresentative fun hs => b.inductionOnRepresentative fun ht => by
      rw [class_add_class, class_functional_mk (hmono ℓ), class_functional_mk (hmono ℓ), class_functional_mk (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.1 _ _ hs ht)
    (fun ℓ a => a.inductionOnRepresentative fun hs => by
      rw [class_add_class, class_functional_mk (hmono ℓ), class_functional_mk (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.inductionOnRepresentative fun hs => by
      obtain ⟨x, β, hx, h⟩ := SchemeFunctionalExtension.exists_diagonal_translation_bound hs
      exact ⟨_, _, (hDiagBound hx β).1, fun ℓ => (class_functional_mk (hmono ℓ) _).trans_le ((hDiagBound hx β).2 ℓ),
        fun ℓ => h _ (hmono ℓ)⟩)
    (by
      rintro ⟨_, r⟩ ⟨a, rfl, h⟩
      refine (defect_entropy_bound_iff_admissible.1 hDefectBound _ a.valid r h).trans_eq ?_
      rw [← sum_coe_sort P]
      exact sum_congr rfl fun ℓ _ => by rw [class_functional_mk (hmono ℓ)])
  let D' : ℕ → SchemeClass I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD : ∀ ℓ : P, D' ℓ = D ℓ := fun ℓ => dite_eq_left ℓ.2
  refine ⟨fun ℓ => schemeFunctional (D' ℓ), fun ℓ hℓ => ?_, defect_entropy_bound_iff_admissible.2 fun s hs r hr => ?_⟩
  · beta_reduce
    rw [hD ⟨ℓ, hℓ⟩]
    refine ⟨scheme_functional_local_prime_axioms (hrel _) (hq ℓ hℓ).1 (hq ℓ hℓ).2.1, scheme_functional_sum_additive _, fun x β hx => ?_⟩
    refine (scheme_functional_apply _ (is_standard_diagonal hx β)).trans (eq_of_weighted_sum_ge_upper_bound hw (fun ℓ =>
        ?_) (hB _ (hDiagBound hx β).1) _)
    rw [← scheme_functional_apply (D ℓ) (is_standard_diagonal hx β)]
    exact (scheme_functional_le_of_subadditive (hrel ℓ) (hmono ℓ) (hq ℓ ℓ.2).2.1 (is_standard_diagonal hx β)).trans
        ((hDiagBound hx β).2 ℓ)
  · refine (hB (SchemeFunctionalExtension.mkSchemeClass hs, r) ⟨⟨hs⟩, rfl, hr⟩).trans_eq ?_
    rw [← sum_coe_sort P]
    exact sum_congr rfl fun ℓ _ => by rw [hD, scheme_functional_apply _ hs]

end AuxiliaryTheory.PlanarValuation
