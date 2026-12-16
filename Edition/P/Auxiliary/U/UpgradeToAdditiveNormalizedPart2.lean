/- Reading edition
Given local prime functionals that are subadditive and doubling with an entropy bound,
produces replacements that are sum additive and diagonally normalized while preserving the
local axioms and entropy bound.
-/

module

public import P.Auxiliary.S.SchemeFunctionalAxiomsPart2
import P.Auxiliary.W.WeightedAdditiveDominationFamily
import P.Auxiliary.I.ImportedBelowTransportBoundPart2
import P.Auxiliary.S.SchemeFunctionalComparisonLemmasPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

open ConeCover in
theorem exists_additive_prime_functionals (I : Finset BinaryIndex) (E : Finset ℝ) (J : Functional BinaryIndex) (hAddRelation : IsSumAdditive I E J)
    (hdiag : IsDiagonalNormalized I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → Functional BinaryIndex)
    (hq : ∀ ℓ ∈ P, LocalPrimeAxioms I E (q ℓ) J ℓ ∧ IsSumSubadditive I E (q ℓ) ∧ IsDoubling I E (q ℓ))
    (hFeasible : HasDefectEntropyBound I E J P q) :
    ∃ Δ : ℕ → Functional BinaryIndex, (∀ ℓ ∈ P, LocalPrimeAxioms I E (Δ ℓ) J ℓ ∧ IsSumAdditive I E (Δ ℓ) ∧ IsDiagonalNormalized I E (Δ ℓ)) ∧
      HasDefectEntropyBound I E J P Δ := by
  classical
  have hm : ∀ ℓ ∈ P, IsSchemeMonotone I E (q ℓ) := fun ℓ h => (hq ℓ h).1.mono
  set W : ℝ := ∑ ℓ : P, Real.log ((ℓ : ℕ) : ℝ)
  have hW : W = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ : ℕ => Real.log ℓ
  have hw : ∀ ℓ : P, 0 < Real.log ((ℓ : ℕ) : ℝ) := fun ℓ =>
    Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  obtain ⟨D, hD, hB⟩ := exists_weighted_additive_of_common (B := entropyBoundSubmonoid hAddRelation hdiag W) hw
    (fun ℓ => classFunctional (q ℓ))
    (fun ℓ a b => a.indicator2 fun hs => b.indicator2 fun hs' => by
      simpa only [class_add_class, class_functional_mk (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.1 _ _ hs hs')
    (fun ℓ a => a.indicator2 fun hs => by
      simpa only [class_add_class, class_functional_mk (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.indicator2 fun hs => by
      obtain ⟨x, β, hx, hrel⟩ := ConeCover.exists_nat_cutoff_of_le_atTop hs
      refine ⟨ConeCover.weightLevelSet (is_standard_diagonal hx β), ∑ j, β j,
        ⟨⟨is_standard_diagonal hx β⟩, rfl, imported_below_diagonal hdiag hx β⟩, fun ℓ => ?_, fun ℓ => hrel _ (hm ℓ ℓ.2)⟩
      rw [class_functional_mk (hm ℓ ℓ.2)]
      exact ((hq ℓ ℓ.2).1.le _ (is_standard_diagonal hx β)).trans_eq (hdiag x β hx))
    (fun x hx => by
      obtain ⟨a, ha, h⟩ := hx
      rw [ha]
      exact (defect_entropy_bound_iff_imported.1 hFeasible a.s a.valid x.2 (hW ▸ h)).trans_eq ((sum_coe_sort P _).symm.trans
        (sum_congr rfl fun ℓ _ => by rw [class_functional_mk (hm ℓ ℓ.2)])))
  let D' : ℕ → SchemeClass I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD' : ∀ ℓ (h : ℓ ∈ P), D' ℓ = D ⟨ℓ, h⟩ := fun ℓ h => dite_eq_left h
  have hΔ : ∀ ℓ ∈ P, ∀ a b c, IsTranslationBound (classFunctional (q ℓ)) a b c → D' ℓ a ≤ D' ℓ b + c := fun ℓ h =>
    hD' ℓ h ▸ hD ⟨ℓ, h⟩
  have hS : HasDefectEntropyBound I E J P fun ℓ => schemeFunctional (D' ℓ) := defect_entropy_bound_iff_imported.2 fun s hs r hr =>
    (hB (ConeCover.weightLevelSet hs, r) ⟨⟨hs⟩, rfl, hW ▸ hr⟩).trans_eq ((sum_congr rfl fun ℓ _ => by
      rw [scheme_functional_apply _ hs, hD' ℓ ℓ.2]).trans (sum_coe_sort P fun ℓ => Real.log ℓ * schemeFunctional (D' ℓ) s))
  refine ⟨_, fun ℓ h => ⟨localPrimeAxioms_of (hΔ ℓ h) (hq ℓ h).1 (hq ℓ h).2.1, scheme_functional_sum_additive _,
    fun x β hx => ?_⟩, hS⟩
  have hd := is_standard_diagonal hx β
  refine eq_of_weighted_sum_ge_upper_bound hw (t := fun ℓ : P => schemeFunctional (D' ℓ) (PathScheme.diagonal x β)) (fun ℓ => ?_) ?_ ⟨ℓ, h⟩
  · exact ((scheme_functional_le_of_subadditive (hΔ ℓ ℓ.2) (hm ℓ ℓ.2) (hq ℓ ℓ.2).2.1 hd).trans
      ((hq ℓ ℓ.2).1.le _ hd)).trans_eq (hdiag x β hx)
  · exact (defect_entropy_bound_iff_imported.1 hS _ hd (W * ∑ j, β j) (hW ▸ imported_below_diagonal hdiag hx β)).trans_eq
      (sum_coe_sort P _).symm

end AuxiliaryTheory.PlanarValuation
