/- Reading edition
Bounds the size of a set of elements of U pairwise distinct modulo P by the relative
index, and finds a set whose generated subgroup attains that index exactly.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH

namespace Deduction2.ZetaDivisibility.CoverStatement

noncomputable section

variable {G : Type*} [CommGroup G]

theorem card_le_index_of_distinct_cosets (P U : Subgroup G) (hfin : (P.subgroupOf U).index ≠ 0)
    (F : Finset G) (hFSubset2 : ∀ u ∈ F, u ∈ U) (hF : ∀ u ∈ F, ∀ v ∈ F, u * v⁻¹ ∈ P → u = v) :
    F.card ≤ (P.subgroupOf U).index := by
  classical
  have : Finite (U ⧸ P.subgroupOf U) := Nat.finite_of_card_ne_zero hfin
  let f : F → U ⧸ P.subgroupOf U := fun u => ((⟨u.1, hFSubset2 u.1 u.2⟩ : U) : U ⧸ P.subgroupOf U)
  have hf : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    simp only [f, QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
      Subgroup.coe_inv] at h
    have h' : b * a⁻¹ ∈ P := by rwa [mul_comm]
    exact Subtype.ext (hF b hb a ha h').symm
  have h1 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  exact h1

theorem exists_finset_closure_index_eq (P U : Subgroup G) (hfin : (P.subgroupOf U).index ≠ 0) :
    ∃ F : Finset G, (∀ u ∈ F, u ∈ U) ∧
      Nat.card (Subgroup.closure (F : Set G) ⧸
        P.subgroupOf (Subgroup.closure (F : Set G))) = (P.subgroupOf U).index := by
  classical
  have : Finite (U ⧸ P.subgroupOf U) := Nat.finite_of_card_ne_zero hfin
  have : Fintype (U ⧸ P.subgroupOf U) := Fintype.ofFinite _
  let F : Finset G := Finset.univ.image (fun q : U ⧸ P.subgroupOf U => ((Quotient.out q : U) : G))
  have hFSubset2 : ∀ u ∈ F, u ∈ U := by
    intro u hu
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hu
    exact (Quotient.out q).2
  refine ⟨F, hFSubset2, ?_⟩
  have hV : Subgroup.closure (F : Set G) ≤ U := (Subgroup.closure_le U).mpr hFSubset2
  let φ : Subgroup.closure (F : Set G) →* U ⧸ P.subgroupOf U :=
    (QuotientGroup.mk' (P.subgroupOf U)).comp (Subgroup.inclusion hV)
  have hsurj : Function.Surjective φ := by
    intro q
    have hq : ((Quotient.out q : U) : G) ∈ Subgroup.closure (F : Set G) :=
      Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩))
    refine ⟨⟨_, hq⟩, ?_⟩
    show ((Subgroup.inclusion hV ⟨_, hq⟩ : U) : U ⧸ P.subgroupOf U) = q
    have : (Subgroup.inclusion hV ⟨_, hq⟩ : U) = Quotient.out q := Subtype.ext rfl
    rw [this]
    exact QuotientGroup.out_eq' q
  have hKerEqSubgroupOf : φ.ker = P.subgroupOf (Subgroup.closure (F : Set G)) := by
    ext x
    simp [φ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  rw [← hKerEqSubgroupOf]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv

end

end Deduction2.ZetaDivisibility.CoverStatement
