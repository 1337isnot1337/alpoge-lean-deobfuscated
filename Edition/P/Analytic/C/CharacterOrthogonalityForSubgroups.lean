/- Reading edition
For a finite abelian group, counts its complex characters and computes the sum of ψ(g)
over characters trivial on a subgroup, giving the index when g lies in it and zero
otherwise.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH

namespace Deduction2
namespace Chebotarev



noncomputable section

variable {G : Type} [Group G] [Finite G]

theorem card_characters_eq (hab : ∀ a b : G, a * b = b * a) :
    ((Set.finite_univ : (Set.univ : Set (G →* ℂˣ)).Finite).toFinset).card = Nat.card G := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  rw [← Set.ncard_eq_toFinset_card _ Set.finite_univ, Set.ncard_univ]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ

open scoped Classical in
theorem sum_characters_trivial_on_subgroup (hab : ∀ a b : G, a * b = b * a) (I : Subgroup G) (g : G) :
    ∑ ψ ∈ (Set.finite_univ : (Set.univ : Set (G →* ℂˣ)).Finite).toFinset,
      (if ∀ x ∈ I, ψ x = 1 then ((ψ g : ℂˣ) : ℂ) else 0) =
    if g ∈ I then ((Nat.card G / Nat.card I : ℕ) : ℂ) else 0 := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  set s := (Set.finite_univ : (Set.univ : Set (G →* ℂˣ)).Finite).toFinset with hsDef2
  have hs : ∀ ψ, ψ ∈ s := fun ψ => by simp [s]
  split_ifs with hg
  · have hTermEq : ∀ ψ ∈ s, (if ∀ x ∈ I, ψ x = 1 then ((ψ g : ℂˣ) : ℂ) else 0) =
        if ∀ x ∈ I, ψ x = 1 then (1 : ℂ) else 0 := by
      intro ψ _
      by_cases h : ∀ x ∈ I, ψ x = 1
      · rw [ite_eq_left h, ite_eq_left h, h g hg, Units.val_one]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [Finset.sum_congr rfl hTermEq, Finset.sum_boole]
    congr 1
    have hKerCard : Nat.card (MonoidHom.domRestrictHom I ℂˣ).ker = Nat.card (G ⧸ I) :=
      CommGroup.card_domRestrictHom_ker (M := ℂ) I
    have hcard : (s.filter fun ψ => ∀ x ∈ I, ψ x = 1).card =
        Nat.card (MonoidHom.domRestrictHom I ℂˣ).ker := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun ψ => ?_)
      simp only [Finset.mem_coe, Finset.mem_filter, hs, true_and, MonoidHom.mem_ker]
      constructor
      · intro h
        ext x
        simp [h x x.2]
      · intro h x hx
        have := DFunLike.congr_fun h ⟨x, hx⟩
        simpa using this
    rw [hcard, hKerCard, I.card_eq_card_quotient_mul_card_subgroup]
    exact (Nat.mul_div_cancel _ Nat.card_pos).symm
  · have hex : ¬ ∀ φ : G →* ℂˣ, (∀ y ∈ I, φ y = 1) → φ g = 1 := by
      rw [CommGroup.forall_monoidHom_apply_eq_one_iff]
      exact hg
    push Not at hex
    obtain ⟨charWitness, hTrivOnI, hPhiBound4⟩ := hex
    set f : (G →* ℂˣ) → ℂ := fun ψ => if ∀ x ∈ I, ψ x = 1 then ((ψ g : ℂˣ) : ℂ) else 0 with hfDef
    have hf : ∀ ψ, f (charWitness * ψ) = (charWitness g : ℂ) * f ψ := by
      intro ψ
      have hP : (∀ x ∈ I, (charWitness * ψ) x = 1) ↔ (∀ x ∈ I, ψ x = 1) := by
        refine forall₂_congr fun x hx => ?_
        simp [hTrivOnI x hx]
      by_cases h : ∀ x ∈ I, ψ x = 1
      · simp only [f, ite_eq_left (hP.2 h), ite_eq_left h, MonoidHom.mul_apply, Units.val_mul]
      · simp only [f, ite_eq_right (mt hP.1 h), ite_eq_right h, mul_zero]
    have key : (charWitness g : ℂ) * ∑ ψ ∈ s, f ψ = ∑ ψ ∈ s, f ψ := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun ψ => charWitness * ψ) (fun ψ => charWitness⁻¹ * ψ) (fun ψ _ => hs _)
        (fun ψ _ => hs _) (fun ψ _ => by simp) (fun ψ _ => by simp) (fun ψ _ => (hf ψ).symm)
    have hNeOne : (charWitness g : ℂ) ≠ 1 := by
      intro h
      exact hPhiBound4 (Units.val_eq_one.mp h)
    have h2 : ((charWitness g : ℂ) - 1) * ∑ ψ ∈ s, f ψ = 0 := by
      rw [sub_mul, key, one_mul, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hNeOne)

end

end Chebotarev
end Deduction2
