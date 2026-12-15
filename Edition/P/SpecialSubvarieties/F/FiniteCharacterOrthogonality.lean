/- Reading edition
Shows that characters of a finite group take values of absolute value one with conjugate
equal to the inverse value, and proves orthogonality for characters trivial on a subgroup
of an abelian group.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain

noncomputable section

theorem norm_char_eq_one2 {G : Type} [Group G] [Finite G] (ψ : G →* ℂˣ) (g : G) :
    ‖((ψ g : ℂˣ) : ℂ)‖ = 1 := by
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h1 : ((ψ g : ℂˣ) : ℂ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h1 hn

theorem conj_char_eq_char_inv {G : Type} [Group G] [Finite G] (ψ : G →* ℂˣ) (g : G) :
    (starRingEnd ℂ) ((ψ g : ℂˣ) : ℂ) = ((ψ g⁻¹ : ℂˣ) : ℂ) := by
  have hn : ‖((ψ g : ℂˣ) : ℂ)‖ = 1 := norm_char_eq_one2 ψ g
  rw [map_inv, Units.val_inv_eq_inv_val, Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  simp

open scoped Classical in
theorem sum_chars_trivial_on_subgroup {G : Type} [Group G] [Finite G] (hab : ∀ a b : G, a * b = b * a)
    (I : Subgroup G) (x : G) :
    ∑ ψ ∈ (Set.finite_univ : (Set.univ : Set (G →* ℂˣ)).Finite).toFinset,
        (if ∀ h ∈ I, ψ h = 1 then ((ψ x : ℂˣ) : ℂ) else 0) =
      if x ∈ I then (Nat.card (G ⧸ I) : ℂ) else 0 := by
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hab }
  let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  set s := (Set.finite_univ : (Set.univ : Set (G →* ℂˣ)).Finite).toFinset with hS6
  have hs : s = Finset.univ := Finset.eq_univ_of_forall (fun ψ => by simp [hS6])
  rw [hs]
  set P : (G →* ℂˣ) → Prop := fun ψ => ∀ h ∈ I, ψ h = 1 with hP
  have hmem : ∀ ψ : G →* ℂˣ, ψ ∈ (MonoidHom.domRestrictHom I ℂˣ).ker ↔ P ψ := by
    intro ψ
    rw [MonoidHom.mem_ker]
    constructor
    · intro h y hy
      have := DFunLike.congr_fun h ⟨y, hy⟩
      simpa using this
    · intro h
      ext ⟨y, hy⟩
      simp [h y hy]
  have hmul : ∀ χ ψ : G →* ℂˣ, P χ → (P (χ * ψ) ↔ P ψ) := by
    intro χ ψ hχ
    constructor
    · intro h y hy
      have h2 := h y hy
      rw [MonoidHom.mul_apply, hχ y hy, one_mul] at h2
      exact h2
    · intro h y hy
      rw [MonoidHom.mul_apply, hχ y hy, h y hy, one_mul]
  by_cases hx : x ∈ I
  · rw [if_pos hx]
    have hCharIndicatorEq : ∀ ψ : G →* ℂˣ, (if P ψ then ((ψ x : ℂˣ) : ℂ) else 0) = if P ψ then 1 else 0 := by
      intro ψ
      split_ifs with h
      · rw [h x hx, Units.val_one]
      · rfl
    refine (Finset.sum_congr rfl (fun ψ _ => hCharIndicatorEq ψ)).trans ?_
    rw [Finset.sum_boole]
    rw [← CommGroup.card_domRestrictHom_ker (M := ℂ) I]
    rw [Nat.card_congr (Equiv.subtypeEquivRight hmem), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  · rw [if_neg hx]
    have hex : ∃ χ : G →* ℂˣ, P χ ∧ χ x ≠ 1 := by
      by_contra hcon
      apply hx
      rw [← CommGroup.forall_monoidHom_apply_eq_one_iff (M := ℂ) I x]
      intro φ hφ
      by_contra hNonzero
      exact hcon ⟨φ, hφ, hNonzero⟩
    obtain ⟨χ, hχ, hChiValue⟩ := hex
    set S := ∑ ψ : G →* ℂˣ, (if P ψ then ((ψ x : ℂˣ) : ℂ) else 0) with hS
    have key : ((χ x : ℂˣ) : ℂ) * S = S := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_nbij' (fun ψ => χ * ψ) (fun ψ => χ⁻¹ * ψ) (by simp) (by simp)
        (by intro a _; simp) (by intro a _; simp) ?_
      intro ψ _
      by_cases hψ : P ψ
      · rw [if_pos hψ, if_pos ((hmul χ ψ hχ).2 hψ), MonoidHom.mul_apply, Units.val_mul]
      · rw [if_neg hψ, if_neg (fun h => hψ ((hmul χ ψ hχ).1 h)), mul_zero]
    have hNonzero : ((χ x : ℂˣ) : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      exact hChiValue (Units.val_eq_one.mp h)
    have h0 : (((χ x : ℂˣ) : ℂ) - 1) * S = 0 := by
      rw [sub_mul, key, one_mul, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left hNonzero

end

end Chebotarev
end Deduction2
