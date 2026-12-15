/- Reading edition
Shows zero-space representations have zero character and, by induction on group order and
dimension, that every character of a quasi-elementary group is an integer combination of
induced linear characters.
-/

module

public import P.Zeta.V.VirtualInducedCombinations
public import P.Zeta.I.InductionTransitivity
public import P.Zeta.Q.QuasiElementaryClosure
public import P.Zeta.R.ReducibleCharacterDecomposition
public import P.Zeta.R.RepresentationQuotientInflation
public import P.Zeta.N.NoncentralAbelianNormalSubgroup
public import P.Zeta.I.IrreducibleInducedFromProperSubgroup
public import P.Zeta.A.AbelianIrreducibleOneDimensional

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module

private theorem character_eq_zero_of_subsingleton {H W : Type} [Group H] [AddCommGroup W]
    [Module ℂ W] [Subsingleton W] (τ : Representation ℂ H W) :
    τ.character = fun _ => 0 := by
  funext h
  have : τ h = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
  rw [Representation.character, this, map_zero]

private theorem character_of_bounded_rep (n : ℕ) : ∀ (H : Type) [Group H] [Fintype H], Nat.card H ≤ n →
    isQuasiElementary H → ∀ (m : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ H W), finrank ℂ W ≤ m → isIntCombInducedLinear τ.character := by
  induction n with
  | zero =>
    intro H _ _ hc
    have := Nat.card_pos (α := H)
    omega
  | succ n ihn =>
    intro H _ _ hc hH m
    induction m with
    | zero =>
      intro W _ _ _ τ hm
      have : Subsingleton W := Module.finrank_zero_iff.mp (show finrank ℂ W = 0 by omega)
      rw [character_eq_zero_of_subsingleton]
      exact virtualInduced_zero
    | succ m ihSucc =>
      intro W _ _ _ τ hm
      by_cases hW : Nontrivial W
      swap
      · have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hW
        rw [character_eq_zero_of_subsingleton]
        exact virtualInduced_zero
      by_cases hirr : isIrreducibleRep τ
      swap
      · obtain ⟨W₁, W₂, _, _, _, _, _, _, τ₁, τ₂, h₁, h₂, hsum⟩ :=
          character_split_of_reducible τ hW hirr
        have := (ihSucc W₁ τ₁ (by omega)).add (ihSucc W₂ τ₂ (by omega))
        convert this using 1
        funext h
        exact hsum h
      by_cases hFaithful : Function.Injective τ
      swap
      · obtain ⟨Q, _, _, π, τ', hπ, hQ, rfl⟩ := exists_quotient_factorization τ hFaithful
        have hCardQLe : Nat.card Q ≤ n := by
          rw [Nat.card_eq_fintype_card] at hc ⊢
          omega
        have := ihn Q hCardQLe (hH.of_surjective2 π hπ) (finrank ℂ W) W τ' le_rfl
        exact this.comp_surjective2 π hπ
      by_cases hc' : ∀ a b : H, a * b = b * a
      · obtain ⟨ψ, hψ⟩ := character_eq_linear_of_commutative τ hirr hc'
        rw [show τ.character = fun h => (ψ h : ℂ) from funext hψ]
        exact of_linearCharacter ψ
      push_neg at hc'
      obtain ⟨A, hA, hAProperty, hnc⟩ := exists_normal_abelian_not_central hH hc'
      obtain ⟨S, W', _, _, _, τ', hS, hχ⟩ := exists_proper_induced_character τ hirr hFaithful A hA hAProperty hnc
      have hSn : Nat.card S ≤ n := by
        have h1 : Nat.card S ≤ Nat.card H := Subgroup.card_le_card_group S
        have h2 : Nat.card S ≠ Nat.card H := fun h => hS (Subgroup.card_eq_iff_eq_top S |>.mp h)
        omega
      have := ihn S hSn (hH.subgroup2 S) (finrank ℂ W') W' τ' le_rfl
      rw [show τ.character = inducedFunction2 S τ'.character from funext hχ]
      exact this.inducedFunction2 S

theorem character_monomial_of_quasiElementary {H : Type} [Group H] [Fintype H] (hH : isQuasiElementary H)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) : isIntCombInducedLinear τ.character :=
  character_of_bounded_rep _ H le_rfl hH _ W τ le_rfl

end ZetaTheory
