/- Reading edition
Shows that if the residue map is fixed by raising to the P-th power, then the residue ring
of the integers modulo its kernel has exactly P elements.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.StabilizerCover
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_residue_eq_prime_of_frob (p : Place2 L) (h : ∀ a : 𝓞 L, p.1.ι a = p.1.ι a ^ (p.1.P : ℕ)) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) := by
  classical
  obtain ⟨⟨P, ι⟩, _⟩ := p
  dsimp only at h ⊢
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [Nat.card_congr (RingHom.quotientKerEquivRange ι).toEquiv]
  set f : Polynomial (algClosureZMod P) := Polynomial.X ^ (P : ℕ) - Polynomial.X with hf
  have hfNeZero : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (algClosureZMod P) P.2.one_lt
  have hsub : (ι.range : Set (algClosureZMod P)) ⊆ (f.roots.toFinset : Set (algClosureZMod P)) := by
    rintro _ ⟨a, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hfNeZero, Polynomial.IsRoot.def, hf]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact (h a).symm
  have hfin : (ι.range : Set (algClosureZMod P)).Finite := (Finset.finite_toSet _).subset hsub
  apply le_antisymm
  · calc Nat.card ι.range = Nat.card (ι.range : Set (algClosureZMod P)) := rfl
      _ ≤ Nat.card (f.roots.toFinset : Set (algClosureZMod P)) := Nat.card_mono (Finset.finite_toSet _) hsub
      _ = f.roots.toFinset.card := Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset _)
      _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = P := FiniteField.X_pow_card_sub_X_natDegree_eq (algClosureZMod P) P.2.one_lt
  · have hinj : Function.Injective (ZMod.castHom (dvd_refl (P : ℕ)) (algClosureZMod P)) :=
      (ZMod.castHom _ _).injective
    have hrange : Set.range (ZMod.castHom (dvd_refl (P : ℕ)) (algClosureZMod P)) ⊆ (ι.range : Set (algClosureZMod P)) := by
      rintro _ ⟨n, rfl⟩
      refine ⟨((n.val : ℕ) : 𝓞 L), ?_⟩
      rw [map_natCast, ZMod.castHom_apply, ZMod.natCast_val]
    calc (P : ℕ) = Nat.card (ZMod (P : ℕ)) := (Nat.card_zmod _).symm
      _ = Nat.card (Set.range (ZMod.castHom (dvd_refl (P : ℕ)) (algClosureZMod P))) :=
        (Nat.card_range_of_injective hinj).symm
      _ ≤ Nat.card (ι.range : Set (algClosureZMod P)) := Nat.card_mono hfin hrange

end ZeroEstimates.Field.Quantitative2.LowerBound.StabilizerCover
