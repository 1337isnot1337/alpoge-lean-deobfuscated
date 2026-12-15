/- Reading edition
Shows that digit packing is injective and that packed coordinates and derived triples
remain nondegenerate when built from a nondegenerate family of random variables.
-/

module

public import P.ZeroEstimates.M.MixedRadixTupleRepackingAndRenaming
public import P.AuxiliaryBounds.M.ModularDigitApproximationBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.PackedCoordinates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ShiftRepacking

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
private theorem packed_digit_injective {h N : ℕ} [NeZero h] [NeZero N] {v v' : ResidueVector D (h ^ 2)} {y y' : ResidueVector D N}
    (he : (fun j => (((v j).val * N + (y j).val : ℕ) : ZMod (N * h ^ 2))) =
      fun j => (((v' j).val * N + (y' j).val : ℕ) : ZMod (N * h ^ 2))) : v = v' ∧ y = y' := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  have k : ∀ j, v j = v' j ∧ y j = y' j := fun j => by
    have e := congrFun he j
    have := DigitApproximation.natCast_zmod_inj_of_lt (DigitApproximation.dualCore_lt_two_pow (ZMod.val_lt (v j)) (y j).val_lt)
      (DigitApproximation.dualCore_lt_two_pow (ZMod.val_lt (v' j)) (y' j).val_lt) e
    obtain ⟨h1, h2⟩ := DigitApproximation.eq_of_mul_add_eq hN (y j).val_lt (y' j).val_lt this
    exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩
  exact ⟨funext fun j => (k j).1, funext fun j => (k j).2⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q hU2 n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (hU2 α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

theorem nondegenerate_packedCoordinate (X : SampleDomain → ∀ α, ResidueVector D (q α)) (Rx : SampleDomain → ∀ α, Γ α)
    (U : SampleDomain → ∀ α, ResidueVector D (hU2 α)) (V₀ : SampleDomain → ∀ _ : ι, ResidueVector D (h ^ 2)) (H : SampleDomain → ∀ _ : ι, ResidueVector D h)
    (Lt : SampleDomain → ∀ α, ResidueVector D (n α)) (Y₀ : SampleDomain → ∀ α, ResidueVector D (n α))
    (hWitness : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H Lt))) Y₀))) :
    Uniform2 (fun ω α => (X ω α, packedCoordinate (fun _ => h) n V₀ Y₀ ω α)) := by
  let mulCopy : ∀ α, ResidueVector D (h ^ 2) → ResidueVector D (n α) → ResidueVector D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, ResidueVector D (q α)) × (∀ α, Γ α)) × (((∀ α, ResidueVector D (hU2 α)) × ((∀ _ : ι, ResidueVector D (h ^ 2)) ×
      ((∀ _ : ι, ResidueVector D h) × (∀ α, ResidueVector D (n α))))) × (∀ α, ResidueVector D (n α))) →
      (∀ α, ResidueVector D (q α) × ResidueVector D (n α * h ^ 2)) × ((∀ α, Γ α) × ((∀ α, ResidueVector D (hU2 α)) ×
        ((∀ _ : ι, ResidueVector D h) × (∀ α, ResidueVector D (n α))))) := fun p =>
    (fun α => (p.1.1 α, mulCopy α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, (p.2.1.1, p.2.1.2.2)))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, lowerUnit, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', upperUnit2, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, hhUpper, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ lowerUnit α = upperUnit2 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := packed_digit_injective e.2
        exact ⟨e.1, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hUnitEq3 : lowerUnit = upperUnit2 := funext fun α => (k α).2.1
      have hy : y = y' := funext fun α => (k α).2.2
      subst hr hu hhUpper hl hx hUnitEq3 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_comp_equiv hWitness (Equiv.ofBijective f hf))

theorem nondegenerate_packed_triple (b : Module.Basis D ℤ O) (π : O) (X : SampleDomain → ∀ α, ResidueVector D (q α)) (Rx : SampleDomain → ∀ α, Γ α)
    (U : SampleDomain → ∀ α, ResidueVector D (hU2 α)) (V₀ : SampleDomain → ∀ _ : ι, ResidueVector D (h ^ 2)) (H : SampleDomain → ∀ _ : ι, ResidueVector D h)
    (Lt : SampleDomain → ∀ α, ResidueVector D (n α)) (Y₀ : SampleDomain → ∀ α, ResidueVector D (n α))
    (hWitness : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H Lt))) Y₀))) :
    Uniform2 (fun ω α => (shiftedX2 b q hU2 (fun _ => h) n (fun _ => π) X U (packedCoordinate (fun _ => h) n V₀ Y₀) ω α,
      U ω α - coordReduce b (hU2 α) (π * lift2 b (packedCoordinate (fun _ => h) n V₀ Y₀ ω α)),
      packedCoordinate (fun _ => h) n V₀ Y₀ ω α)) := by
  let mulCopy : ∀ α, ResidueVector D (h ^ 2) → ResidueVector D (n α) → ResidueVector D (n α * h ^ 2) := fun α a c j =>
    (((a j).val * n α + (c j).val : ℕ) : ZMod (n α * h ^ 2))
  let f : ((∀ α, ResidueVector D (q α)) × (∀ α, Γ α)) × (((∀ α, ResidueVector D (hU2 α)) × ((∀ _ : ι, ResidueVector D (h ^ 2)) ×
      ((∀ _ : ι, ResidueVector D h) × (∀ α, ResidueVector D (n α))))) × (∀ α, ResidueVector D (n α))) →
      (∀ α, ResidueVector D (q α) × ResidueVector D (hU2 α) × ResidueVector D (n α * h ^ 2)) × ((∀ α, Γ α) ×
        ((∀ _ : ι, ResidueVector D h) × (∀ α, ResidueVector D (n α)))) := fun p =>
    (fun α => (p.1.1 α + coordReduce b (q α) (π * lift2 b (mulCopy α (p.2.1.2.1 α) (p.2.2 α))) -
        coordReduce b (q α) (lift2 b (p.2.1.1 α)),
      p.2.1.1 α - coordReduce b (hU2 α) (π * lift2 b (mulCopy α (p.2.1.2.1 α) (p.2.2 α))),
      mulCopy α (p.2.1.2.1 α) (p.2.2 α)), (p.1.2, p.2.1.2.2))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, lowerUnit, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', upperUnit2, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hhUpper, hl⟩ := he
      have k : ∀ α, x α = x' α ∧ u α = u' α ∧ lowerUnit α = upperUnit2 α ∧ y α = y' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        obtain ⟨eZ, coordValue, secondS⟩ := e
        obtain ⟨e1, e2⟩ := packed_digit_injective secondS
        rw [e1, e2] at eZ coordValue
        have hSubCancel := sub_left_inj.1 coordValue
        rw [hSubCancel] at eZ
        exact ⟨add_left_inj _ |>.1 (sub_left_inj.1 eZ), hSubCancel, e1, e2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hu : u = u' := funext fun α => (k α).2.1
      have hUnitEq3 : lowerUnit = upperUnit2 := funext fun α => (k α).2.2.1
      have hy : y = y' := funext fun α => (k α).2.2.2
      subst hr hhUpper hl hx hu hUnitEq3 hy
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_comp_equiv hWitness (Equiv.ofBijective f hf))

end ZeroEstimates.Field.PackedCoordinates
