/- Reading edition
Establishes injectivity of mixed-radix packing within a sufficiently large modulus and
proves nondegeneracy results for translation offsets and shifted packed digits.
-/

module

public import P.ZeroEstimates.M.MixedRadixTupleRepackingAndRenaming

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.PackedCoordinates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ShiftRepacking

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q hU2 n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (hU2 α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

private theorem mul_add_digits_unique {m a b x y : ℕ} (hm : 0 < m) (hx : x < m) (hy : y < m)
    (he : a * m + x = b * m + y) : a = b ∧ x = y := by
  have h1 : (a * m + x) / m = (b * m + y) / m := by rw [he]
  have h2 : (a * m + x) % m = (b * m + y) % m := by rw [he]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * m), Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * m), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

private theorem packed_nat_lt_product {m k a x : ℕ} (ha : a < k) (hx : x < m) : a * m + x < k * m := by
  have h1 : (a + 1) * m ≤ k * m := Nat.mul_le_mul_right m ha
  nlinarith

private theorem nat_eq_of_zmod_eq_of_lt {N a b : ℕ} (ha : a < N) (hb : b < N)
    (he : (a : ZMod N) = (b : ZMod N)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at he
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he

private theorem packed_zmod_digits_injective {k m N : ℕ} [NeZero k] [NeZero m] (hN : k * m ≤ N) {a a' : ZMod k}
    {l l' : ZMod m} (he : ((a.val * m + l.val : ℕ) : ZMod N) = ((a'.val * m + l'.val : ℕ) : ZMod N)) :
    a = a' ∧ l = l' := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have := nat_eq_of_zmod_eq_of_lt (lt_of_lt_of_le (packed_nat_lt_product a.val_lt l.val_lt) hN)
    (lt_of_lt_of_le (packed_nat_lt_product a'.val_lt l'.val_lt) hN) he
  obtain ⟨h1, h2⟩ := mul_add_digits_unique hm l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem nondegenerate_pair_of_joint_nondegenerate (X : SampleDomain → ∀ α, ResidueVector D (q α)) (Rx : SampleDomain → ∀ α, Γ α)
    (U : SampleDomain → ∀ α, ResidueVector D (hU2 α)) (V₀ : SampleDomain → ∀ _ : ι, ResidueVector D (h ^ 2)) (H : SampleDomain → ∀ _ : ι, ResidueVector D h)
    (Lt : SampleDomain → ∀ α, ResidueVector D (n α)) (Y₀ : SampleDomain → ∀ α, ResidueVector D (n α))
    (hWitness : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H Lt))) Y₀))) :
    Uniform2 (fun ω α => (X ω α, translationOffset (fun _ => h) n H Lt Y₀ ω α)) := by
  let f : ((∀ α, ResidueVector D (q α)) × (∀ α, Γ α)) × (((∀ α, ResidueVector D (hU2 α)) × ((∀ _ : ι, ResidueVector D (h ^ 2)) ×
      ((∀ _ : ι, ResidueVector D h) × (∀ α, ResidueVector D (n α))))) × (∀ α, ResidueVector D (n α))) →
      (∀ α, ResidueVector D (q α) × ResidueVector D (h * n α)) × ((∀ α, Γ α) × ((∀ α, ResidueVector D (hU2 α)) ×
        ((∀ _ : ι, ResidueVector D (h ^ 2)) × (∀ α, ResidueVector D (n α))))) := fun p =>
    (fun α => (p.1.1 α, fun j => (((p.2.1.2.2.1 α j).val * n α + (p.2.1.2.2.2 α j).val : ℕ) :
        ZMod (h * n α)) - (((p.2.2 α j).val : ℕ) : ZMod (h * n α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, huProp, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', otherLowerUnit, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, hhEq, hy⟩ := he
      subst hr hu hhEq hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        have hComponents : ∀ j, hh α j = hh' α j ∧ l α j = l' α j := fun j =>
          packed_zmod_digits_injective le_rfl (sub_left_inj.1 (congrFun e.2 j))
        exact ⟨e.1, funext fun j => (hComponents j).1, funext fun j => (hComponents j).2⟩
      have hx : x = x' := funext fun α => (k α).1
      have hHEq : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx hHEq hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_comp_equiv hWitness (Equiv.ofBijective f hf))

theorem nondegenerate_shifted_packed_digits {U : SampleDomain → ∀ α, ResidueVector D (hU2 α)} {V₀ : SampleDomain → ∀ _ : ι, ResidueVector D (h ^ 2)}
    {H : SampleDomain → ∀ _ : ι, ResidueVector D h} {Lt : SampleDomain → ∀ α, ResidueVector D (n α)} (hG : Uniform2 (pair2 U (pair2 V₀ (pair2 H Lt)))) :
    Uniform2 fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (h ^ 2))).val * n α + (Lt ω α j).val : ℕ) :
      ZMod (n α * h ^ 2)) := by
  let f : ((∀ α, ResidueVector D (hU2 α)) × ((∀ _ : ι, ResidueVector D (h ^ 2)) × ((∀ _ : ι, ResidueVector D h) ×
      (∀ α, ResidueVector D (n α))))) → (∀ α, ResidueVector D (n α * h ^ 2)) × ((∀ α, ResidueVector D (hU2 α)) × (∀ _ : ι, ResidueVector D h)) :=
    fun p => (fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (h ^ 2))).val * n α +
      (p.2.2.2 α j).val : ℕ) : ZMod (n α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, hHEq⟩ := he
      subst hu hHEq
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        obtain ⟨h1, h2⟩ := packed_zmod_digits_injective (mul_comm (h ^ 2) (n α)).le e1
        exact ⟨add_right_cancel h1, h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => funext fun j => (key α j).1, trivial,
        funext fun α => funext fun j => (key α j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_comp_equiv hG (Equiv.ofBijective f hf))

end ZeroEstimates.Field.PackedCoordinates
