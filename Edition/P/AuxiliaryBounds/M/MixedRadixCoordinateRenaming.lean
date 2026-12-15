/- Reading edition
Defines mixed radix residue coordinates, proves their encoding is injective, and
constructs a renaming that translates the packed coordinate while fixing two auxiliary
coordinates.
-/

module

public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace MixedRadixRenaming

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def packedCoordinate (h D : ι → ℕ) (V₀ : SampleDomain → ∀ α, ZMod (h α ^ 2)) (Y₀ : SampleDomain → ∀ α, ZMod (D α)) :
    SampleDomain → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => (((V₀ ω α).val * D α + (Y₀ ω α).val : ℕ) : ZMod (D α * h α ^ 2))

def translationOffset (h D : ι → ℕ) (H : SampleDomain → ∀ α, ZMod (h α)) (L : SampleDomain → ∀ α, ZMod (D α)) (Y₀ : SampleDomain → ∀ α, ZMod (D α)) :
    SampleDomain → ∀ α, ZMod (h α * D α) :=
  fun ω α => (((H ω α).val * D α + (L ω α).val : ℕ) : ZMod (h α * D α)) - (((Y₀ ω α).val : ℕ) : ZMod (h α * D α))

def shiftedX2 (q hU2 h D : ι → ℕ) (P : ℕ) (X : SampleDomain → ∀ α, ZMod (q α)) (U : SampleDomain → ∀ α, ZMod (hU2 α))
    (values4 : SampleDomain → ∀ α, ZMod (D α * h α ^ 2)) : SampleDomain → ∀ α, ZMod (q α) :=
  fun ω α => X ω α + ((P * (values4 ω α).val : ℕ) : ZMod (q α)) - (((U ω α).val : ℕ) : ZMod (q α))

def correctedZ (q hU2 h D : ι → ℕ) (P : ℕ) (Z : SampleDomain → ∀ α, ZMod (q α)) (U : SampleDomain → ∀ α, ZMod (hU2 α))
    (V₀ : SampleDomain → ∀ α, ZMod (h α ^ 2)) : SampleDomain → ∀ α, ZMod (q α) :=
  fun ω α => Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * D α * (V₀ ω α).val : ℕ) : ZMod (q α))

def translatedCoordinate (h D : ι → ℕ) (values4 : SampleDomain → ∀ α, ZMod (D α * h α ^ 2)) (W : SampleDomain → ∀ α, ZMod (h α * D α)) :
    SampleDomain → ∀ α, ZMod (D α * h α ^ 2) :=
  fun ω α => values4 ω α + (((W ω α).val : ℕ) : ZMod (D α * h α ^ 2))

theorem mixed_radix_lt_product {m D a b : ℕ} (ha : a < m) (hb : b < D) : a * D + b < D * m := by
  calc a * D + b < a * D + D := by omega
    _ = (a + 1) * D := by ring
    _ ≤ m * D := Nat.mul_le_mul_right _ ha
    _ = D * m := mul_comm _ _

theorem mixed_radix_digits_unique {D a a' b b' : ℕ} (hb : b < D) (hb' : b' < D) (h : a * D + b = a' * D + b') :
    a = a' ∧ b = b' := by
  have hD : 0 < D := by omega
  have e : b + D * a = b' + D * a' := by linarith
  have hDivEqA : (b + D * a) / D = a := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb, zero_add]
  have hDivEqAPrime : (b' + D * a') / D = a' := by rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hb', zero_add]
  have r1 : (b + D * a) % D = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have r2 : (b' + D * a') % D = b' := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb']
  exact ⟨by rw [← hDivEqA, ← hDivEqAPrime, e], by rw [← r1, ← r2, e]⟩

theorem packed_val_radix_mul_modulus {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (D * m)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mixed_radix_lt_product (ZMod.val_lt a) (ZMod.val_lt b))]

theorem packed_val_modulus_mul_radix {m D : ℕ} [NeZero m] [NeZero D] (a : ZMod m) (b : ZMod D) :
    (((a.val * D + b.val : ℕ)) : ZMod (m * D)).val = a.val * D + b.val := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_eq (mixed_radix_lt_product (ZMod.val_lt a) (ZMod.val_lt b)) (mul_comm D m))]

theorem packed_injective_radix_mul_modulus {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (D * m)) = (((a'.val * D + b'.val : ℕ)) : ZMod (D * m))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [packed_val_radix_mul_modulus, packed_val_radix_mul_modulus] at h'
  obtain ⟨h1, h2⟩ := mixed_radix_digits_unique (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem packed_injective_modulus_mul_radix {m D : ℕ} [NeZero m] [NeZero D] {a a' : ZMod m} {b b' : ZMod D}
    (h : (((a.val * D + b.val : ℕ)) : ZMod (m * D)) = (((a'.val * D + b'.val : ℕ)) : ZMod (m * D))) :
    a = a' ∧ b = b' := by
  have h' := congrArg ZMod.val h
  rw [packed_val_modulus_mul_radix, packed_val_modulus_mul_radix] at h'
  obtain ⟨h1, h2⟩ := mixed_radix_digits_unique (ZMod.val_lt b) (ZMod.val_lt b') h'
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

omit [Fintype ι] [DecidableEq ι] in
theorem packed_coordinate_val (h D : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] (V₀ : SampleDomain → ∀ α, ZMod (h α ^ 2))
    (Y₀ : SampleDomain → ∀ α, ZMod (D α)) (ω : SampleDomain) (α : ι) :
    (packedCoordinate h D V₀ Y₀ ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val :=
  packed_val_radix_mul_modulus _ _

end MixedRadixRenaming

open MixedRadixRenaming in
theorem exists_packed_translation_renaming {ι : Type} [Fintype ι] [DecidableEq ι] (q hU2 h D v : ι → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (hU2 α)] [∀ α, NeZero (h α)] [∀ α, NeZero (D α)] [∀ α, NeZero (v α)] (P : ℕ)
    (X : SampleDomain → ∀ α, ZMod (q α)) (Rx : SampleDomain → ∀ α, Fin (v α)) (U : SampleDomain → ∀ α, ZMod (hU2 α))
    (V₀ : SampleDomain → ∀ α, ZMod (h α ^ 2)) (H : SampleDomain → ∀ α, ZMod (h α)) (L : SampleDomain → ∀ α, ZMod (D α))
    (hU : Uniform2 (pair2 (pair2 X Rx) (pair2 U (pair2 V₀ (pair2 H L))))) :
    ∃ Y₀ : SampleDomain → ∀ α, ZMod (D α),
      Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀)) ∧
      Uniform2 (pair2 (shiftedX2 q hU2 h D P X U (packedCoordinate h D V₀ Y₀)) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀)) ∧
      Uniform2 (pair2 (shiftedX2 q hU2 h D P X U (packedCoordinate h D V₀ Y₀))
        (pair2 U (pair2 (packedCoordinate h D V₀ Y₀) (translationOffset h D H L Y₀)))) ∧
      determinedBy U (pair2 U (pair2 V₀ (pair2 H L))) ∧
      determinedBy (packedCoordinate h D V₀ Y₀) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀) ∧
      determinedBy (translationOffset h D H L Y₀) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀) ∧
      (∀ ω α, X ω α = shiftedX2 q hU2 h D P X U (packedCoordinate h D V₀ Y₀) ω α + (((U ω α).val : ℕ) : ZMod (q α)) -
        ((P * (packedCoordinate h D V₀ Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      (∀ ω α, X ω α = correctedZ q hU2 h D P (shiftedX2 q hU2 h D P X U (packedCoordinate h D V₀ Y₀)) U V₀ ω α -
        ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      Uniform2 (pair2 (fun ω α => ((correctedZ q hU2 h D P (shiftedX2 q hU2 h D P X U (packedCoordinate h D V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (pair2 U (pair2 V₀ (pair2 H L)))) ∧
      ∃ σ : RenamingGroup, rename2 σ (shiftedX2 q hU2 h D P X U (packedCoordinate h D V₀ Y₀)) = shiftedX2 q hU2 h D P X U (packedCoordinate h D V₀ Y₀) ∧
        rename2 σ U = U ∧ rename2 σ (translationOffset h D H L Y₀) = translationOffset h D H L Y₀ ∧
        rename2 σ (packedCoordinate h D V₀ Y₀) = translatedCoordinate h D (packedCoordinate h D V₀ Y₀) (translationOffset h D H L Y₀) := by
  open AuxiliaryTheory.PrimeCoordinates.Locality in
  set G := pair2 U (pair2 V₀ (pair2 H L)) with hG
  obtain ⟨Y₀, hNondegY, iY⟩ := exists_nondegenerate_indep (∀ α, ZMod (D α)) hU.1
  have hNondegExtended : Uniform2 (pair2 (pair2 (pair2 X Rx) G) Y₀) := nondegenerate_pair_iff.mpr ⟨hU, hNondegY, iY.symm⟩
  have u1 : Uniform2 (pair2 (pair2 X Rx) (pair2 G Y₀)) := nondegenerate_comp_equiv hNondegExtended (Equiv.prodAssoc _ _ _)
  obtain ⟨hNondegFst, hNondegSnd, hIndepXY⟩ := nondegenerate_pair_iff.mp u1
  have hNondegX : Uniform2 X := nondegenerate_fst_of_pair hNondegFst
  have iX : Indep X (pair2 G Y₀) := hIndepXY.mono (fst_factors_through_pair X Rx) (factors_through_self _)
  set values4 := packedCoordinate h D V₀ Y₀ with hEigen2
  set Z := shiftedX2 q hU2 h D P X U values4 with hDataZ
  set W := translationOffset h D H L Y₀ with hW
  let c : ((∀ α, ZMod (hU2 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) ×
      (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) := fun gy α =>
    ((P * ((((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2))).val : ℕ) : ZMod (q α)) -
      (((gy.1.1 α).val : ℕ) : ZMod (q α))
  obtain ⟨hNondegZ, hIndepZGY⟩ := Indep.shearMatrix hNondegX iX (fun gy => Equiv.addRight (c gy))
  have eZ : (fun ω => Equiv.addRight (c (pair2 G Y₀ ω)) (X ω)) = Z := by
    funext ω α
    simp only [Equiv.coe_addRight, Pi.add_apply, c, hDataZ, shiftedX2, hEigen2, packedCoordinate, hG, pair2]
    abel
  rw [eZ] at hNondegZ hIndepZGY
  have hNondegZGY : Uniform2 (pair2 Z (pair2 G Y₀)) := nondegenerate_pair_iff.mpr ⟨hNondegZ, hNondegSnd, hIndepZGY⟩
  let packCoords : (∀ α, ZMod (q α)) × (((∀ α, ZMod (hU2 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) ×
      (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (hU2 α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) :=
    fun p => (p.1, (p.2.1.1, (fun α => (((p.2.1.2.1 α).val * D α + (p.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2)),
      fun α => (((p.2.1.2.2.1 α).val * D α + (p.2.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((p.2.2 α).val : ℕ) : ZMod (h α * D α)))))
  have hPackInjective : Function.Injective packCoords := by
    rintro ⟨z, ⟨u, v, hh, l⟩, y⟩ ⟨z', ⟨u', v', hh', l'⟩, y'⟩ e
    simp only [packCoords, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, e1, e2⟩ := e
    have hvy : ∀ α, v α = v' α ∧ y α = y' α := fun α => packed_injective_radix_mul_modulus (congrFun e1 α)
    have hy : y = y' := funext fun α => (hvy α).2
    subst hy
    have hHhLEqPointwise : ∀ α, hh α = hh' α ∧ l α = l' α := fun α => packed_injective_modulus_mul_radix (sub_left_inj.mp (congrFun e2 α))
    have hWitness : v = v' := funext fun α => (hvy α).1
    have hHhEq : hh = hh' := funext fun α => (hHhLEqPointwise α).1
    have hl : l = l' := funext fun α => (hHhLEqPointwise α).2
    subst hWitness hHhEq hl
    rfl
  have hPackBijective : Function.Bijective packCoords := (Fintype.bijective_iff_injective_and_card packCoords).mpr ⟨hPackInjective, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_mul_distrib, Finset.prod_pow]; ring⟩
  have hNondegZUVW : Uniform2 (pair2 Z (pair2 U (pair2 values4 W))) := hNondegZGY.comp (uniform_fibers_equiv (Equiv.ofBijective packCoords hPackBijective))
  have hXEqShift : ∀ ω α, X ω α = Z ω α + (((U ω α).val : ℕ) : ZMod (q α)) - ((P * (values4 ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    simp only [hDataZ, shiftedX2]
    abel
  have hXEqSubPY : ∀ ω α, X ω α = correctedZ q hU2 h D P Z U V₀ ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by
    intro ω α
    have hWitness : (values4 ω α).val = (V₀ ω α).val * D α + (Y₀ ω α).val := packed_coordinate_val h D V₀ Y₀ ω α
    simp only [correctedZ, hDataZ, shiftedX2]
    rw [hWitness]
    push_cast
    ring
  let repackCoords : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) × (((∀ α, ZMod (hU2 α)) × ((∀ α, ZMod (h α ^ 2)) ×
      ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) × (∀ α, ZMod (D α))) →
      (∀ α, (ZMod (q α) × ZMod (D α)) × Fin (v α)) ×
      ((∀ α, ZMod (hU2 α)) × ((∀ α, ZMod (h α ^ 2)) × ((∀ α, ZMod (h α)) × (∀ α, ZMod (D α))))) :=
    fun p => (fun α => ((p.1.1 α + ((P * (p.2.2 α).val : ℕ) : ZMod (q α)), p.2.2 α), p.1.2 α), p.2.1)
  have hRepackInjective : Function.Injective repackCoords := by
    rintro ⟨⟨x, r⟩, g, y⟩ ⟨⟨x', r'⟩, g', y'⟩ e
    simp only [repackCoords, Prod.mk.injEq] at e
    obtain ⟨e1, rfl⟩ := e
    have e2 := fun α => congrFun e1 α
    simp only [Prod.mk.injEq] at e2
    have hy : y = y' := funext fun α => (e2 α).1.2
    subst hy
    have hr : r = r' := funext fun α => (e2 α).2
    have hx : x = x' := funext fun α => add_right_cancel (e2 α).1.1
    subst hr hx
    rfl
  have hRepackBijective : Function.Bijective repackCoords := (Fintype.bijective_iff_injective_and_card repackCoords).mpr ⟨hRepackInjective, by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin, Finset.prod_mul_distrib]; ring⟩
  have hNondegRepacked := u1.comp (uniform_fibers_equiv (Equiv.ofBijective repackCoords hRepackBijective))
  have hRepackedEq : (fun ω α => ((correctedZ q hU2 h D P Z U V₀ ω α, Y₀ ω α), Rx ω α)) =
      fun ω α => ((X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)), Y₀ ω α), Rx ω α) := by
    funext ω α
    rw [← eq_sub_iff_add_eq.mp (hXEqSubPY ω α)]
  let coordEquiv : (∀ α, ZMod (q α)) × ((∀ α, ZMod (hU2 α)) × ((∀ α, ZMod (D α * h α ^ 2)) × (∀ α, ZMod (h α * D α)))) ≃
      (∀ α, ZMod (D α * h α ^ 2)) × ((∀ α, ZMod (q α)) × ((∀ α, ZMod (hU2 α)) × (∀ α, ZMod (h α * D α)))) :=
    { toFun := fun p => (p.2.2.1, (p.1, (p.2.1, p.2.2.2)))
      invFun := fun p => (p.2.1, (p.2.2.1, (p.1, p.2.2.2)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hNondegVZUW : Uniform2 (pair2 values4 (pair2 Z (pair2 U W))) := nondegenerate_comp_equiv hNondegZUVW coordEquiv
  obtain ⟨hNondegV, -, hIndepVZUW⟩ := nondegenerate_pair_iff.mp hNondegVZUW
  obtain ⟨σ, hσ1, hσ2⟩ := exists_renaming_conditional_perm hNondegV hIndepVZUW
    (fun zuw => Equiv.addRight (fun α => (((zuw.2.2 α).val : ℕ) : ZMod (D α * h α ^ 2))))
  refine ⟨Y₀, u1, hNondegZGY, hNondegZUVW, fst_factors_through_pair U _, ?_, ?_, hXEqShift, hXEqSubPY, ?_, σ, ?_, ?_, ?_, ?_⟩
  · exact determined_comp (pair2 G Y₀)
      (fun gy α => (((gy.1.2.1 α).val * D α + (gy.2 α).val : ℕ) : ZMod (D α * h α ^ 2)))
  · exact determined_comp (pair2 G Y₀)
      (fun gy α => (((gy.1.2.2.1 α).val * D α + (gy.1.2.2.2 α).val : ℕ) : ZMod (h α * D α)) -
        (((gy.2 α).val : ℕ) : ZMod (h α * D α)))
  · rw [hRepackedEq]
    exact hNondegRepacked
  · funext ω
    exact congrArg Prod.fst (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.1) (congrFun hσ2 ω)
  · funext ω
    exact congrArg (fun t => t.2.2) (congrFun hσ2 ω)
  · funext ω
    rw [hσ1]
    rfl

end ZeroEstimates
