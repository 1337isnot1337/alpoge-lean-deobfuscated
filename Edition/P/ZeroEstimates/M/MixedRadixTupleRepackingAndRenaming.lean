/- Reading edition
Defines mixed-radix tuple packing and shift transformations on indexed modular variables,
proves value and integer-lift identities and a tuple-repacking bijection, and constructs a
renaming symmetry realizing the coupled shifts.
-/

module

public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

@[expose] public section


noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace ShiftRepacking

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def packedCoordinate (h n : ι → ℕ) (V₀ : SampleDomain → ∀ α, ResidueVector D (h α ^ 2)) (Y₀ : SampleDomain → ∀ α, ResidueVector D (n α)) :
    SampleDomain → ∀ α, ResidueVector D (n α * h α ^ 2) :=
  fun ω α j => (((V₀ ω α j).val * n α + (Y₀ ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

def translationOffset (h n : ι → ℕ) (H : SampleDomain → ∀ α, ResidueVector D (h α)) (L : SampleDomain → ∀ α, ResidueVector D (n α))
    (Y₀ : SampleDomain → ∀ α, ResidueVector D (n α)) : SampleDomain → ∀ α, ResidueVector D (h α * n α) :=
  fun ω α j => (((H ω α j).val * n α + (L ω α j).val : ℕ) : ZMod (h α * n α)) -
    (((Y₀ ω α j).val : ℕ) : ZMod (h α * n α))

def shiftedX2 (b : Module.Basis D ℤ O) (q hU2 h n : ι → ℕ) (π : ι → O) (X : SampleDomain → ∀ α, ResidueVector D (q α))
    (U : SampleDomain → ∀ α, ResidueVector D (hU2 α)) (values4 : SampleDomain → ∀ α, ResidueVector D (n α * h α ^ 2)) : SampleDomain → ∀ α, ResidueVector D (q α) :=
  fun ω α => X ω α + coordReduce b (q α) (π α * lift2 b (values4 ω α)) - coordReduce b (q α) (lift2 b (U ω α))

def correctedZ (b : Module.Basis D ℤ O) (q hU2 h n : ι → ℕ) (π : ι → O) (Z : SampleDomain → ∀ α, ResidueVector D (q α))
    (U : SampleDomain → ∀ α, ResidueVector D (hU2 α)) (V₀ : SampleDomain → ∀ α, ResidueVector D (h α ^ 2)) : SampleDomain → ∀ α, ResidueVector D (q α) :=
  fun ω α => Z ω α + coordReduce b (q α) (lift2 b (U ω α)) - coordReduce b (q α) (π α * (n α • lift2 b (V₀ ω α)))

def translatedCoordinate (h n : ι → ℕ) (values4 : SampleDomain → ∀ α, ResidueVector D (n α * h α ^ 2)) (W : SampleDomain → ∀ α, ResidueVector D (h α * n α)) :
    SampleDomain → ∀ α, ResidueVector D (n α * h α ^ 2) :=
  fun ω α j => values4 ω α j + (((W ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

theorem packMixed_val (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : SampleDomain → ∀ α, ResidueVector D (h α ^ 2)) (Y₀ : SampleDomain → ∀ α, ResidueVector D (n α)) (ω : SampleDomain) (α : ι) (j : D) :
    (packedCoordinate h n V₀ Y₀ ω α j).val = (V₀ ω α j).val * n α + (Y₀ ω α j).val := by
  unfold packedCoordinate
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have h1 := ZMod.val_lt (V₀ ω α j)
  have h2 := ZMod.val_lt (Y₀ ω α j)
  have h3 : (V₀ ω α j).val + 1 ≤ h α ^ 2 := h1
  calc (V₀ ω α j).val * n α + (Y₀ ω α j).val < (V₀ ω α j).val * n α + n α := by omega
    _ = ((V₀ ω α j).val + 1) * n α := by ring
    _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
    _ = n α * h α ^ 2 := by ring

theorem integerLift_packMixed (b : Module.Basis D ℤ O) (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : SampleDomain → ∀ α, ResidueVector D (h α ^ 2)) (Y₀ : SampleDomain → ∀ α, ResidueVector D (n α)) (ω : SampleDomain) (α : ι) :
    lift2 b (packedCoordinate h n V₀ Y₀ ω α) = n α • lift2 b (V₀ ω α) + lift2 b (Y₀ ω α) := by
  unfold lift2
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [packMixed_val]
  push_cast
  rw [add_smul, mul_comm, mul_smul, natCast_zsmul]

theorem coordReduce_add (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) : coordReduce b q (s + t) = coordReduce b q s + coordReduce b q t := by
  funext j
  simp [coordReduce, map_add]

def repackAuxTuple (h n : ι → ℕ) {hU2 : ι → ℕ}
    (p : ((∀ α, ResidueVector D (hU2 α)) × (∀ α, ResidueVector D (h α ^ 2)) × (∀ α, ResidueVector D (h α)) × (∀ α, ResidueVector D (n α))) ×
      (∀ α, ResidueVector D (n α))) :
    (∀ α, ResidueVector D (hU2 α)) × (∀ α, ResidueVector D (n α * h α ^ 2)) × (∀ α, ResidueVector D (h α * n α)) :=
  (p.1.1, fun α j => (((p.1.2.1 α j).val * n α + (p.2 α j).val : ℕ) : ZMod (n α * h α ^ 2)),
    fun α j => (((p.1.2.2.1 α j).val * n α + (p.1.2.2.2 α j).val : ℕ) : ZMod (h α * n α)) -
      (((p.2 α j).val : ℕ) : ZMod (h α * n α)))

theorem bijective_repackAuxTuple (h n : ι → ℕ) (hU2 : ι → ℕ) [∀ α, NeZero (hU2 α)] [∀ α, NeZero (h α)]
    [∀ α, NeZero (n α)] : Function.Bijective (repackAuxTuple (D := D) h n (hU2 := hU2)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨u, v, hh, l⟩, y⟩ ⟨⟨u', v', hh', l'⟩, y'⟩ heq
    simp only [repackAuxTuple, Prod.mk.injEq] at heq
    obtain ⟨hu, hyv, hw⟩ := heq
    have key : ∀ α j, v α j = v' α j ∧ y α j = y' α j := by
      intro α j
      have e := congrArg ZMod.val (congrFun (congrFun hyv α) j)
      have b2 := ZMod.val_lt (y α j)
      have hRLower4 := ZMod.val_lt (y' α j)
      have lt : ∀ (a : ZMod (h α ^ 2)) (c : ZMod (n α)), a.val * n α + c.val < n α * h α ^ 2 := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α ^ 2 := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
          _ = n α * h α ^ 2 := by ring
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have hYValEq : (y α j).val = (y' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b2,
          Nat.mod_eq_of_lt hRLower4] using this
      have ev : (v α j).val = (v' α j).val := by
        rw [hYValEq] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ ev, ZMod.val_injective _ hYValEq⟩
    have hWitness : v = v' := funext fun α => funext fun j => (key α j).1
    have hy : y = y' := funext fun α => funext fun j => (key α j).2
    subst hWitness hy
    have hCoordsEq : ∀ α j, hh α j = hh' α j ∧ l α j = l' α j := by
      intro α j
      have e0 := congrFun (congrFun hw α) j
      have e := congrArg ZMod.val (sub_left_injective e0)
      have lt : ∀ (a : ZMod (h α)) (c : ZMod (n α)), a.val * n α + c.val < h α * n α := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α * n α := Nat.mul_le_mul_right _ h3
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have b2 := ZMod.val_lt (l α j)
      have hRLower4 := ZMod.val_lt (l' α j)
      have el : (l α j).val = (l' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b2,
          Nat.mod_eq_of_lt hRLower4] using this
      have hHighValEq : (hh α j).val = (hh' α j).val := by
        rw [el] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ hHighValEq, ZMod.val_injective _ el⟩
    have hHighEq : hh = hh' := funext fun α => funext fun j => (hCoordsEq α j).1
    have hLowEq : l = l' := funext fun α => funext fun j => (hCoordsEq α j).2
    subst hu hHighEq hLowEq
    rfl
  · simp only [ResidueVector, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
    ring

end ShiftRepacking

open ShiftRepacking in
theorem exists_renaming_shift_repack {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (q hU2 h n : ι → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (hU2 α)]
    [∀ α, NeZero (h α)] [∀ α, NeZero (n α)] {Γ : ι → Type} [∀ α, Fintype (Γ α)] [∀ α, Nonempty (Γ α)]
    (π : ι → O) (X : SampleDomain → ∀ α, ResidueVector D (q α)) (Rx : SampleDomain → ∀ α, Γ α) (U : SampleDomain → ∀ α, ResidueVector D (hU2 α))
    (V₀ : SampleDomain → ∀ α, ResidueVector D (h α ^ 2)) (H : SampleDomain → ∀ α, ResidueVector D (h α)) (L : SampleDomain → ∀ α, ResidueVector D (n α))
    (hU : Uniform2 (pair2 (pair2 X Rx) (pair2 U (pair2 V₀ (pair2 H L))))) :
    ∃ Y₀ : SampleDomain → ∀ α, ResidueVector D (n α),
      Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀)) ∧
      Uniform2 (pair2 (shiftedX2 b q hU2 h n π X U (packedCoordinate h n V₀ Y₀)) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀)) ∧
      Uniform2 (pair2 (shiftedX2 b q hU2 h n π X U (packedCoordinate h n V₀ Y₀))
        (pair2 U (pair2 (packedCoordinate h n V₀ Y₀) (translationOffset h n H L Y₀)))) ∧
      determinedBy U (pair2 U (pair2 V₀ (pair2 H L))) ∧
      determinedBy (packedCoordinate h n V₀ Y₀) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀) ∧
      determinedBy (translationOffset h n H L Y₀) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀) ∧
      (∀ ω α, X ω α = shiftedX2 b q hU2 h n π X U (packedCoordinate h n V₀ Y₀) ω α + coordReduce b (q α) (lift2 b (U ω α)) -
        coordReduce b (q α) (π α * lift2 b (packedCoordinate h n V₀ Y₀ ω α))) ∧
      (∀ ω α, X ω α = correctedZ b q hU2 h n π (shiftedX2 b q hU2 h n π X U (packedCoordinate h n V₀ Y₀)) U V₀ ω α -
        coordReduce b (q α) (π α * lift2 b (Y₀ ω α))) ∧
      Uniform2 (pair2 (fun ω α => ((correctedZ b q hU2 h n π (shiftedX2 b q hU2 h n π X U (packedCoordinate h n V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (pair2 U (pair2 V₀ (pair2 H L)))) ∧
      ∃ σ : RenamingGroup, rename2 σ (shiftedX2 b q hU2 h n π X U (packedCoordinate h n V₀ Y₀)) =
          shiftedX2 b q hU2 h n π X U (packedCoordinate h n V₀ Y₀) ∧
        rename2 σ U = U ∧ rename2 σ (translationOffset h n H L Y₀) = translationOffset h n H L Y₀ ∧
        rename2 σ (packedCoordinate h n V₀ Y₀) = translatedCoordinate h n (packedCoordinate h n V₀ Y₀) (translationOffset h n H L Y₀) := by
  classical
  obtain ⟨Y₀, hYNondeg, hYZeroIndep⟩ := exists_nondegenerate_indep (∀ α, ResidueVector D (n α)) hU.1
  have hExtendedPairNondeg : Uniform2 (pair2 (pair2 (pair2 X Rx) (pair2 U (pair2 V₀ (pair2 H L)))) Y₀) :=
    nondegenerate_pair_iff.2 ⟨hU, hYNondeg, hYZeroIndep.symm⟩
  have c1 : Uniform2 (pair2 (pair2 X Rx) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀)) :=
    Locality.nondegenerate_comp_equiv hExtendedPairNondeg (Equiv.prodAssoc _ _ _)
  have hReassocPairNondeg : Uniform2 (pair2 X (pair2 Rx (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀))) :=
    Locality.nondegenerate_comp_equiv c1 (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, hSndNondeg2, hXIndep⟩ := nondegenerate_pair_iff.1 hReassocPairNondeg
  obtain ⟨hRxNondeg, hRestNondeg, -⟩ := nondegenerate_pair_iff.1 hSndNondeg2
  let e : ((∀ α, Γ α) × (((∀ α, ResidueVector D (hU2 α)) × (∀ α, ResidueVector D (h α ^ 2)) × (∀ α, ResidueVector D (h α)) ×
      (∀ α, ResidueVector D (n α))) × (∀ α, ResidueVector D (n α)))) → ((∀ α, ResidueVector D (q α)) ≃ (∀ α, ResidueVector D (q α))) := fun p =>
    Equiv.addRight (fun α => coordReduce b (q α) (π α * lift2 b (fun j =>
      ((((p.2.1.2.1 α j).val * n α + (p.2.2 α j).val : ℕ) : ZMod (n α * h α ^ 2))))) -
      coordReduce b (q α) (lift2 b (p.2.1.1 α)))
  obtain ⟨hShearNondeg, hShearIndep⟩ := Indep.shearMatrix hX hXIndep e
  have hShearEq : (fun ω => e (pair2 Rx (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀) ω) (X ω)) =
      shiftedX2 b q hU2 h n π X U (packedCoordinate h n V₀ Y₀) := by
    funext ω α
    simp only [e, Equiv.coe_addRight, Pi.add_apply, shiftedX2, packedCoordinate]
    exact (add_sub_assoc _ _ _).symm
  rw [hShearEq] at hShearNondeg hShearIndep
  set zFamily := shiftedX2 b q hU2 h n π X U (packedCoordinate h n V₀ Y₀) with hExpZ
  have c2 : Uniform2 (pair2 zFamily (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀)) :=
    nondegenerate_pair_iff.2 ⟨hShearNondeg, hRestNondeg, hShearIndep.mono (Locality.factors_through_self _) (Locality.snd_factors_through_pair _ _)⟩
  have hTransformedTailNondeg : Uniform2 (pair2 U (pair2 (packedCoordinate h n V₀ Y₀) (translationOffset h n H L Y₀))) :=
    Locality.nondegenerate_comp_equiv hRestNondeg (Equiv.ofBijective _ (bijective_repackAuxTuple (D := D) h n hU2))
  have hUVWDetermined : determinedBy (pair2 U (pair2 (packedCoordinate h n V₀ Y₀) (translationOffset h n H L Y₀)))
      (pair2 Rx (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀)) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨-, ⟨hu, hWitness, hh, hl⟩, hy⟩ := hω
    show (U ω, packedCoordinate h n V₀ Y₀ ω, translationOffset h n H L Y₀ ω) = (U ω', packedCoordinate h n V₀ Y₀ ω', translationOffset h n H L Y₀ ω')
    unfold packedCoordinate translationOffset
    rw [hu, hWitness, hh, hl, hy]
  have hZPairNondeg : Uniform2 (pair2 zFamily (pair2 U (pair2 (packedCoordinate h n V₀ Y₀) (translationOffset h n H L Y₀)))) :=
    nondegenerate_pair_iff.2 ⟨hShearNondeg, hTransformedTailNondeg, hShearIndep.mono (Locality.factors_through_self _) hUVWDetermined⟩
  have f1 : determinedBy U (pair2 U (pair2 V₀ (pair2 H L))) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have f2 : determinedBy (packedCoordinate h n V₀ Y₀) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, hWitness, -, -⟩, hy⟩ := hω
    show packedCoordinate h n V₀ Y₀ ω = packedCoordinate h n V₀ Y₀ ω'
    unfold packedCoordinate
    rw [hWitness, hy]
  have hTransformedFactor : determinedBy (translationOffset h n H L Y₀) (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, -, hh, hl⟩, hy⟩ := hω
    show translationOffset h n H L Y₀ ω = translationOffset h n H L Y₀ ω'
    unfold translationOffset
    rw [hh, hl, hy]
  have hXExpand : ∀ ω α, X ω α = zFamily ω α + coordReduce b (q α) (lift2 b (U ω α)) -
      coordReduce b (q α) (π α * lift2 b (packedCoordinate h n V₀ Y₀ ω α)) := by
    intro ω α
    simp only [hExpZ, shiftedX2]
    abel
  have hXEqSubCorrection : ∀ ω α, X ω α = correctedZ b q hU2 h n π zFamily U V₀ ω α - coordReduce b (q α) (π α * lift2 b (Y₀ ω α)) := by
    intro ω α
    simp only [hExpZ, correctedZ, shiftedX2]
    rw [integerLift_packMixed, mul_add, coordReduce_add]
    abel
  let e2 : ((∀ α, Γ α) × (((∀ α, ResidueVector D (hU2 α)) × (∀ α, ResidueVector D (h α ^ 2)) × (∀ α, ResidueVector D (h α)) ×
      (∀ α, ResidueVector D (n α))) × (∀ α, ResidueVector D (n α)))) → ((∀ α, ResidueVector D (q α)) ≃ (∀ α, ResidueVector D (q α))) := fun p =>
    Equiv.addRight (fun α => coordReduce b (q α) (π α * lift2 b (p.2.2 α)))
  obtain ⟨hSecondShearNondeg, hTransformedIndep⟩ := Indep.shearMatrix hX hXIndep e2
  have hTransformEq2 : (fun ω => e2 (pair2 Rx (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀) ω) (X ω)) =
      correctedZ b q hU2 h n π zFamily U V₀ := by
    funext ω α
    simp only [e2, Equiv.coe_addRight, Pi.add_apply]
    rw [hXEqSubCorrection ω α]
    exact sub_add_cancel _ _
  rw [hTransformEq2] at hSecondShearNondeg hTransformedIndep
  have hJointNondeg3 : Uniform2 (pair2 (correctedZ b q hU2 h n π zFamily U V₀) (pair2 Rx (pair2 (pair2 U (pair2 V₀ (pair2 H L))) Y₀))) :=
    nondegenerate_pair_iff.2 ⟨hSecondShearNondeg, hSndNondeg2, hTransformedIndep⟩
  let reorderEquiv : ((∀ α, ResidueVector D (q α)) × (∀ α, Γ α) × (((∀ α, ResidueVector D (hU2 α)) × (∀ α, ResidueVector D (h α ^ 2)) ×
      (∀ α, ResidueVector D (h α)) × (∀ α, ResidueVector D (n α))) × (∀ α, ResidueVector D (n α)))) ≃
      ((∀ α, (ResidueVector D (q α) × ResidueVector D (n α)) × Γ α) × ((∀ α, ResidueVector D (hU2 α)) × (∀ α, ResidueVector D (h α ^ 2)) ×
      (∀ α, ResidueVector D (h α)) × (∀ α, ResidueVector D (n α)))) :=
    { toFun := fun p => (fun α => ((p.1 α, p.2.2.2 α), p.2.1 α), p.2.2.1)
      invFun := fun p => (fun α => (p.1 α).1.1, fun α => (p.1 α).2, p.2, fun α => (p.1 α).1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hReorderedNondeg := Locality.nondegenerate_comp_equiv hJointNondeg3 reorderEquiv
  have hF : Uniform2 (pair2 zFamily (pair2 U (pair2 (translationOffset h n H L Y₀) (packedCoordinate h n V₀ Y₀)))) :=
    Locality.nondegenerate_comp_equiv hZPairNondeg (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodComm _ _)))
  let φ : ((∀ α, ResidueVector D (q α)) × (∀ α, ResidueVector D (hU2 α)) × (∀ α, ResidueVector D (h α * n α)) ×
      (∀ α, ResidueVector D (n α * h α ^ 2))) ≃
      ((∀ α, ResidueVector D (q α)) × (∀ α, ResidueVector D (hU2 α)) × (∀ α, ResidueVector D (h α * n α)) ×
      (∀ α, ResidueVector D (n α * h α ^ 2))) :=
    { toFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      invFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j - (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      left_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp
      right_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp }
  have hF' : Uniform2 (pair2 zFamily (pair2 U (pair2 (translationOffset h n H L Y₀)
      (translatedCoordinate h n (packedCoordinate h n V₀ Y₀) (translationOffset h n H L Y₀))))) :=
    Locality.nondegenerate_comp_equiv hF φ
  obtain ⟨g, hg⟩ := conj' hF.1 hF'.1 (Locality.same_law_of_nondegenerate hF hF')
  refine ⟨Y₀, c1, c2, hZPairNondeg, f1, f2, hTransformedFactor, hXExpand, hXEqSubCorrection, hReorderedNondeg, g, ?_, ?_, ?_, ?_⟩
  · funext ω
    exact congrArg Prod.fst (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.2) (congrFun hg ω)

end ZeroEstimates.Field
