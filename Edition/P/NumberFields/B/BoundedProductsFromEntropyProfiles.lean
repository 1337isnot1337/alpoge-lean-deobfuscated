/- Reading edition
Derives a geodesic profile with zero error from an entropy cost condition and propagates a
uniform lower bound on weights to establish bounded product expansion.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities
import P.Arithmetic.W.WittCoordinateLawAssembly
import P.Auxiliary.L.LocalLawsAndBoxCouplings

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open ArithmeticCore.E (IntegerObservable JointLawApproximation HasEntropyCost)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem isGeodesicProfile_of_hasEntropyCost {β : Type} [Fintype β] {V : β → IntegerObservable} {w : β → ℝ} {I : Finset CoordSlot}
    (h : HasEntropyCost V w I) : JointLawApproximation V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self])⟩

private theorem threshold_le_combined_weight {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.hXAux ≤ z α) (l : σ × K.C) : K.hXAux ≤ K.flipFirstBlock z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ freeCoordinateCost K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.xs2.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem bounded_product_expansion_exists : BoundedProductExpansionReduction := by
  intro initialInput hStepStage hBaseStage replicate2 A n ι _ _ K dep τ hDerivAux3 hKey6
  obtain ⟨box_approx_restrict, -, -, -, -, -, -, exists_disjoint_box_family, box_approx_extend_shifted_family, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  have additionLawsExistIff := initialInput K dep τ hDerivAux3.num hKey6
  obtain ⟨hInj2, I₁, -, hYAux4⟩ := exists_disjoint_box_family (∅ : Finset CoordSlot) (K.flipFirstBlock (budget K dep ∘ Sum.inl))
  obtain ⟨hZeroSum, I₂, hdisj, hFinrank⟩ := exists_disjoint_box_family I₁ (K.flipFirstBlock (budget K dep ∘ Sum.inr))
  have hGeodesic := box_approx_extend_shifted_family hInj2 (K.flipFirstBlock (budget K dep ∘ Sum.inl)) 0 0 hZeroSum (fun _ _ => 0)
    (K.flipFirstBlock (budget K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ hFinrank hdisj (by intro b x y h; rfl) hYAux4.1
    (isGeodesicProfile_of_hasEntropyCost hYAux4) (fun _ => le_rfl) (by simp [AuxiliaryTheory.PrimeCoordinates.prob])
  set Z : LayeredIndex K dep × K.C → IntegerObservable := Sum.elim hInj2 hZeroSum ∘ Equiv.sumProdDistrib _ _ _ with hDataZ
  have hBaseRelation : JointLawApproximation Z (K.flipFirstBlock (budget K dep)) 0 := by
    have := box_approx_restrict _ _ _ hGeodesic (Equiv.sumProdDistrib (DigitLayerIndex K dep) (IsPlaneNorm dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [hDataZ]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have hLeftGeodesic : JointLawApproximation (Z ∘ Prod.map Sum.inl id) (K.flipFirstBlock (budget K dep ∘ Sum.inl)) 0 :=
    box_approx_restrict _ _ _ hBaseRelation ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hGeodesicFlip : JointLawApproximation (Z ∘ Prod.map (base_proof K dep τ) id) (K.flipFirstBlock (budget K dep ∘ base_proof K dep τ)) 0 :=
    box_approx_restrict _ _ _ hBaseRelation ⟨Prod.map (base_proof K dep τ) id, additionLawsExistIff.three_injective.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := hStepStage K hDerivAux3 (Z ∘ Prod.map Sum.inl id) (budget K dep ∘ Sum.inl) (activeLayerWeight K dep τ)
    hLeftGeodesic (fun x => (additionLawsExistIff.size (.inl x)).1) additionLawsExistIff.card.2.1 additionLawsExistIff.sum.1
  obtain ⟨yp, hSubseq, hyp, -⟩ := hStepStage K hDerivAux3 Z (budget K dep) (action2 K dep τ) hBaseRelation
    (fun x => (additionLawsExistIff.size x).1) additionLawsExistIff.card.1 additionLawsExistIff.sum.2.1
  have hSize20 : ∀ α : IsPlaneNorm dep, K.Size2 (IndexIntegrality.int α) ((budget K dep ∘ base_proof K dep τ) α) := fun α => by
    rw [← additionLawsExistIff.kind.2 α]
    exact (additionLawsExistIff.size _).1
  choose Θ hΘ using fun ω => hStepStage K hDerivAux3 (Z ∘ Prod.map (base_proof K dep τ) id) (budget K dep ∘ base_proof K dep τ)
    (exceptionRateNNReal K dep τ ω) hGeodesicFlip hSize20 additionLawsExistIff.card.2.2 (additionLawsExistIff.sum.2.2 ω)
  have ha0 : ∀ x : LayeredIndex K dep × Fin n, x.1 ∉ Set.range Sum.inl → prodA K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hInit : K.WittRepresentable Z (K.importedIteratedJumpAckermannBound _) (prodA K dep τ) y₀ (K.invLogPow 60) 100 1 :=
    hBaseStage K hDerivAux3.num Sum.inl Z _ _ _ _ _ _ hBaseRelation.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (LayeredIndex K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ additionLawsExistIff.card.1
  obtain ⟨U, h, hU⟩ := replicate2 K hDerivAux3.num Z (K.flipFirstBlock (budget K dep)) (K.importedIteratedJumpAckermannBound _) (prodA K dep τ) y₀ hBaseRelation
    (threshold_le_combined_weight hDerivAux3.num fun x => (additionLawsExistIff.size x).2) hcard hInit
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    hDisjoint7 := hdisj
    split2 := fun x c => hYAux4.1 (x, c)
    compat3 := fun x c => hFinrank.1 (x, c)
    hCoordFamily := hBaseRelation
    geodesicProfile := hGeodesicFlip
    hInitial2 := hy₀
    initial2 := hInit
    valid4 := ⟨hSubseq, hyp⟩
    nonneg3 := fun ω => (hΘ ω).2.1
    extend4 := fun ω => hBaseStage K hDerivAux3.num (base_proof K dep τ) Z _ _ _ _ _ _ hBaseRelation.1 additionLawsExistIff.three_injective
      additionLawsExistIff.kind.2 (additionLawsExistIff.extendSpec ω).1 (additionLawsExistIff.extendSpec ω).2 (hΘ ω).2.1
    replicate2 := hU }⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
