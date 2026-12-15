/- Reading edition
Derives a geodesic profile with parameter zero from an entropy cost hypothesis on a finite
weighted family.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic
import P.Auxiliary.L.LocalLawsAndBoxCouplings

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem isGeodesicProfile_zero_of_entropy {β : Type} [Fintype β] {V : β → IntegerObservable} {w : β → ℝ} {I : Finset CoordSlot}
    (h : HasEntropyCost V w I) : JointLawApproximation V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self])⟩

theorem boxApprox_holds : BoxApproxReduction := by
  intro infinite_depth_scaling_laws initialInput firstConsequence A d n ι _ _ K dep τ hDerivAux3 hKey6
  obtain ⟨box_approx_restrict, box_approx_marginal, -, -, -, -, -, exists_disjoint_box_family, box_approx_extend_shifted_family, -⟩ := infinite_depth_scaling_laws.var
  have additionLawsExistIff := initialInput K dep τ hDerivAux3.num hKey6
  have shifted_power_root_bound := firstConsequence K hDerivAux3.num (LayeredIndex K dep)
  obtain ⟨hInj2, I₁, -, hYAux4⟩ := exists_disjoint_box_family (∅ : Finset CoordSlot) (budget K dep ∘ Sum.inl)
  obtain ⟨hZeroSum, I₂, hdisj, hFinrank⟩ := exists_disjoint_box_family I₁ (budget K dep ∘ Sum.inr)
  have hGeodesic := box_approx_extend_shifted_family hInj2 (budget K dep ∘ Sum.inl) 0 0 hZeroSum (fun _ _ => 0) (budget K dep ∘ Sum.inr)
    (fun _ => 0) I₁ I₂ hFinrank hdisj (by intro b x y h; rfl) hYAux4.1 (isGeodesicProfile_zero_of_entropy hYAux4)
    (fun _ => le_rfl) (by simp [prob])
  have hBaseRelation : JointLawApproximation (Sum.elim hInj2 hZeroSum) (budget K dep) 0 := by
    convert hGeodesic using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have hLeftGeodesic : JointLawApproximation (Sum.elim hInj2 hZeroSum ∘ Sum.inl) (budget K dep ∘ Sum.inl) 0 :=
    box_approx_restrict _ _ _ hBaseRelation ⟨Sum.inl, Sum.inl_injective⟩
  have hGeodesicFlip : JointLawApproximation (Sum.elim hInj2 hZeroSum ∘ base_proof K dep τ) (budget K dep ∘ base_proof K dep τ) 0 :=
    box_approx_restrict _ _ _ hBaseRelation ⟨base_proof K dep τ, additionLawsExistIff.three_injective⟩
  obtain ⟨y₀, -, hy₀, -⟩ := hDerivAux3.exists_level_constant (Sum.elim hInj2 hZeroSum ∘ Sum.inl) (budget K dep ∘ Sum.inl) (activeLayerWeight K dep τ)
    (fun x => ⟨(additionLawsExistIff.size (.inl x)).1, box_approx_marginal _ _ _ hLeftGeodesic x⟩) additionLawsExistIff.card.2.1 additionLawsExistIff.sum.1
  obtain ⟨yp, hSubseq, hyp, -⟩ := hDerivAux3.exists_level_constant (Sum.elim hInj2 hZeroSum) (budget K dep) (action2 K dep τ)
    (fun x => ⟨(additionLawsExistIff.size x).1, box_approx_marginal _ _ _ hBaseRelation x⟩) additionLawsExistIff.card.1 additionLawsExistIff.sum.2.1
  choose Θ hΘ using fun ω => hDerivAux3.exists_level_constant (Sum.elim hInj2 hZeroSum ∘ base_proof K dep τ) (budget K dep ∘ base_proof K dep τ)
    (exceptionRateNNReal K dep τ ω) (fun x => ⟨(additionLawsExistIff.size _).1, box_approx_marginal _ _ _ hGeodesicFlip x⟩) additionLawsExistIff.card.2.2 (additionLawsExistIff.sum.2.2 ω)
  have ha0 : ∀ x : LayeredIndex K dep × Fin n, x.1 ∉ Set.range Sum.inl → prodA K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim hInj2 hZeroSum
    y₀ := y₀
    yp := yp
    Θ := Θ
    hDisjoint7 := hdisj
    split2 := fun x => hYAux4.1 x
    compat3 := fun x => hFinrank.1 x
    hCoordFamily := hBaseRelation
    geodesicProfile := hGeodesicFlip
    hInitial2 := hy₀
    initial2 := shifted_power_root_bound.ext Sum.inl _ _ _ _ _ _ _ Sum.inl_injective (fun _ _ => rfl) ha0 hy₀
    valid4 := ⟨hSubseq, hyp⟩
    nonneg3 := fun ω => (hΘ ω).2.1
    extend4 := fun ω => shifted_power_root_bound.ext (base_proof K dep τ) _ _ _ _ _ _ _ additionLawsExistIff.three_injective (additionLawsExistIff.extendSpec ω).1
      (additionLawsExistIff.extendSpec ω).2 (hΘ ω).2.1 }⟩

end ArithmeticCore.E.InfiniteDepthScaling
