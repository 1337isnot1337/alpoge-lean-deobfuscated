/- Reading edition
Shows that Gram pairings of reduced filtrations are unchanged when an injective index
embedding transports a prime power setup into a graded family model.
-/

module
public import P.AuxiliaryBounds.S.SphereCapPrimePowerModulusConditions
public import P.AuxiliaryBounds.S.SphereCapTransvectionRenaming

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_eq_of_component_swap {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    (Λ : w.StructuralData sc ν AlgNumbers a tolerance2) (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (hX : Uniform2 (fun o γ => X γ o)) (hConstants2 : κ → ν)
    (hinj : Function.Injective hConstants2) (hZeroTerm : ∀ α, Λ.part (hConstants2 α) = 0) (hft : ∀ α, K.IsAdmissibleModulus2 (AlgNumbers (hConstants2 α)))
    (X₀ : ∀ α, SampleDomain → ResidueVector w.D (AlgNumbers (hConstants2 α))) (hJointNondeg5 : Uniform2 (fun o => ((fun γ => X γ o), fun α => X₀ α o))) :
    pairing2 (w.restrictValue p (Λ.point2 X)) (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (hConstants2 α)) (K.extension_of_admissible_moduli hft) fun α => X (hConstants2 α))) =
      pairing2 (w.restrictValue p (Λ.point2 X)) (w.restrictValue p (K.U.sumAdmissibleExtensions (fun α => AlgNumbers (hConstants2 α)) (K.extension_of_admissible_moduli hft) X₀)) := by
  classical
  have hXCoordNondeg : ∀ γ, Uniform2 (X γ) := (nondegenerate_family_iff.1 hX).1
  let S := {γ : ν // γ ∉ Set.range hConstants2}
  let f : (∀ γ, ResidueVector w.D (AlgNumbers γ)) → (∀ γ : S, ResidueVector w.D (AlgNumbers γ.1)) × (∀ α, ResidueVector w.D (AlgNumbers (hConstants2 α))) :=
    fun x => (fun γ => x γ.1, fun α => x (hConstants2 α))
  have hcast : ∀ (b : ∀ α, ResidueVector w.D (AlgNumbers (hConstants2 α))) (α α' : κ) (e : hConstants2 α' = hConstants2 α),
      cast (congrArg (fun γ => ResidueVector w.D (AlgNumbers γ)) e) (b α') = b α := by
    intro b α α' e
    obtain rfl := hinj e
    rfl
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      funext γ
      by_cases h : γ ∈ Set.range hConstants2
      · obtain ⟨α, rfl⟩ := h
        exact congrFun (congrArg Prod.snd hxy) α
      · exact congrFun (congrArg Prod.fst hxy) ⟨γ, h⟩
    · rintro ⟨a', b⟩
      refine ⟨fun γ => if h : γ ∈ Set.range hConstants2 then
          cast (congrArg (fun γ => ResidueVector w.D (AlgNumbers γ)) h.choose_spec) (b h.choose) else a' ⟨γ, h⟩, ?_⟩
      refine Prod.ext (funext fun γ => ?_) (funext fun α => ?_)
      · simp only [f, dif_neg γ.2]
        rfl
      · have h : hConstants2 α ∈ Set.range hConstants2 := ⟨α, rfl⟩
        simp only [f, dif_pos h]
        exact hcast b α _ h.choose_spec
  let indexEquiv := Equiv.ofBijective f hf
  have hAB : Uniform2 (pair2 (fun o (γ : S) => X γ.1 o) (fun o α => X (hConstants2 α) o)) :=
    Locality.nondegenerate_comp_equiv hX indexEquiv
  let e2 := (indexEquiv.prodCongr (Equiv.refl (∀ α, ResidueVector w.D (AlgNumbers (hConstants2 α))))).trans
    ((Equiv.prodAssoc _ _ _).trans
      (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))
  have hNestedPairNondeg : Uniform2 (pair2 (pair2 (fun o (γ : S) => X γ.1 o) (fun o α => X₀ α o)) (fun o α => X (hConstants2 α) o)) :=
    Locality.nondegenerate_comp_equiv hJointNondeg5 e2
  obtain ⟨k, hRenameFst, hRenameSnd⟩ := Uniform2.conj_pair hAB (Uniform2.of_pair_left hNestedPairNondeg)
  have hoff : ∀ γ, γ ∉ Set.range hConstants2 → rename2 k (X γ) = X γ := fun γ h =>
    funext fun o => congrFun (congrFun hRenameFst o) ⟨γ, h⟩
  have hRenameXEqXZero : ∀ α, rename2 k (X (hConstants2 α)) = X₀ α := fun α => funext fun o => congrFun (congrFun hRenameSnd o) α
  have hKFixesPoint : k • Λ.point2 X = Λ.point2 X := by
    rw [TransvectionRenaming.smul_point_to_model_of_rename Λ X (fun γ => rename2 k (X γ)) hXCoordNondeg k (fun γ => rfl)]
    unfold Setup2.StructuralData.point2
    congr 1
    funext γ
    by_cases h : γ ∈ Set.range hConstants2
    · obtain ⟨α, rfl⟩ := h
      simp [hZeroTerm α]
    · exact congrArg (Λ.part γ) (hoff γ h)
  have hKSmulRestrictedEq : k • K.U.sumAdmissibleExtensions (fun α => AlgNumbers (hConstants2 α)) (K.extension_of_admissible_moduli hft) (fun α => X (hConstants2 α)) =
      K.U.sumAdmissibleExtensions (fun α => AlgNumbers (hConstants2 α)) (K.extension_of_admissible_moduli hft) X₀ := by
    unfold Setup2.UniformScaleFamily.sumAdmissibleExtensions
    rw [smul_finset_box_sum]
    congr 1
    funext α
    rw [(K.U.familyOfModulus α _ _ _).eqv k _ (hXCoordNondeg (hConstants2 α)), hRenameXEqXZero α]
  have hReduceSmul : ∀ y : w.W.M.F, w.restrictValue p (k • y) = k • w.restrictValue p y := fun y => LocalExpansionData.reduce_action _ _ k y
  rw [← inner_smul_smul2 k (w.restrictValue p (Λ.point2 X)), ← hReduceSmul, ← hReduceSmul, hKFixesPoint, hKSmulRestrictedEq]

end ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection2
