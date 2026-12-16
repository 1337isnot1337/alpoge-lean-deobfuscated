/- Reading edition
Establishes a conditional cancellation result involving two coordinate gradings and the
reduction of a coordinate form shifted by a prime power multiple of another.
-/

import P.NumberFields.C.CrossLevelFiltrationEstimatesPart2
import P.NumberFields.C.CoordinateHyperplaneRepresentationPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

open PrimeCoordinates LowBlockEstimates MixedLift in
theorem sheared_coordinate_cancellation : CrossLevelSumCancellation := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c baseFun N N' _ hReductionBound hunif hNSpec hNBound hDivMulLe hNPrimeAux
  have hγ := ok.pf
  have hγ' : isWindowWeight p (lam • windowOne p - identityIndicatorWeight U) := (isWindowWeight_windowOne.smul lam).sub2 hγ.1.1
  have hj : o + 1 ≤ m + 1 := ho
  set V := coordForm ι (basisVector 0 : LevelVector p o)
  set E := coordForm ι (basisVector 1 : LevelVector p m)
  set I₀ := pairIndexImage (p ^ (o + 1)) ι {0}
  set I₁ := pairIndexImage (p ^ (m + 1)) ι {1}
  have hd : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [I₀, I₁, Finset.image_singleton, Finset.mem_singleton] at h₁ h₂
    rw [h₁, digitIndex, digitIndex] at h₂
    exact absurd (ι.injective (Prod.ext_iff.1 h₂).2) (by decide)
  have hVDepends : DependsOn V (I₀ : Set CoordSlot) := tripleForm_dependsOn_image ι Finsupp.support_single_subset
  have hEDepends : DependsOn E (I₁ : Set CoordSlot) := tripleForm_dependsOn_image ι Finsupp.support_single_subset
  have hV : Uniform2 V := nondegenerate_basis 0
  have hE : Uniform2 E := nondegenerate_basis 1
  have hIndepVE : Indep V E := indep_of_disjoint_supports hVDepends hEDepends hd
  have hNPrimeUp : N'.up = S.G (identityIndicatorWeight U) (o + 1) (o + 1) V := by
    rw [hDivMulLe, S.extendedRep_of_fg (Submodule.fg_span_singleton _), ← linePoint_full,
      S.finiteBlockFiltration_linePoint hγ (show IsPrimitive2 (basisVector 0 : LevelVector p o) from basis_isPrimitive 1 0) le_rfl]
  have hNUp : N.up = S.G (identityIndicatorWeight U) (m + 1) (m + 1) E := by
    rw [hNSpec, S.extendedRep_of_fg (Submodule.fg_span_singleton _), ← linePoint_full,
      S.finiteBlockFiltration_linePoint hγ (show IsPrimitive2 (basisVector 1 : LevelVector p m) from basis_isPrimitive 1 1) le_rfl]
  have hNPrimeDown : N'.down2 = S.co (identityIndicatorWeight U) lam (o + 1) V ⊞₂ lam • indexElement W I₀ :=
    hNPrimeAux.trans (coordinate_filtration_renaming p W Dg S U lam o ι 0 hU hI ok).1
  have hNDown : N.down2 = S.co (identityIndicatorWeight U) lam (m + 1) E ⊞₂ lam • indexElement W I₁ :=
    hNBound.trans (coordinate_filtration_renaming p W Dg S U lam m ι 1 hU hI ok).1
  have hCoeffV := co_mem S hγ hV lam
  have hCoeffE := co_mem S hγ hE lam
  have hGenConeV := generator_polar_fixed S hγ hV
  have hGenConeE := generator_polar_fixed S hγ hE
  have down2 : N'.down2 ⊞₂ N.down2 =
      (S.co (identityIndicatorWeight U) lam (o + 1) V ⊞₂ S.co (identityIndicatorWeight U) lam (m + 1) E) ⊞₂ lam • indexElement W (I₀ ∪ I₁) := by
    rw [hNPrimeDown, hNDown, SupportedStabilizerProjections.box_index_shift_disjoint_union hd (hCoeffV.2.supported_on_of_depends_on hVDepends) (hCoeffE.2.supported_on_of_depends_on hEDepends)]
  have top : (S.G (identityIndicatorWeight U) (o + 1) (o + 1) V ⊞₂ S.G (identityIndicatorWeight U) (m + 1) (m + 1) E) ⊞₂
      (S.co (identityIndicatorWeight U) lam (o + 1) V ⊞₂ S.co (identityIndicatorWeight U) lam (m + 1) E) = lam • partitionValue W (restrictTo (I₀ ∪ I₁)) := by
    have hBoxV := polar_fixed_pair_generator_complement S hγ ok.le hV
    rw [(indep_product_formulas hIndepVE hGenConeV.1 hCoeffV.1 hBoxV.box hGenConeV.2 hCoeffV.2 hGenConeE.2 hCoeffE.2).2.2, S.generator_box_co_eq_smul_partition hγ ok.le hV,
      S.generator_box_co_eq_smul_partition hγ ok.le hE, ← smul_box, partition_basis_eq_pair, partition_basis_eq_pair, ← partitionElement_disjoint_union hd]
  have hCombinedProp : Uniform2 (pair2 baseFun E) := by
    have e : shearedPair baseFun E 0 false = baseFun := funext fun ω => by simp [shearedPair]
    have := MixedLift.uniform_pair_of_joint_uniform hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : SampleDomain → ZMod (p ^ (m + 1)) := fun ω => baseFun ω + κ * E ω
  set reducedY : SampleDomain → ZMod (p ^ (o + 1)) := fun ω => reduce2 p (o + 1) (Y ω)
  have hYE : Uniform2 (pair2 Y E) := DigitCombination.nondegenerate_shear2 hCombinedProp κ
  have hY : Uniform2 Y := (uniform_pair_iff.1 hYE).1
  have hReducedYProp : Uniform2 reducedY := RowInterpolation.nondegenerate_reduce hj hY
  have split : ∀ ω, reducedY ω = V ω + reduce2 p (o + 1) κ * reduce2 p (o + 1) (E ω) := fun ω => by
    simp only [reducedY, Y]
    rw [reduce_add hj, reduce_mul hj, ← congrFun hReductionBound ω]
  have hIndepReducedE : Indep reducedY E :=
    (uniform_pair_iff.1 hYE).2.2.mono (fun ω ω' e => congrArg (reduce2 p (o + 1)) e) fun _ _ e => e
  have hGReducedEq : S.G (identityIndicatorWeight U) (o + 1) (o + 1) reducedY = S.G (identityIndicatorWeight U) (m + 1) (o + 1) Y := by
    rw [S.generator_full_eq_scheme]
    rfl
  have low : ∀ γ, S.G γ (m + 1) (o + 1) baseFun = S.G γ (o + 1) (o + 1) V := fun γ => by
    rw [← S.generator_up le_rfl hj]
    exact congrArg _ hReductionBound
  have hSumEq : ∀ γ, isWindowWeight p γ → S.G γ (o + 1) (o + 1) V ⊞₂ S.G γ (m + 1) (m + 1) E =
      S.G γ (m + 1) (o + 1) Y ⊞₂ S.G γ (m + 1) (m + 1) E := fun γ hGammaAdm => by
    have sh := S.generator_digit_relation_pow_mul hGammaAdm hj le_rfl (by omega : o + 1 ≤ m + 1 + c) 1 baseFun E hCombinedProp
    simp only [mul_one] at sh
    rw [← low γ]
    exact sh.symm
  have hCoExpand : ∀ n (Z : SampleDomain → ZMod (p ^ n)),
      S.co (identityIndicatorWeight U) lam n Z = S.G (lam • windowOne p - identityIndicatorWeight U) n n Z ⊞₂ lam • complementDigitSum Dg n Z := fun n Z => by
    rw [S.generator_full_eq_scheme]
    rfl
  have hDgV : InFixedPolar (lam • complementDigitSum Dg (o + 1) V) ∧ Invariant2 V (lam • complementDigitSum Dg (o + 1) V) :=
    ⟨((WindowWeightScheme.complement_digit_sum_symmetric2 (D := Dg) _).inFixedPolar _ hV).smul lam, (stabilizer_fixed_closed_subcone _).1.smul lam _ ((WindowWeightScheme.complement_digit_sum_symmetric2 (D := Dg) _).eqv.invariant_of_uniform hV)⟩
  have hDgE : InFixedPolar (lam • complementDigitSum Dg (m + 1) E) ∧ Invariant2 E (lam • complementDigitSum Dg (m + 1) E) :=
    ⟨((WindowWeightScheme.complement_digit_sum_symmetric2 (D := Dg) _).inFixedPolar _ hE).smul lam, (stabilizer_fixed_closed_subcone _).1.smul lam _ ((WindowWeightScheme.complement_digit_sum_symmetric2 (D := Dg) _).eqv.invariant_of_uniform hE)⟩
  have hGenConePrimeV := generator_polar_fixed S hγ' hV
  have hGenConePrimeE := generator_polar_fixed S hγ' hE
  have hCoSum : S.co (identityIndicatorWeight U) lam (o + 1) V ⊞₂ S.co (identityIndicatorWeight U) lam (m + 1) E =
      (S.G (lam • windowOne p - identityIndicatorWeight U) (o + 1) (o + 1) V ⊞₂ S.G (lam • windowOne p - identityIndicatorWeight U) (m + 1) (m + 1) E) ⊞₂
        (lam • complementDigitSum Dg (o + 1) V ⊞₂ lam • complementDigitSum Dg (m + 1) E) := by
    rw [hCoExpand, hCoExpand, (indep_product_formulas hIndepVE hGenConePrimeV.1 hDgV.1 (hCoExpand _ V ▸ hCoeffV.1) hGenConePrimeV.2 hDgV.2 hGenConePrimeE.2 hDgE.2).2.2]
  have hSubLeft : (I₀ : Set CoordSlot) ⊆ (I₀ ∪ I₁ : Finset CoordSlot) := Finset.coe_subset.2 Finset.subset_union_left
  have hSubRight : (I₁ : Set CoordSlot) ⊆ (I₀ ∪ I₁ : Finset CoordSlot) := Finset.coe_subset.2 Finset.subset_union_right
  have hx : SupportedOn (I₀ ∪ I₁) (S.G (identityIndicatorWeight U) (o + 1) (o + 1) V ⊞₂ S.G (identityIndicatorWeight U) (m + 1) (m + 1) E) :=
    (supported_on_closed_subcone _).1.box _ (hGenConeV.2.supported_on_of_depends_on (hVDepends.mono hSubLeft)) _ (hGenConeE.2.supported_on_of_depends_on (hEDepends.mono hSubRight))
  have hxc : InFixedPolar (S.co (identityIndicatorWeight U) lam (o + 1) V ⊞₂ S.co (identityIndicatorWeight U) lam (m + 1) E) ∧
      SupportedOn (I₀ ∪ I₁) (S.co (identityIndicatorWeight U) lam (o + 1) V ⊞₂ S.co (identityIndicatorWeight U) lam (m + 1) E) :=
    ⟨LevelFunctionOrder.inFixedPolar_box_of_nondegenerate (S.co_symmetric hγ lam (o + 1)) (S.co_symmetric hγ lam (m + 1)) (uniform_pair_iff.2 ⟨hV, hE, hIndepVE⟩),
      (supported_on_closed_subcone _).1.box _ (hCoeffV.2.supported_on_of_depends_on (hVDepends.mono hSubLeft)) _ (hCoeffE.2.supported_on_of_depends_on (hEDepends.mono hSubRight))⟩
  obtain ⟨-, -, -, hSupportMem⟩ := opposite_of_add_eq_smul_top (B := CoordBlock.ofFinset (I₀ ∪ I₁)) ⟨hxc.1, copySupport_on_iff2.2 hxc.2⟩ (copySupport_on_iff2.2 hx)
    (by rw [copySupport_top]; exact top)
  rw [hNPrimeUp, hNUp, down2, ← copySupport_neg2]
  have hConeMem := (generator_polar_fixed S hγ hReducedYProp).2
  refine hSupportMem _ (copySupport_on_iff2.2 (hConeMem.supported_on_of_depends_on fun ω ω' h => ?_)) ?_
  · rw [split, split, hVDepends fun n hn => h n (hSubLeft hn), hEDepends fun n hn => h n (hSubRight hn)]
  have mass : MetricCone.pairing2 (S.G (identityIndicatorWeight U) (o + 1) (o + 1) reducedY) (partitionValue W (restrictTo (I₀ ∪ I₁))) =
      ((o + 1 : ℕ) : ℝ) * logIntegral p (identityIndicatorWeight U) := by
    have hPartV : partitionValue W V = partitionValue W (restrictTo I₀) := partition_basis_eq_pair 0
    have hPartE : partitionValue W E = partitionValue W (restrictTo I₁) := partition_basis_eq_pair 1
    have e : partitionValue W (restrictTo (I₀ ∪ I₁)) = partitionValue W (pair2 reducedY E) := by
      rw [partitionElement_disjoint_union hd, ← hPartV, ← hPartE, ← (partitionElement_pair_of_indep hIndepVE).1]
      refine partitionElement_eq_of_refines (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        have h₁ := split ω
        have h₂ := split ω'
        rw [show reducedY ω = reducedY ω' from e₁, show E ω = E ω' from e₂] at h₁
        exact add_right_cancel (h₁.symm.trans h₂)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        show reducedY ω = reducedY ω'
        rw [split, split, show V ω = V ω' from e₁, show E ω = E ω' from e₂]
    rw [e, (gram_pair_of_indep_fixed hIndepReducedE hConeMem).1, inner_comm, S.gram_partition_generator hγ le_rfl hReducedYProp]
  rw [copySupport_top, mass, hGReducedEq, hSumEq _ hγ, hCoSum, hSumEq _ hγ']
  have pos : ∀ u, FixedByFiniteCoordStabilizer u → 0 ≤ MetricCone.pairing2 (S.G (identityIndicatorWeight U) (m + 1) (o + 1) Y) u := fun u hu =>
    gram_nonneg_of_le_self (S.up_symmetric hγ hj) (S.generator_mono hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, hGenConeE.2.mono (determinedBy_restrictTo_of_dependsOn hEDepends)⟩
  have n₂ := pos _ ⟨I₁, hGenConePrimeE.2.mono (determinedBy_restrictTo_of_dependsOn hEDepends)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (stabilizer_fixed_closed_subcone _).1.box _ (hDgV.2.mono (determinedBy_restrictTo_of_dependsOn (hVDepends.mono hSubLeft))) _
    (hDgE.2.mono (determinedBy_restrictTo_of_dependsOn (hEDepends.mono hSubRight)))⟩
  have b₁ := inner_add_le_inner_box (S.G (identityIndicatorWeight U) (m + 1) (o + 1) Y) (S.G (identityIndicatorWeight U) (m + 1) (o + 1) Y)
    (S.G (identityIndicatorWeight U) (m + 1) (m + 1) E)
  have b₂ := inner_add_le_inner_box (S.G (identityIndicatorWeight U) (m + 1) (o + 1) Y)
    (S.G (lam • windowOne p - identityIndicatorWeight U) (m + 1) (o + 1) Y ⊞₂ S.G (lam • windowOne p - identityIndicatorWeight U) (m + 1) (m + 1) E)
    (lam • complementDigitSum Dg (o + 1) V ⊞₂ lam • complementDigitSum Dg (m + 1) E)
  have b₃ := inner_add_le_inner_box (S.G (identityIndicatorWeight U) (m + 1) (o + 1) Y) (S.G (lam • windowOne p - identityIndicatorWeight U) (m + 1) (o + 1) Y)
    (S.G (lam • windowOne p - identityIndicatorWeight U) (m + 1) (m + 1) E)
  have g₁ := S.gram (identityIndicatorWeight U) (identityIndicatorWeight U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (identityIndicatorWeight U) (lam • windowOne p - identityIndicatorWeight U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * logIntegral p (identityIndicatorWeight U)) =
      ((o + 1 : ℕ) : ℝ) * logInner p (identityIndicatorWeight U) (identityIndicatorWeight U) + ((o + 1 : ℕ) : ℝ) * logInner p (identityIndicatorWeight U) (lam • windowOne p - identityIndicatorWeight U) := by
    rw [← mul_add, integral_self_add_complement hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * logIntegral p (identityIndicatorWeight U)) ≤ _
  linarith

end ArithmeticCore.NumberFields.AuxiliaryEstimates
