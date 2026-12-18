/- Reading edition
Defines, as a `Prop` only, computability of the composed kappa constant, and proves
computability of `splitSubspaceCountBound`. From computability of the bound and threshold
functions together with imported height, wedge, successive-minima, determinant, rigidity
and scaling hypotheses, in varying combinations, it then proves computable split-subspace,
general subspace and zero-sum proximity bounds. Warning: `RigidSubspaceHeightBound3` and
`rigid_exponent_constant_computable` are shared names; the second states computability of
`splitSubspaceCountBound`, with no rigid exponent constant in its statement.
-/

module
public import P.Roth.S.SubspaceAndUnitEquationBoundAssembly
public import P.Roth.A.ArithmeticAnnihilatorBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

variable {boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ triangularMinimaBound C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {exponentFn : ℕ → ℕ}

def ComposedKappaComputable : Prop :=
  ∀ (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), Computable B →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => cF p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => kappa30_2 (importedKappa29 B cF) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

theorem rigid_exponent_constant_computable : Computable splitSubspaceCountBound :=
  show Computable fun n : ℕ => 4 ^ n * n * (n + 1) from
    computable_nat_mul (computable_nat_mul (computable_nat_pow (computable_nat_const 4) Computable.id) Computable.id) (computable_nat_add Computable.id (computable_nat_const 1))

theorem computable_split_subspace_bound_of_inputs
    (hGrowthComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => boundFun p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hTriangularMinimaComp : Computable fun p : ℕ × ℕ × ℕ => triangularMinimaBound p.1 p.2.1 p.2.2)
    (hC7Comp : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hCsComp : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hExpComp : Computable exponentFn)
    (hH : IntegralNormalHeightBound boundFun) (hG : InitialWedgeHeightFromHypotheses) (hE : UniformSplitSubspaceFromHypotheses)
    (h1 : SuccessiveMinimaExist) (h3 : SuccessiveMinimaProductBound C₃) (he : TriangularMinimaBasisBound triangularMinimaBound) (hcb : CompoundMatrixIdentities) (hdm : DeterminantMinProductBound)
    (hdu : UltrametricDeterminantBound) (hw : ComplementaryWedgeNormal) (h7 : MinimaGapImpliesWedgeRigidity C₇) (hRigidSubspaceHeight : RigidSubspaceHeightBound3) (hn : SmallNormalToProperSubspace)
    (hs : IntegralFormScalingBound Cₛ) (hp : IntegralVectorScalingBound exponentFn) : ComputableSplitSubspaceBound :=
  ⟨fun p => assembledSubspaceThreshold boundFun C₃ triangularMinimaBound C₇ Cₛ exponentFn p.1 p.2.1 p.2.2.1 p.2.2.2, splitSubspaceCountBound,
    computable_subspace_constant hGrowthComp c₃ hTriangularMinimaComp hC7Comp hCsComp hExpComp Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    rigid_exponent_constant_computable, finiteness_of_auxiliary_bounds hH hG hE h1 h3 he hcb hdm hdu hw h7 hRigidSubspaceHeight hn hs hp⟩

theorem computable_subspace_bound_of_inputs
    (hGrowthComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => boundFun p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hTriangularMinimaComp : Computable fun p : ℕ × ℕ × ℕ => triangularMinimaBound p.1 p.2.1 p.2.2)
    (hC7Comp : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hCsComp : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hExpComp : Computable exponentFn)
    (hH : IntegralNormalHeightBound boundFun) (hG : InitialWedgeHeightFromHypotheses) (hE : UniformSplitSubspaceFromHypotheses)
    (h1 : SuccessiveMinimaExist) (h3 : SuccessiveMinimaProductBound C₃) (he : TriangularMinimaBasisBound triangularMinimaBound) (hcb : CompoundMatrixIdentities) (hdm : DeterminantMinProductBound)
    (hdu : UltrametricDeterminantBound) (hw : ComplementaryWedgeNormal) (h7 : MinimaGapImpliesWedgeRigidity C₇) (hRigidSubspaceHeight : RigidSubspaceHeightBound3) (hn : SmallNormalToProperSubspace)
    (hs : IntegralFormScalingBound Cₛ) (hp : IntegralVectorScalingBound exponentFn) (hF : HeightAndSuccessiveMinimaProperties) : ComputableSubspaceBound :=
  ⟨fun p => max (assembledSubspaceThreshold boundFun C₃ triangularMinimaBound C₇ Cₛ exponentFn p.1 p.2.1 p.2.2.1 p.2.2.2) (splitSubspaceCountBound p.1),
    Primrec.nat_max.to_comp.comp
      (computable_subspace_constant hGrowthComp c₃ hTriangularMinimaComp hC7Comp hCsComp hExpComp Computable.fst (Computable.fst.comp Computable.snd)
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (rigid_exponent_constant_computable.comp Computable.fst),
    effective_bounds_of_inputs2 hH hG hE h1 h3 he hcb hdm hdu hw h7 hRigidSubspaceHeight hn hs hp hF⟩

theorem computable_zero_sum_proximity_bound_of_inputs
    (hGrowthComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => boundFun p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hTriangularMinimaComp : Computable fun p : ℕ × ℕ × ℕ => triangularMinimaBound p.1 p.2.1 p.2.2)
    (hC7Comp : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2) (hExpComp : Computable exponentFn)
    (hH : IntegralNormalHeightBound boundFun) (hG : InitialWedgeHeightFromHypotheses) (hE : UniformZeroSumProximityFromHypotheses)
    (h1 : SuccessiveMinimaExist) (h3 : SuccessiveMinimaProductBound C₃) (he : TriangularMinimaBasisBound triangularMinimaBound) (hcb : CompoundMatrixIdentities) (hdm : DeterminantMinProductBound)
    (hdu : UltrametricDeterminantBound) (hw : ComplementaryWedgeNormal) (h7 : MinimaGapImpliesWedgeRigidity C₇) (hp : IntegralVectorScalingBound exponentFn)
    (hsub : RigidTailForcesVanishingSubsum) : ComputableZeroSumProximityBound :=
  ⟨fun p => importedKappa39 boundFun C₃ triangularMinimaBound C₇ exponentFn p.1 p.2.1 p.2.2,
    computable_subspace_constant (Cₛ := fun _ _ _ => 0) hGrowthComp c₃ hTriangularMinimaComp hC7Comp (Computable.const 0) hExpComp Computable.fst
      (computable_nat_add Computable.fst (computable_nat_const 1)) (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd),
    bound_chain_of hH hG hE h1 h3 he hcb hdm hdu hw h7 hp hsub⟩

end ArithmeticCore.Roth2.Subspace2
