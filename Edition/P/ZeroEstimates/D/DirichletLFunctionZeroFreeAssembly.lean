/- Reading edition
Combines quantitative unbounded-limit estimates with Frobenius share properties to
establish the Galois share-kernel bound, then deduces half-plane nonvanishing and the
critical-line zero property for Dirichlet L-functions.
-/

module
public import P.ZeroEstimates.R.RiemannHypothesisFromAssembledInputs
public import P.ZeroEstimates.F.FieldHypothesesAssembly
public import P.ZeroEstimates.D.DirichletGRHFromShareKernelAndRH

@[expose] public section

noncomputable section
namespace ZeroEstimates

theorem galois_shareKernelBound : FieldBounds.galoisShareKernelHypothesis := fun L _ _ _ δ hDeltaLow hδ =>
  primeSumBound_of_weakBound (frobeniusShare_isShare L) hDeltaLow hδ.le
    (Field.Quantitative2.estimate_of_unbounded_limit_data L (Field.Quantitative2.unbounded_limit_data_of_hypotheses Field.Quantitative2.main_hypotheses_hold L) δ hDeltaLow hδ)

theorem dirichletL_ne_zero_of_re_gt_half : dirichletZeroFreeRightHalfPlane :=
  FieldBounds.dirichlet_zero_free_of_kernel_and_rh galois_shareKernelBound riemann_hypothesis

theorem dirichlet_grh : GeneralizedRiemannHypothesis :=
  FieldBounds.dirichlet_grh_of_kernel_and_rh galois_shareKernelBound riemann_hypothesis

end ZeroEstimates
