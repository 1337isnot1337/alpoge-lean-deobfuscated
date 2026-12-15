/- Reading edition
Shows that every finite family of logarithmic forms admits a common size bound and
coordinate selection satisfying the Gaussian rank condition.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework
public import P.Arithmetic.B.BoundedGaussianRankForms

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights

theorem log_form_bounded_presentation : LogFormBoundedPresentation := fun P m k N f hf =>
  LogFormBoundedPresentation.exists_bounded_forms_with_gaussian_rank P m k N f hf

end ArithmeticCore.EffectiveHeights
