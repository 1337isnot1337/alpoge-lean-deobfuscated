/- Reading edition
Combines three reductions from bounded presentations of logarithmic forms to uniform
model, sharp discriminant and logarithmic form counting bounds.
-/

module
public import P.Arithmetic.U.UniformPairConjectureFromVojta
public import P.Arithmetic.S.SharpPairHeightBoundDerivation
public import P.Arithmetic.L.LogFormCountingFromLangVojta

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights

theorem height_bound_specialization : HeightBoundSpecialization := fun hF G =>
  ⟨HeightBoundSpecialization.uniform_pair_conjecture_of_vojta hF G, fun _ => HeightBoundSpecialization.sharp_pair_bound_of_log_forms hF G,
    HeightBoundSpecialization.log_form_counting_of_lang_vojta hF G⟩

end ArithmeticCore.EffectiveHeights
