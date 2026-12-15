/- Reading edition
Combines a bounded log form presentation with an imported Lang and Vojta style hypothesis
to derive the logarithmic form height counting bound.
-/

module
public import P.Arithmetic.S.SpecializationModelExistence
public import P.AdditionalResults.L.LogFormHeightCountingBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.HeightBoundSpecialization

open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

theorem log_form_counting_of_lang_vojta (hF : LogFormBoundedPresentation) (G : ℕ → ℕ) (h : ImportedLangVojtaWith G) :
    LogFormHeightCountingBound := by
  intro P m f _ hfAdmissible hind
  obtain ⟨g, T, hb, hfr⟩ := hF P m 0 (P.n + 1) f hfAdmissible
  obtain ⟨U, _, hU⟩ := exists_model_avoiding_exceptional P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb hfr hind F _ (specialises_of_model_hom P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end ArithmeticCore.EffectiveHeights.HeightBoundSpecialization
