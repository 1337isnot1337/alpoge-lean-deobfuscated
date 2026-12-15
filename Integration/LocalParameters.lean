import RationalAbc.LocalEstimate.Choice
import P.M57609

/-!
# The two numerical inputs to the original local estimate

The height bound uses only the Witt coordinate index and numerical
definitions. The scale estimate takes two records. Unpack the original
hypotheses and substitute the prescribed box before applying the
standalone proof. This avoids identifying two separately declared
Lean structures.
-/

namespace RationalAbcReading.Original

open w439130.w873140

-- Project 11 · P.M50915 · lines 49–53 · adapted
theorem scaleInequalities : w344962 := by
  intro b n a e σ P h hP
  subst P
  obtain ⟨hb, hn, he, ha, hσ⟩ := h
  exact LocalEstimate.scale_inequalities b n a e σ _ ⟨hb, hn, he, ha, hσ⟩ rfl

-- Project 11 · P.M84465 · lines 71–203 · adapted
theorem explicitHeightBounds : w147890 :=
  LocalEstimate.explicit_height_bounds

end RationalAbcReading.Original
