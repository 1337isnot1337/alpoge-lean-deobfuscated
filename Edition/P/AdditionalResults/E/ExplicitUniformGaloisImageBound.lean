/- Reading edition
Converts explicit Galois image bounds into a uniform double exponential bound and
specializes the fixed-degree height inequality at parameter ten.
-/

import P.NumberFields.F.FixedDegreeAbcDerivation
import P.AdditionalResults.G.GaloisImageStructuralInputs
import P.AdditionalResults.H.HeightBoundsToGaloisImageEstimates

namespace LargeGaloisImages

theorem uniform_of_explicit_tower_bounds {a e b : ℕ} (h : GaloisImages2.ArithBounds (StatementData.expTower 2 a) (2 ^ e)) (h₁ : 9 ≤ e) (h₂ : e ≤ a)
    (h₃ : a + e + 36 ≤ b) : GaloisImages2.Uniform3 (2 ^ 2 ^ b) := mono (galois_image_input_of_components _ _ h) (le_pow_bound h₁ h₂ h₃)

theorem importedStrengthenedLargeImageExplicitBound : GaloisImages2.Uniform3 (2 ^ 2 ^ 2 ^ 20) :=
  uniform_of_explicit_tower_bounds (explicit_bounds_of_height_inequality (ArithmeticCore.NumberFields.Bounded2.FixedDegree3.inequality_fixed_degree2 10)) (by norm_num) (by norm_num) (by norm_num)

end LargeGaloisImages
