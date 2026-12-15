/- Reading edition
Uses algebraicity of the algebraic closure over ℚ and the normalized number field height
formula to derive the stated height properties.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.A.AbsoluteProjectiveHeightIdentities
set_option autoImplicit false

open CanonicalHeights2.P.AbsoluteProjectiveHeight in
theorem CanonicalHeights2.P.height_properties_of_number_field_eq (he : CanonicalHeights2.HeightNormalization) : CanonicalHeights2.ProjectiveHeightLaws := fun _ _ _ _ x y =>
  have : Algebra.IsAlgebraic ℚ CanonicalHeights2.Q := AlgebraicClosure.isAlgebraic ℚ
  ⟨height_nonneg6 (h := @CanonicalHeights2.ht) he x, fun x' ⟨_, n, e⟩ => e ▸ height_smul_of_ne_zero (h := @CanonicalHeights2.ht) he x' n, height_comp_ring_hom (h := @CanonicalHeights2.ht) he x, height_tensor_eq_add (h := @CanonicalHeights2.ht) he x y, height_monomials_eq_mul (h := @CanonicalHeights2.ht) he x,
    height_le_of_zero_or_torsion_mul (h := @CanonicalHeights2.ht) he x y, hJT (h := @CanonicalHeights2.ht) he x y, fun a => height_matrix_mul_vec_le (h := @CanonicalHeights2.ht) he x fun p => a p.1 p.2⟩
