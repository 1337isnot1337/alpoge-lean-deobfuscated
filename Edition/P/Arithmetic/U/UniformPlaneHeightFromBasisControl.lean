/- Reading edition
Combines a controlled basis existence hypothesis with plane model estimates and
monotonicity in the height bound to obtain a uniform plane height bound.
-/

module
public import P.Arithmetic.H.HalvingArgumentForIntegralBases
public import P.Arithmetic.P.PlaneModelHeightsFromFourCanonicalBases

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField IsDedekindDomain StatementData Module

private lemma HasPlaneModel2.mono {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : HasPlaneModel2 F K n B) (hB : B ≤ B') : HasPlaneModel2 F K n B' := by
  obtain ⟨z, G, hz, hG, hContainsBounded, hMonicRelation, hHeightBound⟩ := h
  exact ⟨z, G, hz, hG, hContainsBounded, hMonicRelation, hHeightBound.trans hB⟩

theorem uniform_plane_height_of_basis_control (h : UniformSmallSizeEstimate) : UniformPlaneHeightBound := by
  intro g d hg
  obtain ⟨c, C, -, hadm⟩ := h.exists_basis_of_controlled_size (d := d) hg
  obtain ⟨C', hC', hBound⟩ := plane_model_bound_of_bounded_basis hg d
  refine ⟨C' * max 1 C * (1 + Real.log c.factorial), ?_⟩
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', hSSub, hSValid, hsize⟩ := exists_enlargement_avoiding_small_ints c S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    exists_integral_spanning_basis hg F hd K L hgen S' fun l hl => hS l fun h => hl (hSSub h)
  obtain ⟨e', hEmbed⟩ := hadm (Datum3.mk F K L hd hgen x hx S' r) hSValid ⟨J, e, he⟩
  refine (hBound _ _ e' hEmbed.toIsHeightBoundedBasis).mono ?_
  have h1 := one_le_conductor_size S'
  have hmax : max 1 (C * conductorSize2 F S') ≤ max 1 C * conductorSize2 F S' :=
    max_le (by nlinarith [le_max_left 1 C]) (by nlinarith [le_max_right 1 C])
  calc C' * max 1 (C * conductorSize2 F S') ≤ C' * (max 1 C * conductorSize2 F S') :=
        mul_le_mul_of_nonneg_left hmax hC'
    _ ≤ C' * (max 1 C * ((1 + Real.log c.factorial) * conductorSize2 F S)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsize (by positivity)) hC'
    _ = C' * max 1 C * (1 + Real.log c.factorial) * conductorSize2 F S := by ring

end ArithmeticCore.FrobeniusProjectiveFiltration
