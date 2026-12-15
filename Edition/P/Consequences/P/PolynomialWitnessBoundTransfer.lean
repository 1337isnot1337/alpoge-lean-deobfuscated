/- Reading edition
Transfers a bound involving a growth function and its associated parameter to a larger
growth function for generic points with polynomial witnesses.
-/

module
public import P.Consequences.C.CosetCoversFromHeightBounds
public import P.Consequences.C.CountingCosetsOfBoundedHeight

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module ArithmeticCore.V.Vojta

theorem polynomial_witness_bound_transfer : BoundaryCoverFromHeightBound := by
  intro Γ Γ' hTorusMulJ hL g k _ _ θ r ι ι' _ ρ hρ ω G hHomogSpan hSchemeCrit hData hGrowthAux K _ _ o ζ hgen σ hσ hLogHeightLe F E _ _ _ _ _ _ _ _ N
  have hΓ : Good Γ := hTorusMulJ.1
  have hr : r + 1 ≤ g := hData.2.2.2.1
  set d := finrank ℚ F with hdDef
  set discAbs := (discr F).natAbs with hAbsCast
  have hd : d ≤ discAbs := finrank_le_natAbs_discr F
  have hOneLeDisc : 1 ≤ discAbs := le_trans (Module.finrank_pos (R := ℚ) (M := F)) hd
  obtain ⟨s, hs, hon, hmem⟩ := exists_finset_bounded_coset_pairs hΓ G σ (a := Γ g) (hr.trans (hΓ.le_growth_iterate 1 g)) F E
    (Γ g * d) (3 ^ (Γ g * N) * (3 * discAbs) ^ Γ (g + d))
  refine ⟨s, hs.trans ?_, hon, fun z P hP hCond hN => ?_⟩
  · set b := g + N + discAbs
    have hg : g ≤ Γ^[0] b := by show g ≤ b; omega
    have h1 : Γ g ≤ Γ^[1] b := hΓ.growth_le_step hg
    have hIterLe : Γ^[9] (Γ g) ≤ Γ^[10] b := hΓ.iterate_mono_step 9 h1
    have h3 : 3 ≤ Γ^[2] b := le_trans (by norm_num) (hΓ.thousand_le_iterate b)
    have hD : Γ g * d ≤ Γ^[2] b := hΓ.val_prod_le_add h1 (hΓ.up (show d ≤ Γ^[0] b by show d ≤ b; omega) (by norm_num))
    have hMulLe : Γ g * N ≤ Γ^[2] b := hΓ.val_prod_le_add h1 (hΓ.up (show N ≤ Γ^[0] b by show N ≤ b; omega) (by norm_num))
    have hp1 : 3 ^ (Γ g * N) ≤ Γ^[3] b := hΓ.twice_pow_le h3 hMulLe
    have h3D : 3 * discAbs ≤ Γ^[3] b := hΓ.val_prod_le_add h3 (hΓ.up (show discAbs ≤ Γ^[0] b by show discAbs ≤ b; omega) (by norm_num))
    have hgd : Γ (g + d) ≤ Γ^[1] b := hΓ.growth_le_step (show g + d ≤ Γ^[0] b by show g + d ≤ b; omega)
    have hp2 : (3 * discAbs) ^ Γ (g + d) ≤ Γ^[4] b := hΓ.twice_pow_le h3D (hΓ.up hgd (by norm_num))
    have hB : 3 ^ (Γ g * N) * (3 * discAbs) ^ Γ (g + d) ≤ Γ^[5] b := hΓ.val_prod_le_add (hΓ.up hp1 (by norm_num)) hp2
    have hSumLe : Γ g * d + 3 ^ (Γ g * N) * (3 * discAbs) ^ Γ (g + d) ≤ Γ^[6] b :=
      hΓ.val_add_le (hΓ.up hD (by norm_num)) hB
    have hS := hΓ.iterate_mono_step 9 hSumLe
    have hPowLe : Γ^[9] (Γ g * d + 3 ^ (Γ g * N) * (3 * discAbs) ^ Γ (g + d)) ^ (r + 1) ≤ Γ^[16] b :=
      hΓ.twice_pow_le hS (hΓ.up (show r + 1 ≤ Γ^[0] b by show r + 1 ≤ b; omega) (by norm_num))
    exact (hTorusMulJ.lift (i := 0)).le (hΓ.val_prod_le_add (hΓ.up hIterLe (by norm_num)) hPowLe) (by norm_num)
  · obtain ⟨H, Q, F', hF', y, hH, hQ, hPQ, hQEvalNeZero, hMonicRelation, hHeight⟩ :=
      hL g k θ r ι ι' ρ hρ ω G hHomogSpan hSchemeCrit hData hGrowthAux K o ζ hgen σ hσ hLogHeightLe F E z P hP hCond
    refine ⟨(Q, H), hmem H Q F' hF' y hH hQ hQEvalNeZero ?_ ?_, hPQ⟩
    · rw [← Module.finrank_mul_finrank ℚ F F', mul_comm]
      exact Nat.mul_le_mul_right _ hMonicRelation
    · refine mulHeight_le_of_logHeight_le y hOneLeDisc (x := Γ g * ω.boundaryCount2 z) ?_ ?_
      · have : (0 : ℝ) ≤ Γ g := Nat.cast_nonneg _
        push_cast
        exact mul_le_mul_of_nonneg_left hN this
      · have h2 : |(discr F : ℝ)| = (discAbs : ℝ) := by
          rw [hAbsCast, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        simpa [growthValue, h2] using hHeight

end ArithmeticResults.LogCotangent2
