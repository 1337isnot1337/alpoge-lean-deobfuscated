/- Reading edition
Combines normalized point counts with Lang–Vojta and Bombieri–Lang height bounds to count
nonexceptional specializations of bounded degree, discriminant and truncated count.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta

private theorem specialises_zero_eq_one {P : Pair} {F : Type} [Field F] {y : Fin (P.M + 1) → F}
    (hy : Specialises2 P.x y) : y 0 = 1 := by
  have h := hy (MvPolynomial.X 0 - 1) (by simp [P.x_zero])
  simpa [sub_eq_zero] using h

private theorem exceptional_mono {e e' : ℕ} (he : e ≤ e') {σ F : Type} [CommRing F]
    {t : σ → F} (h : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, ⟨hdeg, hsum⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hdeg.trans he, hsum.trans (Nat.pow_le_pow_right two_pos he)⟩, hz⟩

private theorem height_le_of_normalized_bound {F : Type} [Field F] [NumberField F] {h t A : ℝ} {a E b : ℕ}
    (hb : finrank ℚ F ≤ b) (hΔ : |(discr F : ℝ)| ≤ b) (ht : A * t ≤ a * b)
    (hy : h / finrank ℚ F ≤ A * t + E * (1 + Real.log |(discr F : ℝ)|)) :
    h ≤ (b * (a * b + E * (1 + b)) : ℕ) := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hlog : Real.log |(discr F : ℝ)| ≤ b := (Real.log_le_self (abs_nonneg _)).trans hΔ
  have hd : (finrank ℚ F : ℝ) ≤ b := by exact_mod_cast hb
  rw [div_le_iff₀ hpos] at hy
  have hE : (E : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ E * (1 + b) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hX : (0 : ℝ) ≤ a * b + E * (1 + b) := by positivity
  push_cast
  calc h ≤ (A * t + E * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F := hy
    _ ≤ (a * b + E * (1 + b)) * finrank ℚ F := mul_le_mul_of_nonneg_right (by linarith) hpos.le
    _ ≤ (a * b + E * (1 + b)) * b := mul_le_mul_of_nonneg_left hd hX
    _ = _ := by ring

theorem nonexceptional_count_of_height_bounds : LiftedNonexceptionalPointCount := by
  intro G G' hL hCount hLattice5 hbl g b P T m f hP hQ hind F _ _ hd hΔ
  have hG := hL.1
  have hDeltaAux : |(discr F : ℝ)| ≤ b := by rw [← Int.cast_abs]; exact_mod_cast hΔ
  have hSign5 : g ≤ g + b := Nat.le_add_right g b
  have hbc : b ≤ g + b := Nat.le_add_left b g
  have hb1 : b ≤ G^[1] (g + b) := hbc.trans (hG.le_growth_iterate 1 _)
  have hNormLe2 : 1 + b ≤ G^[1] (g + b) := by
    have := hG.add_two_le_growth (g + b)
    simp only [Function.iterate_one]
    omega
  have hsum : G g * b + G (g + b) * (1 + b) ≤ G^[3] (g + b) :=
    hG.val_add_le (hG.val_prod_le_add (hG.1 hSign5) hb1) (hG.val_prod_le_add (le_refl (G (g + b))) hNormLe2)
  have hH : b * (G g * b + G (g + b) * (1 + b)) ≤ G^[4] (g + b) :=
    hG.val_prod_le_add (hG.up hb1 (by norm_num)) hsum
  have hErrorBound3 : G g ≤ G' g :=
    (hG.iterate_growth_le_tower (i := 1) (j := 99) (by norm_num) le_rfl).trans (hL.2 g)
  have hsub : {y : Fin (P.M + 1) → F |
      Specialises2 P.x y ∧ ¬ Exceptional2 (G' g) (y ∘ T) ∧ P.truncCount2 y ≤ b} ⊆
      {y : Fin (P.M + 1) → F | y 0 = 1 ∧ logHeight y ≤ (G^[4] (g + b) : ℕ)} := by
    rintro y ⟨hy, hex, hB⟩
    refine ⟨specialises_zero_eq_one hy, ?_⟩
    have hex' : ¬ Exceptional2 (G g) (y ∘ T) := fun h => hex (exceptional_mono hErrorBound3 h)
    have hE : G (g + finrank ℚ F) ≤ G (g + b) := hG.1 (by omega)
    have hle : logHeight y ≤ (b * (G g * b + G (g + finrank ℚ F) * (1 + b)) : ℕ) := by
      rcases hQ with hfr | hreg
      · refine height_le_of_normalized_bound hd hDeltaAux ?_
          ((hLattice5 g P T m f hP hfr hind F y hy).resolve_left hex')
        exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      · refine height_le_of_normalized_bound (A := ((0 : ℕ) : ℝ)) hd hDeltaAux ?_
          ((hbl g P T m f hP hreg hind F y hy).resolve_left hex')
        simp only [Nat.cast_zero, zero_mul]
        positivity
    refine hle.trans (Nat.cast_le.mpr (hH.trans' ?_))
    gcongr
  have hMBound8 : P.M + finrank ℚ F ≤ G^[4] (g + b) := by
    have := hP.1.1
    exact (show P.M + finrank ℚ F ≤ g + b by omega).trans (hG.le_growth_iterate 4 _)
  have hIterBound9 : G (G^[4] (g + b)) ≤ G' (g + b) :=
    (hG.growth_le_step le_rfl).trans
      ((hG.iterate_growth_le_tower (i := 4 + 1) (j := 99) (by norm_num) le_rfl).trans (hL.2 _))
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ (G (G^[4] (g + b)) : ℕ∞) := hCount _ P.M F hMBound8
    _ ≤ G' (g + b) := by exact_mod_cast hIterBound9

end ArithmeticCore.EffectiveHeights
