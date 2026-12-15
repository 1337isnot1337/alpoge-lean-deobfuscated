/- Reading edition
Proves a linear height bound g·D + C for points of a cone under its hypotheses, using that
logarithmic heights scale by degree under field extension.
-/

module
public import P.AbelianHeights.N.NumberFieldGeneratorHeightHypotheses
public import P.Roth.H.HeightUnderExtensionsAndAutomorphisms

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module

private lemma logHeight_map_eq_finrank_mul {F M ι : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [Finite ι] (x : ι → F) :
    logHeight (fun i => algebraMap F M (x i)) = finrank F M * logHeight x := by
  have := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  rw [← logHeight_comp_equiv e x, ← logHeight_comp_equiv e (fun i => algebraMap F M (x i)),
    logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  have h := ArithmeticCore.Roth2.Subspace2.mul_height_algebra_map2 (F := F) (M := M) (x ∘ e)
  rw [show ((fun i => algebraMap F M (x i)) ∘ e) = fun i => algebraMap F M ((x ∘ e) i) from rfl, h,
    Real.log_pow]

theorem cone_height_bound : heightBoundOfDiscrInequality := by
  intro 𝒞 g e d ε C H L L' _ _ _ _ _ hd t y hI hΔ ht
  let K := IntermediateField.adjoin L (Set.range y)
  have : FiniteDimensional ℚ K := FiniteDimensional.left ℚ K L'
  have : NumberField K := { }
  let y' : 𝒞.η → K := fun b => ⟨y b, IntermediateField.subset_adjoin L _ ⟨b, rfl⟩⟩
  have hBaseCase5 : 𝒞.combineConeCoordinates t y = algebraMap K L' ∘ 𝒞.combineConeCoordinates t y' := by
    funext i
    rcases i with a | b
    · exact IsScalarTower.algebraMap_apply L K L' (t a)
    · rfl
  have hRealization : ∀ G, aeval (𝒞.combineConeCoordinates t y) G =
      algebraMap K L' (aeval (𝒞.combineConeCoordinates t y') G) := fun G => by
    rw [hBaseCase5, aeval_algebraMap_apply (R := ℤ) L']
  have hinj : Function.Injective (algebraMap K L') := (algebraMap K L').injective
  have hadj : IntermediateField.adjoin L (Set.range y') = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    congr 1
    ext z
    simp [y']
  have hfin : finrank ℚ L' = finrank ℚ K * finrank K L' :=
    (Module.finrank_mul_finrank ℚ K L').symm
  have hKL : 0 < finrank K L' := Module.finrank_pos
  have hdAux2 : finrank ℚ K ≤ d := le_trans (by rw [hfin]; exact Nat.le_mul_of_pos_right _ hKL) hd
  have key := H L K hdAux2 t y' hadj
    (fun G hG => hinj (by rw [← hRealization, hI G hG, map_zero]))
    (by
      obtain ⟨α, hα⟩ := hΔ
      exact ⟨α, fun h => hα (by rw [hRealization, h, map_zero])⟩) ht
  have hW : (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) =
      fun f => algebraMap K L' (aeval (𝒞.combineConeCoordinates t y') (𝒞.W f)) := funext fun f => hRealization _
  have hh : logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L' =
      logHeight (fun f => aeval (𝒞.combineConeCoordinates t y') (𝒞.W f)) / finrank ℚ K := by
    rw [hW, logHeight_map_eq_finrank_mul, hfin, Nat.cast_mul]
    field_simp
  change (g : ℝ) * _ / _ ≤ _
  rw [mul_div_assoc, hh, ← mul_div_assoc]
  exact key

end ArithmeticCore.AbelianHeights2
