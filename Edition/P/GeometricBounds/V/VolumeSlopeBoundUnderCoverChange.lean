/- Reading edition
Combines volume invariance, effectivity and the α slope estimate to transfer a volume
lower bound through the prescribed cover change.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

namespace ArithmeticCore.MilnorWood2.Normalization2

theorem imported_volume_slope_step : ImportedVolumeSlopeStep := by
  intro hL hLift hFinal19 hSections n X _ U V φ B s t hU hφ hB hs hVSub
  obtain ⟨⟨J, hUV⟩, h, hh, hVSpec⟩ := hVSub
  obtain ⟨hV, hBRel, hTAction, -⟩ := hL.change (n + 1) X U V J hU hUV
  have hAlphaNonvan : V.IsAdmissibleFunction V.α := Submodule.subset_span (hL.hData27 (n + 1) X V hV.1).2.2.2.2.2.2.1
  have hPhiNonvan : V.IsAdmissibleFunction φ := hTAction φ hφ
  have hBNonvan : V.IsAdmissibleFunction B := Submodule.subset_span (hBRel B hB)
  have hψ : V.IsAdmissibleFunction (V.α + (s * t) • B) :=
    Submodule.add_mem _ hAlphaNonvan (Submodule.smul_mem _ _ hBNonvan)
  have hβ : V.IsAdmissibleFunction (s • φ - V.α) := Submodule.sub_mem _ (Submodule.smul_mem _ _ hPhiNonvan) hAlphaNonvan
  have hDiffProp : V.Vojta (s • φ - V.α) := ⟨1, one_pos, h, by simpa using hh, hVSpec⟩
  have hmono := (hLift n X V (V.α + (s * t) • B) hV hψ).2.2.2.1 (s • φ - V.α) hβ hDiffProp 1 zero_le_one
  have hSectionSpec := (hSections n X V hV).2.2 B (hBRel B hB) (s * t)
  have hTU : U.IsAdmissibleFunction (φ + t • B) :=
    Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span hB))
  have hhom := (hLift n X V (φ + t • B) hV (hTAction _ hTU)).2.1 s hs
  have hch := (hFinal19 n X U V J (φ + t • B) hU hUV hTU).1
  have heq : V.α + (s * t) • B + (1 : ℝ) • (s • φ - V.α) = s • (φ + t • B) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [heq, hhom, hch] at hmono
  have hs1 : 0 < s ^ (n + 1) := pow_pos hs _
  have hs0 : s ^ n ≠ 0 := (pow_pos hs n).ne'
  calc _ = ((V.indexWeight : ℝ) + (s * t) * ((n + 1) * V.genericLineDegree B)) / s ^ (n + 1) := by
        field_simp
        ring
    _ ≤ U.volume3 (φ + t • B) := by
        rw [div_le_iff₀ hs1]
        linarith

end ArithmeticCore.MilnorWood2.Normalization2
