/- Reading edition
Shows that the centre of a field valued point lies in the chart domain whenever the centre
of its composite with the family projection does.
-/

import P.Curves.L.LogHeightEstimateAssembly

namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry WeightedCopyFamily NodalFamily2 IntermediateField

theorem point_centre_mem_chart : ChartEvaluationInput := by
  intro b Φ P K L _ _ _ t q e m
  have m' : pointImage t ∈ P.V := by
    have h : pointImage (q ≫ Φ.π) ∈ P.V := P.le m
    rw [e] at h
    exact (congrArg t (Subsingleton.elim (α := PrimeSpectrum K) _ _)).subst h
  obtain ⟨⟨t', ht⟩, k⟩ := ((b.residueLift4 Φ.T P.V K).1 t).imp (· m') (·.1 L (algebraMap K L))
  obtain ⟨⟨ρ, hρ⟩, k'⟩ := ((b.residueLift4 Φ.X P.U L).1 q).imp (· m) (·.2 _ Φ.π P.V P.le)
  obtain ⟨⟨φ, h1, h2⟩, v, -⟩ := b.placeResidueProperties Φ.X L q
  have V : ∀ a, HasValueAt q (P.ι a) (ρ a) := fun a => (v P.U P.mem a _ m).2 (((hρ a).1 _).2 rfl)
  refine ⟨t', ρ, fun g => ((ht g).1 _).2 rfl, V, RingHom.ext fun g => ((hρ _).1 _).1 ((k' g _ m).2 ?_),
    le_antisymm (adjoin.mono _ _ _ ?_) (adjoin_le_iff.2 ?_)⟩
  · rw [e]
    exact k g _ (((ht g).1 _).2 rfl)
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, V a⟩
  · rintro w ⟨f, hf⟩
    obtain ⟨r, rfl⟩ := (h1 _ _).1 hf
    obtain ⟨_, ⟨_, s, rfl⟩, s0, s1, _, a, e'⟩ := ((b.sections' ℚ Φ.X (Φ.π ≫ Φ.b) P.U P.mem).2.2 P.affine).1 _ m f r
    obtain ⟨hsIntegral, hsEq⟩ := (h1 _ _).1 (V s)
    obtain ⟨haIntegral, haEq⟩ := (h1 _ _).1 (V a)
    have n : ρ s ≠ 0 := hsEq ▸ (h2 _).2 ⟨s0, hsIntegral, s1⟩
    have : ρ a = ρ s * φ ⟨f, r⟩ := by
      rw [← hsEq, ← haEq, ← map_mul]
      exact congrArg φ (Subtype.ext e')
    rw [← mul_div_cancel_left₀ (φ ⟨f, r⟩) n, ← this]
    exact div_mem (subset_adjoin _ _ ⟨a, rfl⟩) (subset_adjoin _ _ ⟨s, rfl⟩)

end ArithmeticCore.SmoothCurveData.MainAssembly
