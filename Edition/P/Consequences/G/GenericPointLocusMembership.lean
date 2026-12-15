/- Reading edition
Shows that rational points admitting a generic coordinate presentation lie in the
specialisation locus of a well-placed point, and that field automorphisms preserving the
locus also preserve such presentations.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ArithmeticDifferencePolyStatement
open MvPolynomial ArithmeticCore.V.Vojta

variable (S : ProductCompatibility)

private theorem chart_coord_eq_one {e : ℕ} {Ω : Type} [Field Ω] [Algebra S.E Ω] {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} {w : Fin (S.r + 1) → S.E} (hξ : ξ o = 1)
    (hgen : ImportedGeneralCase e ξ T w) : w o = 1 := by
  have h := hgen.1 (X o - 1) (by simp [hξ])
  simpa [sub_eq_zero] using h

theorem mem_locus_of_generic {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.PointOfSize g P o ξ T) {x : S.G.RationalPoint2 S.E}
    {w : Fin (S.r + 1) → S.E}
    (hx : x.Has2 w) (hgen : ImportedGeneralCase e ξ T w) : x ∈ S.specialisations P := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := chart_coord_eq_one S hξ hgen
  exact (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hP.2.1 hx hξ hw).2 hgen.1

theorem automorph_preserves_generic {g e : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (hP : S.PointOfSize g P o ξ T) {τ : S.E ≃ₐ[S.k] S.E}
    (hloc : ∀ x, x ∈ S.specialisations P ↔ S.act2 τ x ∈ S.specialisations P)
    {x : S.G.RationalPoint2 S.E} {w : Fin (S.r + 1) → S.E} (hx : x.Has2 w) (hgen : ImportedGeneralCase e ξ T w) :
    (S.act2 τ x).Has2 (fun l => τ (w l)) ∧ ImportedGeneralCase e ξ T (fun l => τ (w l)) := by
  have hξ : ξ o = 1 := hP.1.2.1
  have hw : w o = 1 := chart_coord_eq_one S hξ hgen
  have hTauEstimate : (S.act2 τ x).Has2 (fun l => τ (w l)) :=
    S.G.map_has_coords S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  refine ⟨hTauEstimate, ?_, ?_⟩
  · have hmem := (hloc x).1 (mem_locus_of_generic S hP hx hgen)
    exact (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hP.2.1 hTauEstimate hξ (by rw [hw, map_one])).1 hmem
  · rintro ⟨H, hHNonneg, hErrorBound, hH⟩
    refine hgen.2 ⟨H, hHNonneg, hErrorBound, ?_⟩
    have hMapEq12 : aeval (fun t : T => τ (w t)) H = τ (aeval (fun t : T => w t) H) :=
      (AlgHom.congr_fun (comp_aeval (R := ℤ) (fun t : T => w t)
        (τ : S.E →+* S.E).toIntAlgHom) H).symm
    rw [hMapEq12, map_eq_zero_iff _ τ.injective] at hH
    exact hH

end ArithmeticResults.LogCotangent2.ArithmeticDifferencePolyStatement
