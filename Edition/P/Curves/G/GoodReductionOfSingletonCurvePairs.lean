/- Reading edition
Relates good reduction of a curve paired with one point to étale reduction at its centre
and derives the conditional auxiliary nonvanishing result.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace AuxiliaryNonvanishing

theorem finite_unramified_of_subsingleton {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Subsingleton S] :
    Module.Finite R S ∧ Algebra.FormallyUnramified R S :=
  ⟨⟨⟨∅, Subsingleton.elim _ _⟩⟩, ⟨Module.subsingleton S _⟩⟩

abbrev pair2 {F : Type} [Field F] (C : SmoothCurveData F) (x : C.RationalPoint2) : Pair F :=
  ⟨C, x, ∅, by simp, by simp⟩

theorem is_good_at_iff_has_etale_reduction {F : Type} [Field F] (C : SmoothCurveData F) (x : C.RationalPoint2) (O : ValuationSubring F) :
    (pair2 C x).HasEtaleReductionAt O ↔ C.HasEtaleReduction2 {x.centre2} O := by
  simp [Pair.HasEtaleReductionAt]

end AuxiliaryNonvanishing

open AuxiliaryNonvanishing in
theorem AuxiliaryNonvanishing : NonvanishingOfAuxiliaryData := by
  intro b segmentPoint hBase32 pair_good_reduction_iff F _ _ C x w O hO
  have first : C.HasGoodReduction2 O ↔ C.HasEtaleReduction2 {x.centre2} O := by
    constructor
    · intro h
      obtain ⟨V, κ, L, _, _, _, ρ, φ, hk⟩ := (b.hLocalModel6 F C w O hO).1 h
      obtain ⟨j, hj⟩ := (b.hSectionAux3 F C).1 x
      have hg := (b.words' F C).2.2.1
      obtain ⟨μ, Φ, -, -, hn⟩ :=
        segmentPoint F C.field C.genus2 w O j hO hg hj.1 V φ ⟨κ, L, _, _, _, ρ, hk⟩
      obtain ⟨f, -, -, -, hf⟩ := hn (2 * C.genus2 + 1) (by omega)
      have hw : HasMarkedParameterReduction C.genus2 w.1 O j (valuationRingsAt ((pair2 C x).Δ : Set C.X)) := by
        have : Subsingleton (integralClosureAdjoin O f.1 ⧸ (⊤ : Ideal (integralClosureAdjoin O f.1))) :=
          Ideal.Quotient.subsingleton_iff.2 rfl
        refine ⟨V, f, hf (by omega), ⊤, fun _ => ?_, finite_unramified_of_subsingleton.1, finite_unramified_of_subsingleton.2⟩
        simp [valuationRingsAt]
      exact (is_good_at_iff_has_etale_reduction C x O).1 (hBase32 F (pair2 C x) w O j hO hj hw)
    · rintro ⟨𝒳, Z, t, i, z, hs, hp, hpb, -, -, -⟩
      exact ⟨𝒳, t, i, hs, hp, hpb⟩
  refine ⟨first, fun j hg hj => ?_⟩
  have hI : (pair2 C x).IsIdeal2 j ⊤ := by
    intro f a _
    simp
  rw [first, ← is_good_at_iff_has_etale_reduction, (pair_good_reduction_iff F (pair2 C x) w O hO).1 j ⊤ hg hj hI]
  constructor
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5, -, -⟩
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
    have : Subsingleton (B ⧸ (⊤ : Ideal (regularOff2 j)).comap B.val) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.comap_top)
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5, finite_unramified_of_subsingleton.1, finite_unramified_of_subsingleton.2⟩

end ArithmeticCore.SmoothCurveData
