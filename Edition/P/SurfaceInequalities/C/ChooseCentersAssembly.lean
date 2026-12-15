/- Reading edition
Assembles a conditional property by choosing a center for each element of a finite set via
the input's center selection and combining these choices with auxiliary hypotheses.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem choose_centers_assembly : CongruenceSubspaceStep := by
  intro T hb h1 h2 L Ω F _ _ _ _ _ _ t₀ hB X b S M hM P c hP hE hm
  choose C hc using fun e : P => T.chooseCenter L Ω F t₀ hB X b S M hM e.1 (hE _ e.2).1 (c e.1) (hm _ e.2)
  obtain ⟨I⟩ := T.index_exists L Ω F S P C hE
  obtain ⟨sp, p, hs⟩ := T.specialize3 L Ω F S P C hE I M
  have a1 := T.specializationData3 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs
  have hM' : IsPreModel b.1 (M.modelWithSpecializationAndParameters I sp p) := ⟨a1.1, T.specializationBound L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs,
    T.lift_step2 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs, a1.2⟩
  obtain ⟨g1, g2⟩ := h1 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs hM'
  have shiftedVertexProduct := fun n => (hb L Ω F t₀ hB X b S M hM n).1
  have inj : ∀ β β', S.includeDirections C β = S.includeDirections C β' → β = β' := by
    rintro ⟨i, Q⟩ ⟨j, Q'⟩ h
    obtain ⟨h3, h4⟩ := Sigma.mk.inj h
    obtain rfl := Sum.inl.inj h3
    obtain rfl := eq_of_heq h4
    rfl
  refine ⟨I.toSkeleton, M.modelWithSpecializationAndParameters I sp p, P.image (S.includeDirections C), ⟨T.loc.fill L Ω F t₀ hB X b _ _ hM', ?_, fun β => ?_, ?_⟩,
    fun φ => ?_⟩
  · exact Finset.forall_mem_image.mpr fun β h => (hs.nodes.1 β).mpr (hP.sub h)
  · rcases hs.cases β with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
    · rw [g1]
      exact hP.gen β
    · obtain ⟨s, s1, s2, hSpec94⟩ := hP.gen e.1
      exact ⟨s, s1, s2, h2 L Ω F t₀ hB X b S M hM P c C I sp p hE hc hs e l 3 s ((shiftedVertexProduct 3 s).mp ⟨s1, s2⟩ _) hSpec94⟩
  · refine Finset.forall_mem_image.mpr fun β h => ?_
    obtain ⟨s, s1, s2, hSpec94⟩ := hP.free β h
    refine ⟨s, s1, s2, Finset.forall_mem_image.mpr fun β' h' => ?_⟩
    rw [g1]
    refine (hSpec94 β' h').trans ?_
    by_cases h3 : β' = β
    · exact (if_pos h3).trans (if_pos (congrArg (S.includeDirections C) h3)).symm
    · exact (if_neg h3).trans (if_neg (mt (inj _ _) h3)).symm
  · rw [mem_congruenceSubspace_iff]
    refine and_congr_right fun h => Finset.forall_mem_image.trans (forall₂_congr fun β hβ => ?_)
    rw [g1]
    exact g2 ⟨β, hβ⟩ _ ((shiftedVertexProduct 2 φ).mp h β)

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
