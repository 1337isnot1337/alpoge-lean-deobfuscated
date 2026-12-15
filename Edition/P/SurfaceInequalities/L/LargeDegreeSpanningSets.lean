/- Reading edition
Shows places exist and that a divisor of degree at least twice the genus admits a nonzero
spanning set with matching coordinate weight, assembling a weighted sum statement.
-/

import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace weight_sum_statement

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem nonempty_place (hl : CurveDivisorFacts) : Nonempty (Place5 Ω F) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : IsCurveFunctionField Ω F).exists_transcendental5
  have hm : AllNonconstant Ω [x] := by
    intro u hu c e
    simp only [List.mem_singleton] at hu
    subst hu
    exact hx (e ▸ isAlgebraic_algebraMap c)
  have hd := ((hl Ω F).2.2 x hm).2
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : divisorOfFinset Ω ({1, x} : Finset F) = 0 := Finsupp.ext fun P => (IsEmpty.false P).elim
  rw [h0] at hd
  simp [Divisor2.indexWeight] at hd

theorem exists_spanning_set_of_large_degree (hb : Base) (hl : CurveDivisorFacts) (E : Divisor2 Ω F)
    (hE : 2 * (genus2 Ω F : ℤ) ≤ E.indexWeight) :
    ∃ S₀ : Finset F, HasNonzero2 S₀ ∧ Submodule.span Ω (S₀ : Set F) = riemannRochSpace2 Ω E ∧
      divisorOfFinset Ω S₀ = E := by
  have := hb.1.finiteDim Ω F E
  have hiff := hb.1.spaceMono Ω F
  obtain ⟨P₀⟩ := nonempty_place (Ω := Ω) (F := F) hl
  set b := Module.finBasis Ω (riemannRochSpace2 Ω E)
  set S₀ : Finset F := Finset.univ.image fun i => ((b i : riemannRochSpace2 Ω E) : F) with hSZero
  have hmem : ∀ s ∈ S₀, s ∈ riemannRochSpace2 Ω E := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact (b i).2
  have hSpanEq57 : Submodule.span Ω (S₀ : Set F) = riemannRochSpace2 Ω E := by
    apply le_antisymm (Submodule.span_le.2 hmem)
    intro f hf
    have h1 : (⟨f, hf⟩ : riemannRochSpace2 Ω E) ∈ Submodule.span Ω (Set.range b) := by
      rw [b.span_eq]; trivial
    have h2 := Submodule.mem_map_of_mem (f := (riemannRochSpace2 Ω E).subtype) h1
    rw [← Submodule.span_image] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hrank := (hb.1.weightSpec2 Ω F E P₀ hE)
  have hnz : HasNonzero2 S₀ := by
    have hpos : 0 < Module.finrank Ω (riemannRochSpace2 Ω E) := by omega
    let i : Fin (Module.finrank Ω (riemannRochSpace2 Ω E)) := ⟨0, hpos⟩
    refine ⟨(b i : F), Finset.mem_image_of_mem _ (Finset.mem_univ i), fun h => b.ne_zero i ?_⟩
    exact Subtype.ext h
  refine ⟨S₀, hnz, hSpanEq57, ?_⟩
  obtain ⟨hFirstProp, -, hAllP⟩ := (hl Ω F).1 S₀ hnz
  ext P
  apply le_antisymm
  · obtain ⟨s, hs, hs0, hsSpec⟩ := (hAllP P).2
    rcases (hiff E s).1 (hmem s hs) P with h | h
    · exact absurd h hs0
    · omega
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : ∀ s ∈ S₀, s ∈ riemannRochSpace2 Ω (E - Finsupp.single P 1) := by
      intro s hs
      refine (hiff _ s).2 fun P' => ?_
      rcases eq_or_ne P' P with rfl | hNonzero
      · rcases (hiff _ s).1 (hFirstProp s hs) P' with h | h
        · exact Or.inl h
        · right
          simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
          omega
      · rcases (hiff E s).1 (hmem s hs) P' with h | h
        · exact Or.inl h
        · right
          simpa [Finsupp.single_apply, hNonzero.symm] using h
    have := hb.1.finiteDim Ω F (E - Finsupp.single P 1)
    have hle : riemannRochSpace2 Ω E ≤ riemannRochSpace2 Ω (E - Finsupp.single P 1) := hSpanEq57 ▸ Submodule.span_le.2 hsub
    have h1 := Submodule.finrank_mono hle
    have h2 := hb.1.weightSpec2 Ω F E P hE
    omega

end weight_sum_statement

theorem weight_sum_statement : CommonBaseSetReduction := by
  intro hb hl Ω F _ _ _ _ J _ S hS
  obtain ⟨P⟩ := weight_sum_statement.nonempty_place (Ω := Ω) (F := F) hl
  have hsum : 0 ≤ ∑ j, (divisorOfFinset Ω (S j)).indexWeight := Finset.sum_nonneg fun j _ => (hS j).2.le
  have hE : Divisor2.indexWeight (Finsupp.single P (2 * (genus2 Ω F : ℤ) + ∑ j, (divisorOfFinset Ω (S j)).indexWeight) :
      Divisor2 Ω F) = 2 * (genus2 Ω F : ℤ) + ∑ j, (divisorOfFinset Ω (S j)).indexWeight := degree_single3 _ _
  obtain ⟨S₀, hnz, hSpanEq57, hSpec⟩ := weight_sum_statement.exists_spanning_set_of_large_degree hb hl _ (by rw [hE]; omega)
  refine ⟨S₀, fun j => ⟨hnz, (hS j).1, by rw [hSpec, hSpanEq57], (hS j).2, ?_⟩⟩
  rw [hSpec, hE]
  have := Finset.single_le_sum (f := fun j => (divisorOfFinset Ω (S j)).indexWeight)
    (fun j _ => (hS j).2.le) (Finset.mem_univ j)
  omega

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
