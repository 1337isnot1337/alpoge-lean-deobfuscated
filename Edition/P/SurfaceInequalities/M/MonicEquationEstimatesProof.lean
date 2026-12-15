/- Reading edition
Transports gauge witnesses along compatible automorphisms and shows cofinite properties
are closed under finite conjunction, proving the step establishing growth estimates for
section gauges.
-/

import P.SurfaceInequalities.M.MultiplicativeLogFunctions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace SectionGaugeAdmissibility

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem move {s : ι → F} (j : F ≃+* F) (τ : Ω ≃+* Ω) (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c))
    (hs : ∀ i, j (s i) = s i) {b b' : Valuation Ω ℝ≥0} (hb : ∀ c, b' c = b (τ c)) (n : ℕ) (φ : F) (r : ℝ≥0)
    (h : ∃ c : Ω, c ≠ 0 ∧ b' c = r ∧ ∀ V, IsUnitBounded b' V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)) :
    ∃ c : Ω, c ≠ 0 ∧ b c = r ∧ ∀ V, IsUnitBounded b V → ∃ i, ∃ a ∈ V, j φ = c • (a * s i ^ n) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  refine ⟨τ c, (map_ne_zero τ).2 h1, (hb c).symm.trans h2, fun V hV => ?_⟩
  obtain ⟨i, a, ha, e⟩ := h3 (V.comap j.toRingHom) fun a ha => by
    have := hV (τ a) (hb a ▸ ha)
    rwa [← hj] at this
  exact ⟨i, j a, ha, by rw [e, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, hj, hs]⟩

theorem cofinite_forall_finset (h : MeanValueAxioms L t) {J : Type} (A : Finset J) (p : J → NormalizedPlace L t → Prop) (hp : ∀ j, AlmostEverywhereOnPlaces (p j)) :
    AlmostEverywhereOnPlaces fun b => ∀ j ∈ A, p j b := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert j A _ ih => simpa using h.both _ _ (hp j) ih

end SectionGaugeAdmissibility

theorem monic_estimates_step_holds : SectionGaugeAdmissibilityOfInputs := by
  intro k l hG hN hA L Ω F _ _ _ _ _ _ t ht ι _ s hs0 n
  have h := k.hMoment3 ht
  obtain ⟨X⟩ := k.nonempty_frame3 (Ω := Ω) (F := F)
  obtain ⟨C₀, -⟩ := k.family L Ω F t ht X
  obtain ⟨C, -, -, hC⟩ := (l.orbitStable L Ω F t ht C₀ (Finset.univ.image s)).1
  have hs1 : ∀ γ i, C.ρ γ (s i) = s i := fun γ i => hC γ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine l.chartLift5 L Ω F t ht C C.N _ _ (fun b => ((hA L Ω F t ht ι s hs0 b).2 n).1) (fun γ b b' _ hb φ _ _ => ?_) ?_
  · refine congrArg sInf (Set.ext fun r => ⟨SectionGaugeAdmissibility.move (C.ρ γ) γ.toRingEquiv (C.hFixed66 γ) (hs1 γ) hb n φ r,
      fun hr => ?_⟩)
    have := SectionGaugeAdmissibility.move (C.ρ γ).symm γ.toRingEquiv.symm (fun c => by
      rw [RingEquiv.symm_apply_eq, C.hFixed66]; simp) (fun i => by rw [RingEquiv.symm_apply_eq, hs1])
      (b := b'.1) (b' := b.1) (fun c => by rw [hb]; simp) n _ r hr
    rwa [RingEquiv.symm_apply_apply] at this
  obtain ⟨Φ, hs⟩ := exists_finset_containing_section_ratios hs0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs0
  obtain ⟨P⟩ := (k.saturated_of_lift_base.liftExt Ω F).nonempty
  have hx := (k.compat11 Ω F C.X P).1
  obtain ⟨a, ha, h1⟩ := h.both _ _ (l.pointWitness L Ω F t ht C.X Φ) (h.both _ _ (k.nodalData L Ω F t ht _ (s i₀)⁻¹ hx)
    (SectionGaugeAdmissibility.cofinite_forall_finset h Finset.univ _ fun i => k.nodalData L Ω F t ht _ (s i) hx))
  refine ⟨a, ha, fun b hb => ?_⟩
  obtain ⟨⟨S, M, hM, hΦ, _, hw⟩, h2, h3⟩ := h1 b hb
  obtain ⟨i⟩ := S.pos
  have hi := (hw _).2 ⟨i, rfl⟩
  refine ⟨_, hi, fun φ hφ => ?_⟩
  obtain ⟨g1, -, -, hPolyOne, -⟩ := hG L Ω F t ht C.X b S M hM.pre ι s Φ hs hΦ
  have h4 : componentGeneratorSize M (branchGenerator2 M s) i = 1 := by
    rw [(hPolyOne i).2]
    refine le_antisymm (Finset.sup_le fun e he => h3 e he _ hi)
      (le_trans ?_ (Finset.le_sup (f := fun e => M.v i (s e)) (Finset.mem_univ i₀)))
    have := h2 _ hi
    rwa [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 hi₀))] at this
  rw [(hN L Ω F t ht C.X b S M hM.pre ι s Φ hs hΦ n φ hφ).1, normalizedSectionSize,
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ i, fun _ _ => Subsingleton.elim _ _⟩,
    Finset.sup_singleton, ((((l.mul L Ω F t ht C.X b S M hM.pre).2 _ g1).1 n).2.2 i).2.2, h4, one_zpow, div_one]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
