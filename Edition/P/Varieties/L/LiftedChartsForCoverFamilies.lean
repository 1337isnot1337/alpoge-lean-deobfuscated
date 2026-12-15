/- Reading edition
Builds charts on covers by composing base charts with homeomorphisms, characterizes their
sources, verifies the cover-chart compatibility, and combines them to show families lift
to cyclic covers.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace ProjectiveVarieties2.OperatorModel

namespace selectionBoundImplies
variable {n : ℕ} {Z₀ Z Y₀ Y : KahlerManifold n}

def up (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (chart4 : ComplexChart n Y₀.M) (c₀ : ComplexChart n Z₀.M) (c : ComplexChart n Z.M) : ComplexChart n Y.M :=
  Ψ.symm.toOpenPartialHomeomorph.trans (chart4.trans (c₀.symm.trans (Φ.toOpenPartialHomeomorph.trans c)))

theorem up_apply2 (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (chart4 : ComplexChart n Y₀.M) (c₀ : ComplexChart n Z₀.M) (c : ComplexChart n Z.M) (y : Y.M) :
    up Φ Ψ chart4 c₀ c y = c (Φ (c₀.symm (chart4 (Ψ.symm y)))) := rfl

theorem mem_lifted_chart_source_iff (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (chart4 : ComplexChart n Y₀.M) (c₀ : ComplexChart n Z₀.M) (c : ComplexChart n Z.M) (y : Y.M) :
    y ∈ (up Φ Ψ chart4 c₀ c).source ↔ Ψ.symm y ∈ chart4.source ∧ chart4 (Ψ.symm y) ∈ c₀.target ∧
      Φ (c₀.symm (chart4 (Ψ.symm y))) ∈ c.source :=
  ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩, fun h => ⟨trivial, h.1, h.2.1, trivial, h.2.2⟩⟩

theorem up_upper_of_equivariant {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} {chart4 : ComplexChart n Y₀.M} {c₀ : ComplexChart n Z₀.M} (c : ComplexChart n Z.M)
    {π₀ : Y₀.M → Z₀.M} {π : Y.M → Z.M} (h₀ : IsChartLift π₀ chart4 c₀) (h : ∀ y, π (Ψ y) = Φ (π₀ y)) : IsChartLift π (up Φ Ψ chart4 c₀ c) c := by
  intro y hy
  obtain ⟨h1, -, h3⟩ := (mem_lifted_chart_source_iff Φ Ψ chart4 c₀ c y).1 hy
  have e : Φ (c₀.symm (chart4 (Ψ.symm y))) = π y := by
    rw [(h₀ _ h1).2, c₀.left_inv (h₀ _ h1).1, ← h, Ψ.apply_symm_apply]
  rw [up_apply2, e]
  exact ⟨e ▸ h3, rfl⟩

end selectionBoundImplies

theorem family_lifts_to_covers_of_inputs : ChartAnalysisLaws → CyclicCoverIsCovering → liftedHomeomorphPreservesStructure → familyLiftsToCovers := by
  intro _ hAux hRest n Z₀ B _ _ _ O Z Φ μ hm
  refine ⟨fun O' h hO => ⟨hO, fun x s hs => ?_, fun t => hm.cls _, fun _ hMemEmpty => absurd hMemEmpty (Set.notMem_empty _)⟩, ?_⟩
  · obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc x s (h hs)
    obtain ⟨γ, hγ, hγ'⟩ := L.metric
    exact ⟨D ∩ Prod.snd ⁻¹' O', c₀, fun t => c ⟨t.1, h t.2⟩, φ,
      ⟨L.isOpen.inter (hO.preimage continuous_snd), fun q hq => ⟨(L.sub hq.1).1, hq.2⟩, L.baseHolomorphic, fun t => L.holomorphic _,
        L.smooth.mono Set.inter_subset_left, fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1,
        fun t y hq => L.eq ⟨t.1, h t.2⟩ y hq.1,
        ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => hγ' ⟨t.1, h t.2⟩ y hq.1⟩,
        fun t y v hq => L.isVector_sum_elim ⟨t.1, h t.2⟩ y v hq.1, fun _ hMemEmpty => absurd hMemEmpty (Set.notMem_empty _)⟩, hx, hD, hs⟩
  intro a Γ₀ Y₀ π₀ Ω₀ Γ Y π Ω Ψ hPhi9 hPsiAux hΨ
  refine ⟨hm.isOpen, fun y₀ s hs => ?_,
    fun t => (hRest n a (Z t) (Γ t) (Y t) (π t) (Ω t) (hPsiAux t t.2) Z₀ Γ₀ Y₀ π₀ Ω₀ (Φ t) (Ψ t) hPhi9 (hΨ t)).2.1 (hm.cls t),
    fun _ hMemEmpty => absurd hMemEmpty (Set.notMem_empty _)⟩
  obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc (π₀ y₀) s hs
  obtain ⟨γ, hγ, hγ'⟩ := L.metric
  have l₀ := hAux n a Z₀ Γ₀ Y₀ π₀ Ω₀ hPhi9
  obtain ⟨chart4, hy₀, u₀⟩ := l₀.2.2.1 c₀ y₀ hx
  have l := fun t : O => (hAux n a (Z t) (Γ t) (Y t) (π t) (Ω t) (hPsiAux t t.2)).2.2.2.1 _ _ (selectionBoundImplies.up_upper_of_equivariant (c t) u₀ (hΨ t))
  have eq : ∀ (t : O) y, (y, t.1) ∈ D ∩ Prod.fst ⁻¹' chart4.target →
      Ψ t (chart4.symm y) ∈ (selectionBoundImplies.up (Φ t) (Ψ t) chart4 c₀ (c t)).source ∧
        selectionBoundImplies.up (Φ t) (Ψ t) chart4 c₀ (c t) (Ψ t (chart4.symm y)) = φ (y, t) := by
    intro t y hq
    have hy : y ∈ chart4.target := hq.2
    rw [selectionBoundImplies.mem_lifted_chart_source_iff, selectionBoundImplies.up_apply2, (Ψ t).symm_apply_apply, chart4.right_inv hy]
    exact ⟨⟨chart4.map_target hy, (L.sub hq.1).1, (L.eq t y hq.1).1⟩, (L.eq t y hq.1).2⟩
  have tg := fun (t : O) y (hq : (y, t.1) ∈ D ∩ Prod.fst ⁻¹' chart4.target) => (l t).2.1 (φ (y, t))
    ((eq t y hq).2 ▸ (selectionBoundImplies.up (Φ t) (Ψ t) chart4 c₀ (c t)).map_source (eq t y hq).1)
  refine ⟨D ∩ Prod.fst ⁻¹' chart4.target, chart4, fun t => selectionBoundImplies.up (Φ t) (Ψ t) chart4 c₀ (c t), φ,
    ⟨L.isOpen.inter (chart4.open_target.preimage continuous_fst), fun q hq => ⟨hq.2, (L.sub hq.1).2⟩,
      (l₀.2.2.2.1 _ _ u₀).1 L.baseHolomorphic, fun t => (l t).1 (L.holomorphic t), L.smooth.mono Set.inter_subset_left,
      fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1, eq, ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => ?_⟩,
      fun t y v hq => ?_, fun _ hMemEmpty => absurd hMemEmpty (Set.notMem_empty _)⟩, hy₀, (u₀ y₀ hy₀).2 ▸ hD, chart4.map_source hy₀⟩
  · obtain ⟨-, h1, h2, -⟩ := tg t y hq
    rw [← hγ' t y hq.1]
    unfold chartMetric
    rw [h2, (hPsiAux t t.2).g, h1]
  · obtain ⟨-, h1, h2, h3⟩ := tg t y hq
    obtain ⟨X, hX, hX'⟩ := L.isVector_sum_elim t y v hq.1
    refine ⟨X, ?_, hX'⟩
    rw [hX]
    unfold chartEndo
    rw [h2, h3, Function.comp_apply, h1]

end ProjectiveVarieties2.OperatorModel
