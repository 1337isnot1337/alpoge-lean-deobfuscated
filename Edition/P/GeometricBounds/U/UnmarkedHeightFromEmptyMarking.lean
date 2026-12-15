/- Reading edition
Applies the marked height bound to the empty family of characters and forgets the point
conditions on the resulting smooth form disks.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2

open scoped LaurentSeries

private theorem smooth_form_disk_of_pointed {F E : Type} [Field F] [Field E] [Algebra F E] {g n : ℕ}
    {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {v : AbsoluteValue E ℝ} {ι : A →ₐ[F] E⸨X⸩} {μ : E}
    (h : IsPointedSmoothFormDisk g χ v ι μ) : IsSmoothFormDisk g v ι μ := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  obtain ⟨c, f, hf, ho, hl, hcSpec, -⟩ := h.2.2 k hk
  exact ⟨f, hf ▸ (Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, rfl⟩), ho, hl, hcSpec⟩

theorem unmarked_height_from_marked_height : UnmarkedHeightFromMarkedHeight := by
  intro g r ε B h F _ _ hr A S hA hSmall
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ :=
    h F hr A Fin.elim0 S hA (fun i => i.elim0) fun w hw => by
      obtain ⟨ι, μ, O, B', hd, hO, hB, hs, hSpec⟩ := hSmall w hw
      exact ⟨ι, μ, O, B', hd, hO, hB, hs, hSpec, fun i => i.elim0⟩
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν,
    fun v => (hμ v).imp fun _ => smooth_form_disk_of_pointed,
    fun v => (hν v).imp fun _ => smooth_form_disk_of_pointed, hfin, hsum⟩

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
