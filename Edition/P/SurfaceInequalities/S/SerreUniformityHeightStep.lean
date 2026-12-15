/- Reading edition
Proves a uniformity step bounding the height of a tuple by a cardinality multiple. It
works with a submodule spanned by the data and the generic assumptions.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem submodule_bound_of_mean_and_degree : NormExtensionReduction := by
  intro hB hG L Ω _ _ _ t ht Y _ _ ν U f S hν
  obtain ⟨hgA, hSpanData⟩ := hG L Ω t ht Y S
  set W : Submodule Ω Y := Submodule.span Ω (S : Set Y) with hW
  let μ : NormalizedPlace L t → Y × Y → ℝ≥0 := fun b p => ν b p.1 ⊔ spanGauge b.1 (S : Set Y) p.2
  have hμA : HasGaloisOrthonormalBasis μ (U.prod W) :=
    ((hB.2.degree L Ω t ht Y Y Y).prod ν (fun b => spanGauge b.1 (S : Set Y)) U W hν hgA).1
  let g : Y × Y →ₗ[Ω] Y := f.coprod LinearMap.id
  have hg : ∀ p : Y × Y, g p = f p.1 + p.2 := fun p => by simp [g]
  have hDegreeProd := ((hB.2.degree L Ω t ht (Y × Y) Y Y).shift_div_gen_eq μ g (U.prod W) hμA).1
  have hNuZero : ∀ b, ν b 0 = 0 := by
    intro b
    obtain ⟨r, e, -, hon⟩ := hν.1 b
    have h := hon (fun _ => 0)
    simp only [zero_smul, Finset.sum_const_zero, map_zero] at h
    rw [h]
    exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) (by positivity)
  have hg0 : ∀ b : NormalizedPlace L t, spanGauge b.1 (S : Set Y) 0 ≤ 0 := fun b =>
    (hSpanData b 0 W.zero_mem 0).2 ⟨0, by simp, by simp⟩
  have hle : ∀ b (p : Y × Y), p ∈ U.prod W → quotientNorm2 (μ b) g (U.prod W) (g p) ≤ μ b p :=
    fun b p hp => csInf_le (OrderBot.bddBelow _) ⟨p, hp, rfl, rfl⟩
  refine ⟨fun b => quotientNorm2 (μ b) g (U.prod W), (U.prod W).map g, hDegreeProd, ?_, ?_, ?_⟩
  · intro φ hφ
    have hp : ((φ, 0) : Y × Y) ∈ U.prod W := Submodule.mem_prod.2 ⟨hφ, W.zero_mem⟩
    have hgp : g (φ, 0) = f φ := by simp [hg]
    refine ⟨Submodule.mem_map.2 ⟨_, hp, hgp⟩, fun b => ?_⟩
    have := hle b _ hp
    rw [hgp] at this
    exact this.trans (sup_le le_rfl ((hg0 b).trans (by positivity)))
  · intro s hs
    have hp : ((0, s) : Y × Y) ∈ U.prod W :=
      Submodule.mem_prod.2 ⟨U.zero_mem, Submodule.subset_span hs⟩
    have hgp : g (0, s) = s := by simp [hg]
    refine ⟨Submodule.mem_map.2 ⟨_, hp, hgp⟩, fun b => ?_⟩
    have := hle b _ hp
    rw [hgp] at this
    refine this.trans (sup_le (by rw [hNuZero]; positivity) ?_)
    refine (hSpanData b s (Submodule.subset_span hs) 1).2 ⟨fun s' => if s' = s then 1 else 0, ?_, ?_⟩
    · intro s' _
      dsimp only
      split_ifs <;> simp
    · have hs' : s ∈ S := hs
      simp [ite_smul, hs']
  · intro b ψ hψ h1
    have hMuProd : HasOrthogonalBasis b.1 (μ b) (U.prod W) := hμA.1 b
    obtain ⟨v, hvMem, hgEq, hq⟩ :=
      ((hB.2.norm Ω (Y × Y) Y b.1).quotient2 (μ b) g (U.prod W) hMuProd).2 ψ hψ
    have hv1 : μ b v ≤ 1 := by rw [hq]; exact h1
    obtain ⟨hLeftLe, hga⟩ := sup_le_iff.1 hv1
    obtain ⟨hvU, hvW⟩ := Submodule.mem_prod.1 hvMem
    obtain ⟨c, hc, hcs⟩ := (hSpanData b v.2 hvW 1).1 hga
    exact ⟨v.1, hvU, hLeftLe, c, hc, by rw [← hgEq, hg, hcs]⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
