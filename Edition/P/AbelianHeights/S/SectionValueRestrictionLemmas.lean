/- Reading edition
Proves that evaluating sections at points and germs into the function field are compatible
with restriction to smaller opens, then derives linear independence of analytic section
values.
-/

module
public import P.AbelianHeights.A.AnalyticSectionIndependence

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry

private lemma section_value_restrict3 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {W U : Y.Opens} (hWU : W ≤ U) (hP : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    AbelianVariety2.sectionValue2 P W (Y.presheaf.map (homOfLE hWU).op s) =
      AbelianVariety2.sectionValue2 P U s := by
  have hTopLe : ⊤ ≤ P ⁻¹ᵁ U := fun y hy => hWU (hP hy)
  unfold AbelianVariety2.sectionValue2
  simp only [hP, hTopLe, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma germ_function_field_restrict {Y : Scheme} [IrreducibleSpace Y] {W U : Y.Opens}
    [Nonempty W] [Nonempty U] (hWU : W ≤ U) (s : Γ(Y, U)) :
    (Y.germToFunctionField W).hom (Y.presheaf.map (homOfLE hWU).op s) =
      (Y.germToFunctionField U).hom s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem section_values_linear_independent : sectionIndependenceImplication := by
  intro hHyp F _ A σ U t u N M hM hu hN n c f h V hV hVNontrivial hf hfCond hsum
  choose openSet hNondegX2 s hs hSectionSpec2 using hfCond
  obtain ⟨z0, hz0Mem⟩ := hVNontrivial
  let pt : Spec (.of ℂ) := default
  let x0 : A.toOver.left := (Additive.toMul (A.scaledMatrixUniformization u N M z0)).left.base pt
  have hx0 : ∀ k, x0 ∈ openSet k := fun k =>
    (hSectionSpec2 k z0 hz0Mem).1 (show pt ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
  let S : A.toOver.left.Opens :=
    ⟨⋂ k, (openSet k : Set A.toOver.left), isOpen_iInter_of_finite fun k => (openSet k).isOpen⟩
  obtain ⟨W, hWAffine, hxW2, hWSub⟩ := exists_isAffineOpen_mem_and_subset (U := S) (Set.mem_iInter.2 hx0)
  have hWU : ∀ k, W ≤ openSet k := fun k x hx => Set.mem_iInter.1 (hWSub hx) k
  have hWNonempty : Nonempty W := ⟨⟨x0, hxW2⟩⟩
  let s' : Fin n → Γ(A.toOver.left, W) := fun k =>
    A.toOver.left.presheaf.map (homOfLE (hWU k)).op (s k)
  let V' := V ∩ {z | ⊤ ≤ (Additive.toMul (A.scaledMatrixUniformization u N M z)).left ⁻¹ᵁ W}
  have hcont : Continuous fun z : Fin A.dim → ℂ => N.mulVec (((M : ℂ)⁻¹) • z) :=
    Continuous.matrix_mulVec continuous_const (continuous_const_smul _)
  have hVOpen : IsOpen V' := hV.inter ((hu.isOpenPreimage W 0).1.preimage hcont)
  have hz0V : z0 ∈ V' := by
    refine ⟨hz0Mem, ?_⟩
    intro y _
    obtain rfl : y = pt := Subsingleton.elim (α := ↥(Spec (CommRingCat.of ℂ))) y pt
    exact hxW2
  refine hHyp F A σ U t u N M hM hu hN W hWNonempty hWAffine V' hVOpen ⟨z0, hz0V⟩ (fun z hz => hz.2) n c s'
    ?_ ?_
  · have hGermEq : (fun k => (A.toOver.left.germToFunctionField W).hom (s' k)) = f :=
      funext fun k => (germ_function_field_restrict (hWU k) (s k)).trans (hs k)
    rw [hGermEq]
    exact hf
  · intro z hz
    calc ∑ k, c k * AbelianVariety2.sectionValue2 (Additive.toMul (A.scaledMatrixUniformization u N M z)).left W (s' k)
        = ∑ k, c k * h k z := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(hSectionSpec2 k z hz.1).2]
          exact congrArg (c k * ·) (section_value_restrict3 _ (hWU k) hz.2 (s k))
      _ = 0 := hsum z hz.1

end ArithmeticCore.AbelianHeights2
