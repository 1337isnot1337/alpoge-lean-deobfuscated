/- Reading edition
Proves restriction compatibility, subtractivity and nonvanishing on basic opens for
evaluating scheme sections at points, and uses these to establish a separation statement
for sections of an abelian variety.
-/

module

public import P.AbelianHeights.A.AbelianFunctionsAsThetaRatios

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry Opposite

namespace AbelianVariety2

private theorem preimage_top_of_le {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U V : Y.Opens} (hVU : V ≤ U) (hV : ⊤ ≤ P ⁻¹ᵁ V) : ⊤ ≤ P ⁻¹ᵁ U :=
  hV.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hVU)).le

private theorem sectionValue_restrict {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U V : Y.Opens} (hVU : V ≤ U) (s : Γ(Y, U)) (hV : ⊤ ≤ P ⁻¹ᵁ V) :
    sectionValue2 P V (Y.presheaf.map (homOfLE hVU).op s) = sectionValue2 P U s := by
  simp only [sectionValue2, hV, preimage_top_of_le P hVU hV, ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private theorem sectionValue_sub {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U : Y.Opens} (hU : ⊤ ≤ P ⁻¹ᵁ U) (a b : Γ(Y, U)) :
    sectionValue2 P U (a - b) = sectionValue2 P U a - sectionValue2 P U b := by
  simp only [sectionValue2, hU, ↓reduceDIte, map_sub]

private theorem sectionValue_ne_zero_of_basicOpen {Y : Scheme} (P : Spec (.of ℂ) ⟶ Y) {U : Y.Opens}
    (s : Γ(Y, U)) (hs : ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s) : sectionValue2 P U s ≠ 0 := by
  rw [← sectionValue_restrict P (Y.basicOpen_le s) s hs]
  simp only [sectionValue2, hs, ↓reduceDIte]
  exact (((Y.toRingedSpace.isUnit_res_basicOpen s).map (P.appLE _ ⊤ hs).hom).map
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom).ne_zero

end AbelianVariety2

open AbelianVariety2 in
public theorem section_separation_holds : hitsOpensImpliesReprUnique := by
  intro hD F _ A σ U t u N M hM hMBound hN f f' h V hV hVSub hf hf'
  obtain ⟨U₁, hU₁, s₁, rfl, hs₁⟩ := hf
  obtain ⟨U₂, hU₂, s₂, rfl, hs₂⟩ := hf'
  have hx₀ := nonempty_preirreducible_inter U₁.isOpen U₂.isOpen ⟨_, hU₁.some.2⟩
    ⟨_, hU₂.some.2⟩
  have hg : genericPoint A.toOver.left ∈ U₁ ⊓ U₂ :=
    ((genericPoint_spec A.toOver.left).mem_open_set_iff (U₁ ⊓ U₂).isOpen).mpr
      (by simpa using hx₀)
  have e₁ := A.toOver.left.presheaf.germ_res_apply (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
    (genericPoint A.toOver.left) hg s₁
  have e₂ := A.toOver.left.presheaf.germ_res_apply (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
    (genericPoint A.toOver.left) hg s₂
  by_contra hNonzero
  set r := A.toOver.left.presheaf.map (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)).op s₁ -
    A.toOver.left.presheaf.map (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)).op s₂ with hrDef
  have hr : r ≠ 0 := by
    intro h0
    apply hNonzero
    change A.toOver.left.presheaf.germ _ _ _ s₁ = A.toOver.left.presheaf.germ _ _ _ s₂
    rw [← e₁, ← e₂, sub_eq_zero.mp h0]
  obtain ⟨x, hx⟩ := TopologicalSpace.Opens.ne_bot_iff_nonempty _ |>.mp
    ((basicOpen_eq_bot_iff r).not.mpr hr)
  obtain ⟨z, hzV, hz⟩ := hD F A σ U t u N M hM hMBound hN _ ⟨⟨x, hx⟩⟩ V hV hVSub
  have hBasicOpen := preimage_top_of_le _ (A.toOver.left.basicOpen_le r) hz
  apply sectionValue_ne_zero_of_basicOpen _ r hz
  rw [hrDef, sectionValue_sub _ hBasicOpen, sectionValue_restrict _ _ _ hBasicOpen, sectionValue_restrict _ _ _ hBasicOpen,
    ← (hs₁ z hzV).2, ← (hs₂ z hzV).2, sub_self]

end ArithmeticCore.AbelianHeights2
