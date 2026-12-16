/- Reading edition
Relates the image of the ring of regular functions under a function field isomorphism to the
generic point. An inclusion of that image in a valuation ring pulls back to an inclusion in
the inverse image ring. These observations reduce the atlas construction to affine opens.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

section atlas_existence_reduction
open AlgebraicGeometry

theorem valuation_eq_one_of_mem_inv_mem2 {K : Type} [Field K] (W : ValuationSubring K) {s : K}
    (hs : s ≠ 0) (h1 : s ∈ W) (h2 : s⁻¹ ∈ W) : W.valuation s = 1 := by
  have hu : IsUnit (⟨s, h1⟩ : W) :=
    ⟨⟨⟨s, h1⟩, ⟨s⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hs),
      Subtype.ext (inv_mul_cancel₀ hs)⟩, rfl⟩
  exact (W.valuation_eq_one_iff _).1 hu

theorem genericPoint_mem_of_regular_image {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' regularFunctions U) : genericPoint X ∈ U := by
  have h1 : (1 : K) ∈ (B : Set K) := B.one_mem
  rw [hB] at h1
  obtain ⟨f, ⟨h, _, _⟩, _⟩ := h1
  exact h

theorem regularFunctions_subset_comap {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [IsIntegral X] (e : X.functionField ≃+* K) {U : X.Opens} {B : Subalgebra R K}
    (hB : (B : Set K) = e '' regularFunctions U) (W : ValuationSubring K) (hSubset65 : (B : Set K) ⊆ W) :
    regularFunctions U ⊆ (W.comap e.toRingHom : Set X.functionField) := by
  intro f hf
  rw [SetLike.mem_coe, ValuationSubring.mem_comap]
  exact hSubset65 (hB ▸ ⟨f, hf, rfl⟩)

end atlas_existence_reduction

theorem atlas_existence_reduction : EtaleAtlasImplication := by
  intro hC hS hE R K _ _ _ X _ t _ _ e he
  refine ⟨{c | ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧
    (c.1 : Set K) = e '' regularFunctions U ∧ IsAffineChart c.1 c.2}, ⟨?_, ?_, ?_⟩⟩
  · rintro c ⟨U, -, -, h⟩
    exact h
  · intro W hW
    have hO : ∀ a, constants2 t a ∈ W.comap e.toRingHom := fun a => by
      rw [ValuationSubring.mem_comap]
      show e (constants2 t a) ∈ W
      rw [he]
      exact hW a
    obtain ⟨x, hx, -⟩ := hC R X t _ hO
    obtain ⟨U, B, z, hxU, hU, hB, hc⟩ := hE R K X t e he x
    refine ⟨(B, z), ⟨U, hU, hB, hc⟩, ?_⟩
    intro b hb
    have hb' : b ∈ e '' regularFunctions U := hB ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hgen := genericPoint_mem_of_regular_image e hB
    have hfx : f ∈ localRing2 x := ((hS R X t U hgen).2.1 f).1 hf x hxU
    exact ValuationSubring.mem_comap.1 (hx.1 hfx)
  · rintro W c ⟨U, hU, hB, -⟩ c' ⟨U', hU', hB', -⟩ hValLeft hValRight b hb
    have g := genericPoint_mem_of_regular_image e hB
    have g' := genericPoint_mem_of_regular_image e hB'
    have hsU := regularFunctions_subset_comap e hB W hValLeft
    have hComap := regularFunctions_subset_comap e hB' W hValRight
    have hO : ∀ a, constants2 t a ∈ W.comap e.toRingHom := fun a =>
      hsU ((hS R X t U g).1 a)
    obtain ⟨x, hxU, hx⟩ := ((hS R X t U g).2.2 hU).2 _ hsU
    obtain ⟨x', hMemU, hx'⟩ := ((hS R X t U' g').2.2 hU').2 _ hComap
    have hxx : x' = x := (hC R X t _ hO).unique hx' hx
    subst hxx
    have hb' : b ∈ e '' regularFunctions U' := hB' ▸ hb
    obtain ⟨f, hf, rfl⟩ := hb'
    have hfx : f ∈ localRing2 x' := ((hS R X t U' g').2.1 f).1 hf x' hMemU
    obtain ⟨s, hs, hs0, hsi, hFMem⟩ := ((hS R X t U g).2.2 hU).1 x' hxU f hfx
    have hesMem : e s ∈ (c.1 : Set K) := hB ▸ ⟨s, hs, rfl⟩
    have hesfMem : e (s * f) ∈ (c.1 : Set K) := hB ▸ ⟨s * f, hFMem, rfl⟩
    refine ⟨e s, hesMem, ?_, by rw [← map_mul]; exact hesfMem⟩
    refine valuation_eq_one_of_mem_inv_mem2 W (by simpa using hs0) (hValLeft hesMem) ?_
    rw [← map_inv₀]
    exact ValuationSubring.mem_comap.1 (hx'.1 hsi)

end ArithmeticCore.SmoothCurveData
