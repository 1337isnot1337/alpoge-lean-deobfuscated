/- Reading edition
Defines local coordinates at finite points and infinity and shows that they transport
finite covers to coverings of punctured discs where the discriminant stays nonzero.
-/

import P.GeometricBounds.P.PuncturedRootDiscAndPuiseuxBasics

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CuspChartConstruction
open Hyperbolic2 (ComplexVec normSq2)

theorem exists_separating_radius2 {Z : Set ℂ} (hDataZ : Z.Finite) :
    ∃ r > (0 : ℝ), ∀ b ∈ Z, ‖b‖ + r < r⁻¹ ∧ ∀ b' ∈ Z, b' ≠ b → 2 * r < ‖b' - b‖ := by
  have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b ∈ Z, ‖b‖ + r < r⁻¹ ∧ ∀ b' ∈ Z, b' ≠ b → 2 * r < ‖b' - b‖ := by
    refine (eventually_all_finite hDataZ).2 fun b _ => Eventually.and ?_ ((eventually_all_finite hDataZ).2 fun b' _ => ?_)
    · filter_upwards [tendsto_inv_nhdsGT_zero.eventually_gt_atTop (‖b‖ + 1), Ioo_mem_nhdsGT one_pos] with r h1 h2
      linarith [h2.2]
    · by_cases hb : b' = b
      · simp [hb]
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hb)))] with r h _
        linarith [h.2]
  obtain ⟨r, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨r, h2, h1⟩

theorem isCoveringMapOn_postcomp_partialHomeo {E A B : Type} [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace B]
    {f : E → A} {S : Set A} (hf : IsCoveringMapOn f S) (hc : Continuous f) (g : OpenPartialHomeomorph A B)
    (hg : ∀ a, g a ∈ g.target → a ∈ g.source) {T : Set B} (hT : T ⊆ g.target) (hS : MapsTo g.symm T S) :
    IsCoveringMapOn (g ∘ f) T := by
  intro y hy
  have hs : (g ∘ f) ⁻¹' g.target = f ⁻¹' g.source := Set.ext fun x => ⟨hg _, fun h => g.map_source h⟩
  have h := ((((hf _ (hS hy)).restrictPreimage g.source (g.map_target (hT hy))).homeomorph_comp
    g.toHomeomorphSourceTarget).subtypeVal_comp g.target g.open_target).comp_homeomorph (Homeomorph.setCongr hs)
  refine (IsEvenlyCovered.comp_subtypeVal g.target g.open_target (hs ▸ g.open_source.preimage hc) (hT hy)
    (I := f ⁻¹' {g.symm y}) ?_).to_isEvenlyCovered_preimage
  convert h using 1
  · rfl
  · exact (g.right_inv (hT hy)).symm

def localCoordinate (b : Option ℂ) (z : ℂ) : ℂ := b.elim z⁻¹ fun c => z - c

theorem local_coord_eq_pow_iff (b : Option ℂ) (e : ℕ) (z s : ℂ) : localCoordinate b z = s ^ e ↔ z = puiseuxCoord b e s := by
  cases b with
  | none => exact inv_eq_iff_eq_inv
  | some c => exact sub_eq_iff_eq_add'

def inversionHomeomorph : OpenPartialHomeomorph ℂ ℂ where
  toFun z := z⁻¹
  invFun z := z⁻¹
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' _ h := inv_ne_zero h
  map_target' _ h := inv_ne_zero h
  left_inv' z _ := inv_inv z
  right_inv' z _ := inv_inv z
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := continuousOn_inv₀
  continuousOn_invFun := continuousOn_inv₀

theorem isCoveringMapOn_punctured_disc {X : Type} [TopologicalSpace X] {C : BranchedDomain X 1} (hC : C.IsFiniteCover)
    (b : Option ℂ) {r : ℝ} (hr : ∀ t ∈ puncturedRootDisc 1 r, MvPolynomial.eval (fun _ => puiseuxCoord b 1 t) C.Δ ≠ 0) :
    IsCoveringMapOn (fun x : C.Ω => localCoordinate b (C.p x 0)) (ball 0 r \ {0}) := by
  have h1 := hC.2.2.1.homeomorph_comp (Homeomorph.funUnique (Fin 1) ℂ)
  have hc : Continuous (C.Ω.domRestrict C.p) :=
    continuous_iff_continuousAt.2 fun x => hC.2.2.1.continuousAt (hC.2.1 x x.2)
  have hD : ∀ t ∈ ball (0 : ℂ) r \ {0}, MvPolynomial.eval (fun _ => puiseuxCoord b 1 t) C.Δ ≠ 0 := fun t ht =>
    hr t ⟨ht.2, by simpa using ht.1⟩
  cases b with
  | none =>
    refine isCoveringMapOn_postcomp_partialHomeo h1 ((Homeomorph.funUnique (Fin 1) ℂ).continuous.comp hc) inversionHomeomorph
      (fun a ha h0 => ha (inv_eq_zero.2 h0)) (fun t ht => ht.2) fun t ht => ?_
    have h := hD t ht
    rw [puiseuxCoord, pow_one] at h
    exact h
  | some c =>
    refine (h1.homeomorph_comp (Homeomorph.subRight c)).mono fun t ht => ?_
    have h := hD t ht
    rw [puiseuxCoord, pow_one, Option.elim_some, add_comm] at h
    exact h

end ArithmeticCore.MilnorWood2.ChartCover2.CuspChartConstruction
