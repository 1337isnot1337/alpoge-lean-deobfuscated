/- Reading edition
Bounds the dimension of a section space by the dimension of a smaller weighted space plus
the number of linear vanishing conditions imposed at r marked points.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Core.VanishingConditionCount
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X]

private lemma holomorphic_congr {Y : Type} [TopologicalSpace Y] {m : ℕ} {W : BranchedDomain Y m} {f g : Y → ℂ} (hf : W.IsRegularAlong f)
    (h : ∀ y ∈ W.Ω, f y = g y) : W.IsRegularAlong g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h _ (hσ.2.2 ξ hξ).1).symm

theorem dim_le_add_vanishing_conditions (hl : BoxEstimates) (hT : HolomorphicJetApproximation) {n r : ℕ} {X' : Type} [TopologicalSpace X']
    {U V : BranchedDomain X (n + 1)} {J : X → ℂ} (hU : U.IsConnectedFiniteCover) (hUV : U.IsLeadingScaledAuto V J) (x : Fin r → X)
    (hxU : ∀ i, x i ∈ U.Ω) (π : X' → X) (d μ : ℕ) (hπ : U.IsCoveringOfDegree π d) {L : X → ℝ} (hL : U.IsAdmissibleFunction L)
    {φ : X' → ℝ} (hφ : (V.pull π).IsAdmissibleFunction φ)
    (hB : ∀ f ∈ (U.pull π).boundedStepPoints (L ∘ π), (∀ i z, π z = x i → (U.pull π).VanishesAt2 f z μ) →
      ∃ C : ℝ, ∀ w ∈ π ⁻¹' V.Ω, ‖f w‖ ^ 2 ≤ C * Real.exp (φ w)) :
    dim ((U.pull π).boundedStepPoints (L ∘ π)) ≤ dim ((V.pull π).boundedStepPoints φ) + r * (d * (μ + n).choose (n + 1)) := by
  classical
  have hCover10 := hl.cover (n + 1) X X' U π d hU.1 hπ
  have hU' : (U.pull π).IsFiniteCover := hCover10.1
  have hPullL : (U.pull π).IsAdmissibleFunction (L ∘ π) := hCover10.2.2.2.2.2.1 L hL
  have hLc : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) :=
    ((hl.hData27 (n + 1) X' (U.pull π) hU').2.2.2.2.2.2.2.2 _ hPullL).1
  obtain ⟨hVAdmissible, -, -, hPart⟩ := hl.change (n + 1) X U V J hU hUV
  obtain ⟨hCover, hCoverAux, -, -, hφc⟩ := hPart X' π d hπ
  obtain ⟨-, hDim, -, hSpanB⟩ := hφc (L ∘ π) hLc
  have hV' : (V.pull π).IsFiniteCover := (hl.cover (n + 1) X X' V π d hVAdmissible.1 hCover).1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, hOmegaEq, _⟩, _⟩ := hUV
    rw [hOmegaEq]; exact fun w hw => hw.1
  set A := Submodule.span ℂ ((U.pull π).boundedStepPoints (L ∘ π)) with hADef
  set B := Submodule.span ℂ ((V.pull π).boundedStepPoints φ) with hBDef
  have hAEq3 : (A : Set (X' → ℂ)) = (U.pull π).boundedStepPoints (L ∘ π) :=
    (hl.mass (n + 1) X' (U.pull π) hU').2.2.1 _
  have hAFin : Module.Finite ℂ A := ((hl.chartAux (n + 1) X' (U.pull π) hU').2 _ hPullL).2.1
  have hBFin : Module.Finite ℂ B := ((hl.chartAux (n + 1) X' (V.pull π) hV').2 _ hφ).2.1
  have hAMem : ∀ f : A, (f : X' → ℂ) ∈ (U.pull π).boundedStepPoints (L ∘ π) := fun f => by
    rw [← hAEq3]; exact f.2
  let R : (X' → ℂ) →ₗ[ℂ] (X' → ℂ) :=
    { toFun := fun f => (π ⁻¹' V.Ω).indicator f
      map_add' := fun f g => by
        ext w; simp only [Set.indicator_apply, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c f => by
        ext w; simp only [Set.indicator_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hR : ∀ f w, R f w = (π ⁻¹' V.Ω).indicator f w := fun _ _ => rfl
  have hHoloPull : ∀ f, (U.pull π).IsRegularAlong f → (V.pull π).IsRegularAlong (R f) := fun f hf =>
    holomorphic_congr (hCoverAux f hf) fun y hy => (Set.indicator_of_mem (s := π ⁻¹' V.Ω) hy f).symm
  have hRVanish : ∀ f, ∀ w ∉ (V.pull π).Ω, R f w = 0 := fun f w hw => by
    exact Set.indicator_of_notMem (s := π ⁻¹' V.Ω) hw f
  let restrictMap := R ∘ₗ A.subtype
  have hrange : LinearMap.range restrictMap = Submodule.span ℂ ((V.pull π).boundedStepPoints (L ∘ π)) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      apply Submodule.subset_span
      obtain ⟨hfh, -, C, hC⟩ := hAMem f
      refine ⟨hHoloPull _ hfh, hRVanish _, C, fun w hw => ?_⟩
      simp only [restrictMap, LinearMap.comp_apply, Submodule.subtype_apply, hR]
      rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
      exact hC w (hVU hw)
    · rw [Submodule.span_le]
      intro g hg
      obtain ⟨f, hf, hfg⟩ := hDim g hg
      refine ⟨⟨f, by rw [← SetLike.mem_coe, hAEq3]; exact hf⟩, ?_⟩
      ext w
      simp only [restrictMap, LinearMap.comp_apply, Submodule.subtype_apply, hR, Set.indicator_apply]
      split_ifs with hw
      · exact hfg hw
      · exact (hg.2.1 w hw).symm
  have hinj : Function.Injective restrictMap := by
    have h1 := LinearMap.finrank_range_add_finrank_ker restrictMap
    rw [hrange] at h1
    have h2 : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).boundedStepPoints (L ∘ π))) = Module.finrank ℂ A := hSpanB
    rw [h2] at h1
    have h3 : Module.finrank ℂ (LinearMap.ker restrictMap) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp h3
  have hfin : ∀ i, (π ⁻¹' {x i}).Finite := fun i => Set.finite_of_encard_eq_coe (hπ.2 (x i) (hxU i))
  have hcard : ∀ i, Nat.card (π ⁻¹' {x i}) = d := fun i => by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hπ.2 (x i) (hxU i)]; rfl
  have : ∀ i, Finite (π ⁻¹' {x i}) := fun i => (hfin i).to_subtype
  let I := Σ i : Fin r, (π ⁻¹' {x i})
  have : Fintype I := Fintype.ofFinite I
  have hHoloA : ∀ f ∈ A, (U.pull π).IsRegularAlong f := fun f hf => by
    rw [← SetLike.mem_coe, hAEq3] at hf; exact hf.1
  have hJetMap : ∀ p : I, ∃ l : A →ₗ[ℂ] (Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ),
      ∀ f, l f = 0 → (U.pull π).VanishesAt2 f.1 p.2.1 μ := by
    rintro ⟨i, z, hz⟩
    have hzMem : z ∈ (U.pull π).Ω := by
      show π z ∈ U.Ω
      rw [show π z = x i from hz]; exact hxU i
    exact (hT (n + 1) μ X' (U.pull π) hU' z hzMem).2.2 A hHoloA
  choose l hlv using hJetMap
  let Φ : A →ₗ[ℂ] (I → Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ) := LinearMap.pi l
  let K := LinearMap.ker Φ
  let T := restrictMap ∘ₗ K.subtype
  have hTInj : Function.Injective T := hinj.comp Subtype.val_injective
  have hRangeLe : LinearMap.range T ≤ B := by
    rintro _ ⟨f, rfl⟩
    apply Submodule.subset_span
    have hlZero : ∀ p, l p f.1 = 0 := fun p => by
      have := congrFun (LinearMap.mem_ker.mp f.2) p
      simpa [Φ] using this
    have hVanishOrder : ∀ i z, π z = x i → (U.pull π).VanishesAt2 (f.1 : X' → ℂ) z μ := fun i z hz =>
      hlv ⟨i, z, hz⟩ f.1 (hlZero _)
    obtain ⟨C, hC⟩ := hB _ (hAMem f.1) hVanishOrder
    refine ⟨hHoloPull _ (hAMem f.1).1, hRVanish _, C, fun w hw => ?_⟩
    simp only [T, restrictMap, LinearMap.comp_apply, Submodule.subtype_apply, hR]
    rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
    exact hC w hw
  have hK : Module.finrank ℂ K ≤ Module.finrank ℂ B := by
    rw [← LinearMap.finrank_range_of_inj hTInj]
    exact Submodule.finrank_mono hRangeLe
  have hΦ : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * (μ + n).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Fintype.card_eq_nat_card, Nat.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [show μ + (n + 1) - 1 = μ + n by omega]; ring
  have hrn : Module.finrank ℂ (LinearMap.range Φ) + Module.finrank ℂ K = Module.finrank ℂ A :=
    LinearMap.finrank_range_add_finrank_ker Φ
  show Module.finrank ℂ A ≤ Module.finrank ℂ B + _
  omega

end ArithmeticCore.MilnorWood2.Core.VanishingConditionCount
