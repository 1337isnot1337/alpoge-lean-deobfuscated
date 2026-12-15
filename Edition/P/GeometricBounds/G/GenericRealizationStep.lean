/- Reading edition
Proves the generic realization step for covering data by lifting a quotient point and
choosing representatives indexed by group elements.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore
import P.GeometricBounds.C.CoveringComponentTopology
import P.GeometricBounds.V.VolumeScalingUnderSplitting
import P.GeometricBounds.D.DeckActionDimensionSplitting

noncomputable section

open MeasureTheory Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Core
open CoveringComponents VolumeScaling DeckSplitting

theorem generic_realization_step : GenericRealizationStep := by
  intro _ _ hL n i X _ A U z hU hz
  obtain ⟨a, rfl⟩ := Quotient.mk''_surjective z
  choose e he using fun j (g : A.G) => (hL X A j).2.2.2.2.1 g
  have hProjEq : ∀ j g y, A.proj j (e j g y) = A.proj j y := by
    intro j g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact A.principal.inv g b
  have hEquivariant2 : ∀ j (h : i ≤ j) g y, A.exists_power_series_correction h (e j g y) = e i g (A.exists_power_series_correction h y) := by
    intro j h g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact (he i g b).symm
  have hProjCovering : IsCoveringMap (A.proj i) := (hL X A i).2.2.1
  set z : A.recursiveStep i := Quotient.mk'' a with hzDef2
  set S := A.proj i ⁻¹' U.Ω with hS
  set F := A.proj i ⁻¹' {A.proj i z} with hF
  have hEncard : F.encard = (A.N i).index := ((hL X A i).2.1 (n + 1) U).2 _ hz
  have hFinite : F.Finite := Set.finite_of_encard_eq_coe hEncard
  set 𝒞 := (fun y => connectedComponentIn S y) '' F with h𝒞
  let _ : Fintype 𝒞 := (hFinite.image _).fintype
  have hG : ∀ y ∈ F, ∃ g, e i g z = y := by
    intro y hy
    obtain ⟨b, rfl⟩ := Quotient.mk''_surjective y
    obtain ⟨g, hg, -⟩ := A.principal.trans a b (mem_univ _) hy
    exact ⟨g, by rw [hzDef2, he, hg]⟩
  have hK : ∀ k : 𝒞, ∃ g, connectedComponentIn S (e i g z) = k.1 := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨g, hg⟩ := hG y hy
    exact ⟨g, by rw [hg]⟩
  choose g hg using hK
  have hMemIff : ∀ (k : 𝒞) y, e i (g k) y ∈ S ↔ y ∈ S := fun k y => by
    simp only [hS, mem_preimage, hProjEq]
  have hImageEq : ∀ k : 𝒞, e i (g k) '' connectedComponentIn S z = k.1 := fun k => by
    rw [image_component_eq S _ (hMemIff k), hg]
  have hpI : ∀ (k : 𝒞) y, (U.pull (A.proj i)).p (e i (g k) y) = (U.pull (A.proj i)).p y := by
    intro k y
    show U.p (A.proj i _) = U.p (A.proj i _)
    rw [hProjEq]
  have h0 : connectedComponentIn S z ⊆ S := connectedComponentIn_subset S z
  have hClopen : IsClopen ((↑) ⁻¹' connectedComponentIn S z : Set S) :=
    component_preimage_clopen hU.1 hProjCovering z
  have hComponentDisjoint : ∀ (k k' : 𝒞) y y', y ∈ connectedComponentIn S z → y' ∈ connectedComponentIn S z →
      e i (g k) y = e i (g k') y' → k = k' := by
    intro k k' y y' hy hy' hImgEq
    have h1 : e i (g k) y ∈ k.1 := hImageEq k ▸ mem_image_of_mem _ hy
    have h2 : e i (g k) y ∈ k'.1 := by rw [hImgEq, ← hImageEq k']; exact mem_image_of_mem _ hy'
    have c1 : k.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k] at h1 ⊢; exact connectedComponentIn_eq h1
    have c2 : k'.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k'] at h2 ⊢; exact connectedComponentIn_eq h2
    exact Subtype.ext (c1.trans c2.symm)
  have hComponentCover : ∀ w ∈ S, ∃ k : 𝒞, ∃ y₀ ∈ connectedComponentIn S z, e i (g k) y₀ = w := by
    intro w hw
    obtain ⟨y, hy, hyw⟩ := exists_lift_in_component hU hProjCovering hw hz
    have hyF : y ∈ F := hy
    refine ⟨⟨_, mem_image_of_mem _ hyF⟩, ?_⟩
    have hw' : w ∈ e i (g ⟨_, mem_image_of_mem _ hyF⟩) '' connectedComponentIn S z := by
      rw [hImageEq]
      show w ∈ connectedComponentIn S y
      rw [← connectedComponentIn_eq hyw]
      exact mem_connectedComponentIn hw
    obtain ⟨y₀, hy₀, h⟩ := hw'
    exact ⟨y₀, hy₀, h⟩
  refine ⟨Fintype.card 𝒞, ?_, fun φ _ => ⟨?_, fun j h => ?_⟩⟩
  · rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    calc 𝒞.ncard ≤ F.ncard := Set.ncard_image_le hFinite
      _ = (A.N i).index := by rw [Set.ncard_def, hEncard]; rfl
  · have hinv : ∀ (s ε : ℝ) (k : 𝒞) y, (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) (e i (g k) y) =
        (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) y := by
      intro s ε k y
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply, BranchedDomain.α, hpI, hProjEq]
    have hCount := volume_eq_mul_of_dim_eq_mul (U.pull (A.proj i)) ((U.pull (A.proj i)).comp z) (Fintype.card 𝒞)
      (φ ∘ A.proj i) fun s ε => (dim_eq_card_mul_of_deck_action (U.pull (A.proj i)) (connectedComponentIn S z)
        (fun k => e i (g k)) hpI hMemIff h0 hClopen hComponentDisjoint hComponentCover _ (hinv s ε)).2
    exact hCount.symm.le
  · have hcomp : A.proj i ∘ A.exists_power_series_correction h = A.proj j := ((hL X A j).2.2.2.2.2 i h).1
    have hCont : Continuous (A.exists_power_series_correction h) := ((hL X A j).2.2.2.2.2 i h).2.1.continuous
    have hreg : ((U.pull (A.proj i)).comp z).pull (A.exists_power_series_correction h) =
        BranchedDomain.mk (A.exists_power_series_correction h ⁻¹' connectedComponentIn S z) (U.pull (A.proj j)).p U.Δ := by
      show BranchedDomain.mk _ ((U.p ∘ A.proj i) ∘ A.exists_power_series_correction h) U.Δ = BranchedDomain.mk _ (U.p ∘ A.proj j) U.Δ
      rw [← hcomp]; rfl
    have hProjComm : ∀ (k : 𝒞) y, (U.pull (A.proj j)).p (e j (g k) y) = (U.pull (A.proj j)).p y := by
      intro k y
      show U.p (A.proj j _) = U.p (A.proj j _)
      rw [hProjEq]
    have hPullMemIff : ∀ (k : 𝒞) y, e j (g k) y ∈ (U.pull (A.proj j)).Ω ↔ y ∈ (U.pull (A.proj j)).Ω := by
      intro k y
      show A.proj j _ ∈ U.Ω ↔ A.proj j _ ∈ U.Ω
      rw [hProjEq]
    have hComponentPreimageSub : A.exists_power_series_correction h ⁻¹' connectedComponentIn S z ⊆ (U.pull (A.proj j)).Ω := by
      intro y hy
      show A.proj j y ∈ U.Ω
      rw [← hcomp]; exact h0 hy
    have hPreimageClopen : IsClopen ((↑) ⁻¹' (A.exists_power_series_correction h ⁻¹' connectedComponentIn S z) : Set (U.pull (A.proj j)).Ω) :=
      have hMapMem : ∀ y : (U.pull (A.proj j)).Ω, A.exists_power_series_correction h y.1 ∈ S := fun y => by
        show A.proj i (A.exists_power_series_correction h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact y.2
      hClopen.preimage (f := fun y : (U.pull (A.proj j)).Ω => (⟨A.exists_power_series_correction h y, hMapMem y⟩ : S))
        (Continuous.subtype_mk (hCont.comp continuous_subtype_val) hMapMem)
    have hPreimageDisjoint : ∀ (k k' : 𝒞) y y', y ∈ A.exists_power_series_correction h ⁻¹' connectedComponentIn S z →
        y' ∈ A.exists_power_series_correction h ⁻¹' connectedComponentIn S z → e j (g k) y = e j (g k') y' → k = k' := by
      intro k k' y y' hy hy' hImgEq
      refine hComponentDisjoint k k' _ _ hy hy' ?_
      rw [← hEquivariant2, ← hEquivariant2, hImgEq]
    have hPreimageCover : ∀ y ∈ (U.pull (A.proj j)).Ω, ∃ k : 𝒞, ∃ y₀ ∈ A.exists_power_series_correction h ⁻¹' connectedComponentIn S z,
        e j (g k) y₀ = y := by
      intro y hy
      have hyS : A.exists_power_series_correction h y ∈ S := by
        show A.proj i (A.exists_power_series_correction h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact hy
      obtain ⟨k, y₀, hy₀, hk⟩ := hComponentCover _ hyS
      refine ⟨k, (e j (g k)).symm y, ?_, by simp⟩
      have : e i (g k) (A.exists_power_series_correction h ((e j (g k)).symm y)) = e i (g k) y₀ := by
        rw [← hEquivariant2, Homeomorph.apply_symm_apply, hk]
      show A.exists_power_series_correction h ((e j (g k)).symm y) ∈ connectedComponentIn S z
      rw [(e i (g k)).injective this]; exact hy₀
    have := (dim_eq_card_mul_of_deck_action (U.pull (A.proj j)) (A.exists_power_series_correction h ⁻¹' connectedComponentIn S z)
      (fun k => e j (g k)) hProjComm hPullMemIff hComponentPreimageSub hPreimageClopen hPreimageDisjoint hPreimageCover (φ ∘ A.proj j) fun k y => by
        simp only [Function.comp_apply, hProjEq]).1
    rw [hreg, this]
    exact le_rfl

end ArithmeticCore.MilnorWood2.Core
