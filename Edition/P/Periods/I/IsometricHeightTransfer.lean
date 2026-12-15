/- Reading edition
Shows that pulling back along an isometric embedding preserves lattice sections, label
symmetry, conjugation, packed mask matches, fixed cells, coordinates and quadratic height
growth, giving the enlarged height transfer statement.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.AdditionalResults.T.ThetaAnalyticityAndTranslations

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix ArithmeticThetaSystem

namespace EffectiveEnlargedHeightTransfer

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {Y : ArithmeticThetaSystem g' k' Γ}
  {φ : Hom Y X}

theorem lattice_section_comp_isometric (hφ : φ.IsIsometricEmbedding) {q : ℕ} {F : V (Fin g) → ℂ}
    (hF : IsLatticeSection X.Ω X.lattice q F) : IsLatticeSection Y.Ω Y.lattice q (F ∘ φ.real) := by
  obtain ⟨N, hN⟩ := φ.linear
  refine ⟨?_, fun l hl => funext fun a => ?_⟩
  · have h := IsHolomorphicAtIdentity.abelianProd Y.siegelProof (α := Unit) (W := fun _ => X.Ω) (fun _ => X.siegelProof) (l := fun _ => (q : ℝ))
      (G := fun _ => F) (fun _ => hF.1) (fun _ => φ.real) (fun _ => N) (fun _ a => hN a) (k := (q : ℝ))
      (fun a b => by simp [hφ.isometry a b])
    convert h using 1
    funext a
    simp
  · have e := congrFun (hF.2 _ (φ.lattice l hl)) (φ.real a)
    simp only [translateWitt, Function.comp_apply, map_add] at e ⊢
    rw [← hφ.isometry (withTensor l) a, φ.realTensor]
    exact e

theorem label_symmetry_pullback {σ : Γ} {n : ℕ} {a a' : RatCharSpace (Fin g')} (h : HasLabelSymmetry (Y.action σ) n a a') :
    HasLabelSymmetry (X.action σ) n (φ.hLattice10 a) (φ.hLattice10 a') := by
  unfold HasLabelSymmetry
  rw [← map_smul, ← map_smul]
  exact φ.action σ _ _ h

theorem conjugate_on_classes_comp {σ : Γ} {F F' : V (Fin g) → ℂ} (h : ConjugateOnRationalClasses σ.1 (X.action σ) F F') :
    ConjugateOnRationalClasses σ.1 (Y.action σ) (F ∘ φ.real) (F' ∘ φ.real) := by
  intro a
  obtain ⟨n, n₀, hn⟩ := h (φ.hLattice10 a)
  refine ⟨n, n₀, fun a' m => ?_⟩
  simp only [Function.comp_apply, φ.realTensor]
  exact hn _ (label_symmetry_pullback m)

theorem matchesPackedMasks_map (hφ : φ.IsIsometricEmbedding) {σ : Γ} {b b' : V (Fin g')} (h : Y.ValuesConjugate σ b b') :
    X.ValuesConjugate σ (φ.real b) (φ.real b') := by
  intro r r₀ hr
  obtain ⟨κ, hKappa, hκ⟩ := h r r₀ hr
  exact ⟨κ, hKappa, fun F F' hF hF' c =>
    hκ _ _ (lattice_section_comp_isometric hφ hF) (lattice_section_comp_isometric hφ hF') (conjugate_on_classes_comp c)⟩

private theorem sym_first_basis_eq (x : V (Fin g')) (i : Fin g') :
    sym (withTensor ((Pi.single i 1, 0) : RatCharSpace (Fin g'))) x = x.2 i := by
  simp [sym, withTensor, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

private theorem sym_second_basis_eq (x : V (Fin g')) (i : Fin g') :
    sym (withTensor ((0, Pi.single i 1) : RatCharSpace (Fin g'))) x = -x.1 i := by
  simp [sym, withTensor, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

theorem mem_torsion_of_real_mem (hφ : φ.IsIsometricEmbedding) {x : V (Fin g')} (h : φ.real x ∈ X.periodLattice3) :
    x ∈ Y.periodLattice3 := by
  obtain ⟨l, hl, e⟩ := (ArithmeticThetaSystem.mem_periodLattice_iff5 (X := X)).1 h
  have key (a : RatCharSpace (Fin g')) : sym (withTensor a) x = hyPolar (φ.hLattice10 a) l := by
    rw [← hφ.isometry, φ.realTensor, ← e, sym_withTensor_eq_ratSymp]
  obtain ⟨m, hm⟩ : ∃ m : RatCharSpace (Fin g'), withTensor m = x := by
    refine ⟨(fun i => -hyPolar (φ.hLattice10 (0, Pi.single i 1)) l, fun i => hyPolar (φ.hLattice10 (Pi.single i 1, 0)) l), ?_⟩
    ext i
    · simp only [withTensor, Rat.cast_neg]
      rw [← key, sym_second_basis_eq, neg_neg]
    · simp only [withTensor]
      rw [← key, sym_first_basis_eq]
  refine (ArithmeticThetaSystem.mem_periodLattice_iff5 (X := Y)).2 ⟨m, hφ.reflects m ?_, hm⟩
  have : withTensor (φ.hLattice10 m) = withTensor l := by rw [← φ.realTensor, hm, e]
  rw [withTensor_injective this]
  exact hl

theorem fixed_cell_iff_of_isometric (ex : ExistsPackedMaskImage) (un : PackedMaskCompatible) (hφ : φ.IsIsometricEmbedding) {b : V (Fin g')} :
    X.IsGaloisFixed (φ.real b) ↔ Y.IsGaloisFixed b := by
  refine ⟨fun h σ => ?_, fun h σ => matchesPackedMasks_map hφ (h σ)⟩
  obtain ⟨b', hb'⟩ := ex _ _ _ Y σ b
  have hX : φ.real b - φ.real b' ∈ X.periodLattice3 :=
    ((un _ _ _ X σ).1 _ _ _ _ (matchesPackedMasks_map hφ hb') (by rw [sub_self]; exact zero_mem _)).1 (h σ)
  have hY : b - b' ∈ Y.periodLattice3 := mem_torsion_of_real_mem hφ (by rwa [map_sub])
  exact ((un _ _ _ Y σ).1 _ _ _ _ hb' (by rw [sub_self]; exact zero_mem _)).2 hY

theorem coords_in_comp_isometric (hφ : φ.IsIsometricEmbedding) {r : ℕ} {ι : Type} {F : ι → V (Fin g) → ℂ}
    (h : X.IsVirtuallyStableFamily r F) : Y.IsVirtuallyStableFamily r fun l => F l ∘ φ.real := by
  obtain ⟨r₀, hR0Pos, form, H, hH, hRest⟩ := h
  refine ⟨r₀, hR0Pos, fun l => lattice_section_comp_isometric hφ (form l), ⟨H, hH, fun σ hσ => ?_⟩⟩
  obtain ⟨d, d₀, hd⟩ := hRest σ hσ
  exact ⟨d, d₀, fun l => conjugate_on_classes_comp (hd l)⟩

theorem quadratic_growth_comp_iff {ι : Type} {F : ι → V (Fin g) → ℂ} {b : V (Fin g')} {η : ℝ} :
    HasQuadraticHeightGrowth2 (fun l => F l ∘ φ.real) b η ↔ HasQuadraticHeightGrowth2 F (φ.real b) η := by
  simp only [HasQuadraticHeightGrowth2, Function.comp_apply, map_nsmul]

theorem theta_height_bound_iff_of_isometric (hasCompatibleGaloisLift : NormalTorsionKernel) (hBounds27 : FixedHeightRules) (hφ : φ.IsIsometricEmbedding) (i₀ : Γ.index ≠ 0)
    {b : V (Fin g')} (hb : Y.IsGaloisFixed b) (η : ℝ) : X.HasThetaHeightBound (φ.real b) η ↔ Y.HasThetaHeightBound b η := by
  refine ⟨fun h => ?_, fun h => ⟨h.1, fun r ι _ F hF => quadratic_growth_comp_iff.1 (h.2 r ι _ (coords_in_comp_isometric hφ hF))⟩⟩
  obtain ⟨rat, zero, -⟩ := hasCompatibleGaloisLift _ _ _ X 2 two_ne_zero even_two
  refine (hBounds27 _ _ _ Y b η hb).1 2 (LayeredIndex (Fin g) 2) (fun l => scaledThetaCoordinate 2 X.Ω l ∘ φ.real) i₀
    (coords_in_comp_isometric hφ rat) (fun x => zero (φ.real x)) ?_
  exact quadratic_growth_comp_iff.2 (h.2 2 _ _ rat)

end EffectiveEnlargedHeightTransfer

theorem effective_enlarged_height_transfer : ExistsPackedMaskImage → PackedMaskCompatible → NormalTorsionKernel → FixedHeightRules → EffectiveEnlargedHeightTransfer := by
  intro ex un hasCompatibleGaloisLift hBounds27 g k Γ X g' k' Y φ b hφ
  exact ⟨EffectiveEnlargedHeightTransfer.fixed_cell_iff_of_isometric ex un hφ, fun i₀ hb η => EffectiveEnlargedHeightTransfer.theta_height_bound_iff_of_isometric hasCompatibleGaloisLift hBounds27 hφ i₀ hb η⟩

end PeriodLatticeRealization.ConcreteEstimates
