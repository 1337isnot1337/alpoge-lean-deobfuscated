import P.M57609
import P.M19143

/-!
# Lower bound from the part of the box outside the kernel

On the grid box, consider the preimage of the evaluated word under the
translation at z. Low-weight projections vanish on this preimage, so
its length is bounded by the part of the box in the product kernel.
Compare the remaining length with relative length and return to the original
cells. The final error has one allowance per leaf and one for the box.

Reading edition of project 11, P.M68730.
-/

open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open w357961 w357961.w322504 w357961.v747052
open w357961 renaming w322504 → ValuedSpace
open w357961.w322504 renaming w553964 → lengthOf, w193360 → length_eq_image_add_kernel,
  w230914 → val_eq_length, w367611 → length_strictMono
open w357961.w560388.w779380 renaming v834982 → coordinatesOver, w756867 → leafCount
open w357961.w560388.w846893 renaming v973332 → WittCoordIdx
open w439130.w873140 renaming v394629 → boxParameters, w404436 → gridWeight,
  w614340 → gridCoordinateWeight, w185648 → originalAtom, w437526 → LowerBoundInput,
  w132213 → massLowerBound
open w357961.w919496 renaming rel → relativeLength, w668624 → relative_triangle,
  w473026 → relative_mono_left
open w357961.w560388.w779380.w420888 renaming v121055 → gridRange, w020777 → gridRange_mono
open w357961.v747052.Sub renaming w702029 → image_preimage, w884235 → preimage, v945542 → imageOf
open w439130.w873140.w128386 renaming v452872 → liftedAtom
open w357961.w560388.w779380.w403251 renaming w748904 → dualWeight_one

-- Project 11 · P.M68730 · lines 11–30
-- Intersecting the image with C is bounded by taking the preimage of C
-- first. The restricted map has the same kernel on both terms of the difference.
section Images
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

private theorem image_inf_le_image_preimage (f : M.tov747052.w775052) (B C : M.Sub Unit) :
    imageOf f B ⊓ C ≤ imageOf f (B ⊓ preimage f C) := by
  rintro y ⟨⟨x, hx, rfl⟩, hy⟩
  exact ⟨x, ⟨hx, hy⟩, rfl⟩

private theorem length_sub_preimage_le_relative (f : M.tov747052.w775052) (B C : M.Sub Unit) :
    lengthOf B - lengthOf (B ⊓ preimage f C) ≤ relativeLength (imageOf f B) C := by
  have hSameKernel : B ⊓ preimage f C ⊓ preimage f ⊥ = B ⊓ preimage f ⊥ := by
    rw [inf_assoc, inf_eq_right.2 ((image_preimage f).monotone_u bot_le)]
  have hB := length_eq_image_add_kernel f B
  have hU := length_eq_image_add_kernel f (B ⊓ preimage f C)
  have hInfLength := length_strictMono.monotone (image_inf_le_image_preimage f B C)
  rw [hSameKernel] at hU
  rw [relativeLength, val_eq_length, val_eq_length]
  linarith

end Images

-- Project 11 · P.M68730 · lines 32–105
-- Use the whole box as the source of the translation. Its intersection
-- with the preimage of C is exactly the part to be bounded from above.
theorem lowerRelativeBound : LowerBoundInput := by
  intro scale _ len weight res threshold word kernel vanish p _ ι _ _ dep n a e σ S z T x K hT hx hK hConstraint
  set P := boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ
  obtain ⟨hΔ, hN, heN, hScale, -⟩ := scale _ n a e σ P S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (WittCoordIdx dep) := by exact_mod_cast S.sizes.blocks
  have he := S.sizes.w938749
  have hNpos : 0 < P.N := by linarith
  have hσ : 0 < σ := by linarith
  have hSlack : 3 * (Fintype.card (WittCoordIdx dep) : ℝ) ≤ 2 * Fintype.card (WittCoordIdx dep) * P.Δ := by nlinarith
  have hSmall : e * P.N ≤ P.N / 4 := by nlinarith
  set Z := S.Z
  set H : Set (WittCoordIdx dep → ℕ) :=
    {t | ∀ β, P.Δ + 3 ≤ gridCoordinateWeight p t β ∧ gridCoordinateWeight p t β < 2 * P.Δ + 3}
  set f := Z.ϱ (S.E z)
  set C := K.eval (liftedAtom Z)
  set U := gridRange Z.G H ⊓ preimage f C
  have hsum : ∀ t ∈ H, ∑ β, gridCoordinateWeight p t β ≤ Fintype.card (WittCoordIdx dep) * (2 * P.Δ + 3) :=
      fun t ht => by
    have := Finset.sum_le_card_nsmul Finset.univ (gridCoordinateWeight p t) (2 * P.Δ + 3)
      fun β _ => (ht β).2.le
    rwa [Finset.card_univ, nsmul_eq_mul] at this
  obtain ⟨ρ⟩ := res p ι dep Z.tow404550 ⌈P.N⌉₊
  have hLowWeight : U ≤ gridRange Z.G {t | gridWeight p 1 t ≤ 2 * e * P.N} :=
    inf_le_left.trans (gridRange_mono Z.G fun t ht _ => by
      have := hsum t ht
      simp only [Set.mem_ofPred_eq, gridWeight, Pi.one_apply, one_mul]
      linarith)
  -- The polynomial constraint kills the low-weight projections on U.
  -- The shortness estimate compares U with the kernel inside H.
  have hVanish := vanish p ι dep n a e σ S ρ z K U hK hConstraint hLowWeight ((image_preimage f _ _).2 inf_le_right)
  have hShort := ρ.short H U (fun t ht β => by
      have := Nat.le_ceil P.N
      linarith [(ht β).2]) inf_le_left fun t ht => hVanish _ (by
      rw [dualWeight_one]
      have := hsum t ht
      change ∑ β, gridCoordinateWeight p t β < _
      linarith)
  have hSurviving : massLowerBound dep n a e - 3 / 2 * (Fintype.card (WittCoordIdx dep) : ℝ) / σ ≤
      lengthOf (gridRange Z.G H) - lengthOf (gridRange Z.G H ⊓ Z.kernel ⌈P.N⌉₊) := kernel p ι dep n a e σ S
  -- The assumption x ≥ e puts the entire translated box below the
  -- lifted threshold, using the coordinate margin of 6.
  have hImageLift : imageOf f (gridRange Z.G H) ≤ Z.L.lift (originalAtom S.X.tow207321 P (.t z T x)) := by
    refine le_trans ?_ (threshold p ι dep n a e σ S z T x hT).1
    refine le_sup_of_le_left (w904066.w316784 f (gridRange_mono Z.G fun t ht _ => ?_))
    have hcard : ((coordinatesOver dep T).card : ℝ) ≤ Fintype.card (WittCoordIdx dep) := by
      exact_mod_cast Finset.card_le_univ _
    have hle := Finset.sum_le_card_nsmul (coordinatesOver dep T)
      (fun β => gridCoordinateWeight p t β - P.Δ + 6) (P.Δ + 9) fun β _ => by linarith [(ht β).2]
    rw [nsmul_eq_mul] at hle
    have hThreshold : e * P.N ≤ x * P.N := mul_le_mul_of_nonneg_right hx hNpos.le
    have : ((coordinatesOver dep T).card : ℝ) * (P.Δ + 9) ≤
        Fintype.card (WittCoordIdx dep) * (P.Δ + 9) := mul_le_mul_of_nonneg_right hcard (by linarith)
    change ∑ β ∈ coordinatesOver dep T, (gridCoordinateWeight p t β - P.Δ + 6) ≤ x * P.N
    nlinarith
  obtain ⟨hK0, hTailOuter, -⟩ := weight p ι dep n a e σ S
  obtain ⟨⟨hTailWord, hKM⟩, -, hWord⟩ := word p ι dep n a e σ S K hK
  have hTargetOuter : originalAtom S.X.tow207321 P (.t z T x) ≤ S.X.M P := sup_le inf_le_left hTailOuter
  have hlift := (len p (WittCoordIdx dep) _ S.Ω Z.N _ _ _ S.X.tow207321 P Z.G _ Z.L _ _ hTargetOuter).1
    (hK0.trans le_sup_right) (hK0.trans hTailWord) hKM
  have hrel : lengthOf (gridRange Z.G H) - lengthOf U ≤ relativeLength (imageOf f (gridRange Z.G H)) C :=
    length_sub_preimage_le_relative f (gridRange Z.G H) C
  -- Pay one word error per leaf and a single additional allowance
  -- for the box error together with the lift tolerance.
  have hWordLoss : relativeLength (Z.L.lift (K.eval (originalAtom S.X.tow207321 P))) C ≤
      (leafCount K : ℝ) * (5 * (Fintype.card (WittCoordIdx dep) : ℝ) / σ) := hWord
  have hmono := relative_mono_left hImageLift C
  have hTriangle := relative_triangle (Z.L.lift (originalAtom S.X.tow207321 P (.t z T x)))
    (Z.L.lift (K.eval (originalAtom S.X.tow207321 P))) C
  have habs : -(1 / (4 * σ)) ≤
      relativeLength (originalAtom S.X.tow207321 P (.t z T x)) (K.eval (originalAtom S.X.tow207321 P)) -
      relativeLength (Z.L.lift (originalAtom S.X.tow207321 P (.t z T x)))
        (Z.L.lift (K.eval (originalAtom S.X.tow207321 P))) :=
    (abs_le.1 hlift.1).1
  have hBoxLoss : 3 / 2 * (Fintype.card (WittCoordIdx dep) : ℝ) / σ + 1 / (4 * σ) ≤
      5 * Fintype.card (WittCoordIdx dep) / σ := by
    rw [div_add_div _ _ hσ.ne' (by positivity), div_le_div_iff₀ (by positivity) hσ]
    nlinarith
  have hsplit : ((leafCount K : ℝ) + 1) * (5 * (Fintype.card (WittCoordIdx dep) : ℝ) / σ) =
      (leafCount K : ℝ) * (5 * Fintype.card (WittCoordIdx dep) / σ) + 5 * Fintype.card (WittCoordIdx dep) / σ := by ring
  linarith

end RationalAbcReading.Original
