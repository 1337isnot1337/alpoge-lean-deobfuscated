import P.M57609

/-!
# Length surviving all coordinate shifts

A shift in a fresh coordinate carries the current box into the next one.
Iterating the one-coordinate kernel bound along a list without repetitions
costs at most one error per coordinate. The lower bound for the inner box
then leaves a positive main term, up to the explicit scale error.

Reading edition of project 11, P.M43350.
-/

open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open MeasureTheory
open w357961 w357961.w322504 w357961.v747052
open w357961 renaming w322504 → ValuedSpace
open w357961.w322504 renaming w553964 → lengthOf, w168669 → length_mono, w629957 → length_bottom,
  w193360 → length_eq_image_add_kernel
open w357961.w560388.w779380 renaming
  w207321 → GeometricPoint, w733344 → gaussianPairs, w957165 → level
open w357961.w560388.w846893 renaming v973332 → WittCoordIdx
open w439130.w873140 renaming v394629 → boxParameters, w614340 → gridCoordinateWeight,
  w939290 → BoxKernelInput, w404550 → Grid, w132213 → massLowerBound
open w357961.w560388.w779380.w478944 renaming w178482 → outerRegion, w682062 → truncatedStrip,
  w880542 → measurable_y, w352401 → measurable_outerRegion, w041753 → measurable_truncatedStrip
open w357961.w560388.w779380.w207321 renaming v436134 → discardedCell
open w357961.w560388.w779380.w420888 renaming v121055 → gridRange, w020777 → gridRange_mono
open w357961.w420018 renaming w391559 → cell_inter, w476128 → cell_empty, w950659 → cell_value
open w357961.v747052.Sub renaming v945542 → imageOf,
  w702029 → image_preimage, w884235 → preimage,
  w135733 → image_mul, w316784 → image_mono, w830938 → image_one

-- Project 11 · P.M43350 · lines 11–42
-- Track the kernel and the image together. The tail of the product acts
-- first, so the head is applied to a box already shifted by the tail.
section Chain
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {κ : Type} [DecidableEq κ]

private theorem kernel_and_image_of_product (V : Finset κ → M.Sub Unit) (f : κ → M.tov747052.w775052) (c : ℝ)
    (short : ∀ I β, β ∉ I → lengthOf (V I ⊓ preimage (f β) ⊥) ≤ c)
    (advance : ∀ I β, β ∉ I → imageOf (f β) (V I) ≤ V (insert β I)) :
    ∀ l : List κ, l.Nodup → ∀ I, (∀ β ∈ l, β ∉ I) →
      lengthOf (V I ⊓ preimage (l.map f).prod ⊥) ≤ l.length * c ∧
        imageOf (l.map f).prod (V I) ≤ V (I ∪ l.toFinset)
  | [], _, I, _ => by
    have bot : preimage (1 : M.tov747052.w775052) (⊥ : M.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((image_one _).ge.trans ((image_preimage _).l_u_le _))
    simp [bot, length_bottom, image_one]
  | β :: l, hl, I, hI => by
    obtain ⟨hFresh, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨ih₁, ih₂⟩ :=
      kernel_and_image_of_product V f c short advance l hl I fun β' h => hI β' (List.mem_cons_of_mem _ h)
    have hβ : β ∉ I ∪ l.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hI β List.mem_cons_self, hFresh⟩
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [length_eq_image_add_kernel (l.map f).prod, List.length_cons, Nat.cast_succ, add_one_mul, add_comm _ c]
      refine add_le_add ((length_mono (le_inf ?_ ?_)).trans (short _ β hβ))
        ((length_mono (inf_le_inf_right _ inf_le_left)).trans ih₁)
      · exact (image_mono _ inf_le_left).trans ih₂
      · refine (image_preimage _).le_u ?_
        rw [← image_mul]
        exact (image_preimage _).l_le inf_le_right
    · rw [image_mul, List.toFinset_cons, Finset.union_insert]
      exact (image_mono _ ih₂).trans (advance _ β hβ)
end Chain

-- Project 11 · P.M43350 · lines 44–81
-- Moving β by h adds β to I, leaving all other weight intervals unchanged.
section Shift
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem shift_pow_project_smul (Z : Grid p dep) (β : WittCoordIdx dep) (k : ℕ) (t : WittCoordIdx dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + k • Pi.single β 1) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.w727026, ← mul_assoc, ih, mul_assoc, succ_nsmul, add_assoc,
      add_comm (Pi.single β 1)]

private theorem image_shifted_box_le_insert (Z : Grid p dep) (h : ℕ) (lo hi : ℝ)
    (I : Finset (WittCoordIdx dep)) (β : WittCoordIdx dep) (hβ : β ∉ I) :
    imageOf (Z.ν β ^ (p ^ β.1.2 * h)) (gridRange Z.G {t | ∀ β',
        gridCoordinateWeight p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi}) ≤
      gridRange Z.G {t | ∀ β',
        gridCoordinateWeight p t β' - (if β' ∈ insert β I then (h : ℝ) else 0) ∈ Set.Ico lo hi} := by
  refine (Z.G.w651474 (φ := fun t => t + (p ^ β.1.2 * h) • Pi.single β 1)
    (fun t => ?_) _).trans (gridRange_mono Z.G ?_)
  · rw [shift_pow_project_smul, mul_assoc, shift_pow_project_smul, ← mul_assoc, Z.G.idem]
  · rintro _ ⟨t, ht, rfl⟩ - β'
    have hp : ((p : ℝ) ^ β.1.2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rcases eq_or_ne β' β with rfl | hne
    · have e : gridCoordinateWeight p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' = gridCoordinateWeight p t β' + h := by
        simp only [gridCoordinateWeight, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        push_cast
        field_simp
      have h₀ : gridCoordinateWeight p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi := ht β'
      simp only [hβ, ↓reduceIte, sub_zero] at h₀
      change gridCoordinateWeight p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' - _ ∈ _
      simpa only [e, Finset.mem_insert_self, ↓reduceIte, add_sub_cancel_right] using h₀
    · have e : gridCoordinateWeight p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' = gridCoordinateWeight p t β' := by
        simp [gridCoordinateWeight, Pi.single_eq_of_ne hne]
      change gridCoordinateWeight p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' - _ ∈ _
      simp only [e, Finset.mem_insert, hne, false_or]
      exact ht β'
end Shift

-- Project 11 · P.M43350 · lines 83–156
-- Use the inner box to bound the starting length below by v. In the loss
-- from all coordinates, the exponential factor absorbs at most half of v.
theorem boxKernelLowerBound : BoxKernelInput := by
  intro _ box block p _ ι _ _ dep n a e σ S
  set P := boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ
  obtain ⟨v, hMain, hInner, hWide, htail⟩ := box ι dep n a e σ P (fun l => (S.depth l).2) S.sizes rfl
  have hv₀ : 0 ≤ v := by
    refine le_trans ?_ hMain
    have : 0 ≤ massLowerBound dep n a e := by
      unfold massLowerBound
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) zero_le_two
    linarith
  set E := (truncatedStrip P) ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}
  have hE : MeasurableSet E := by
    have := measurable_y P (B := WittCoordIdx dep)
    refine (measurable_truncatedStrip P).inter ?_
    measurability
  have mass_le_lift : (gaussianPairs (level dep) (σ ^ 2)).real E ≤ lengthOf (S.Z.L.lift (S.X.C.cell E)) := by
    have inner_inter_outer : E ∩ (outerRegion P) = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have inner_inter_discarded : E ∩ ((outerRegion P) \ (truncatedStrip P)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell : lengthOf (S.X.C.cell E) = (gaussianPairs (level dep) (σ ^ 2)).real E := by
      rw [← S.X.law]
      exact cell_value S.X.C E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [GeometricPoint.M, discardedCell, ← cell_inter S.X.C _ _ hE (measurable_outerRegion P),
      ← cell_inter S.X.C _ _ hE ((measurable_outerRegion P).diff (measurable_truncatedStrip P)),
      inner_inter_outer, inner_inter_discarded,
      cell_empty S.X.C, length_bottom, sub_zero, cell] at len
    linarith
  have hBoxLength : v ≤ lengthOf (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) := by
    refine hInner.trans (mass_le_lift.trans (length_mono ((S.Z.L.lift_le _ hE).trans (gridRange_mono S.Z.G ?_))))
    rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩ - β
    have hNear := abs_le.1 (hd β)
    have hInterval := hω β
    constructor <;> linarith
  -- V I is the box after the coordinates in I have already shifted.
  let V : Finset (WittCoordIdx dep) → S.Z.N.Sub Unit := fun I => gridRange S.Z.G {t | ∀ β',
    gridCoordinateWeight p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  let c := Real.exp (-(a - 1) ^ 2 / 4) * (3 * v) +
    (gaussianPairs (level dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
  have short : ∀ I β, β ∉ I →
      lengthOf (V I ⊓ preimage (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤ c :=
    fun I β hβ => (block p ι dep n a e σ S I β hβ).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hWide I) (Real.exp_pos _).le) le_rfl) le_rfl)
  have chain := (kernel_and_image_of_product V (fun β => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) c short
    (fun I β hβ => image_shifted_box_le_insert S.Z.tow404550 _ _ _ I β hβ) _
    (Finset.nodup_toList Finset.univ) ∅ (by simp)).1
  have hKernel : lengthOf (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      Fintype.card (WittCoordIdx dep) * c := by
    have hInitial : S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ≤ V ∅ := by
      refine gridRange_mono S.Z.G fun t ht _ β' => ?_
      simpa using ht β'
    refine (length_mono (inf_le_inf_right _ hInitial)).trans (chain.trans_eq ?_)
    rw [Finset.length_toList, Finset.card_univ]
  -- There are b coordinates. Their exponential losses sum to at most v/2.
  have hx : Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (WittCoordIdx dep)) ≤ 1 := by
    calc Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (WittCoordIdx dep))
        ≤ Real.exp (-(a - 1) ^ 2 / 4) * Real.exp ((a - 1) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left S.sizes.tail.2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hb : (0 : ℝ) ≤ Fintype.card (WittCoordIdx dep) := Nat.cast_nonneg _
  have h₁ : (Fintype.card (WittCoordIdx dep) : ℝ) * (Real.exp (-(a - 1) ^ 2 / 4) * (3 * v)) ≤ v / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂ : (Fintype.card (WittCoordIdx dep) : ℝ) *
      (gaussianPairs (level dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (WittCoordIdx dep) * (1 / σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃ : (Fintype.card (WittCoordIdx dep) : ℝ) * c ≤
      v / 2 + 3 / 2 * (Fintype.card (WittCoordIdx dep) : ℝ) / σ := by
    have e₁ : (Fintype.card (WittCoordIdx dep) : ℝ) * (1 / σ) = Fintype.card (WittCoordIdx dep) / σ := by ring
    have e₂ : (Fintype.card (WittCoordIdx dep) : ℝ) * (1 / (2 * σ)) = Fintype.card (WittCoordIdx dep) / σ / 2 := by
      ring
    have e₃ : 3 / 2 * (Fintype.card (WittCoordIdx dep) : ℝ) / σ =
        3 / 2 * (Fintype.card (WittCoordIdx dep) / σ) := by ring
    simp only [c, mul_add]
    linarith
  linarith

end RationalAbcReading.Original
