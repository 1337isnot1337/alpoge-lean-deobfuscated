import P.M57609
import P.M50951
import P.M50206

/-!
# Loss from one coordinate of a shifted box

Inside a box H, restrict to vectors killed by the h-th power of the shift g.
Evaluation of a polynomial f with f(0) = 1, followed by projection back onto H,
preserves the length of this kernel. A Gaussian estimate bounds the projected
image. The part missed by the lift costs one tail and two length tolerances.

Reading edition of project 11, P.M28370.
-/

open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open MeasureTheory
open w357961 w357961.w322504 w357961.v747052
open w357961 renaming w322504 → ValuedSpace, w694147 → ValuedLattice
open w357961.w322504 renaming w553964 → lengthOf, w168669 → length_mono, w629957 → length_bottom,
  w863387 → length_sup_add_inf, w193360 → length_eq_image_add_kernel, w847496 → length_nonneg,
  w230914 → val_eq_length
open w357961.w560388.w779380 renaming
  w478944 → BoxParameters, v080436 → PairSample, w733344 → gaussianPairs,
  w340883 → pairSum, w957165 → level, w420888 → Grading
open w357961.w560388.w846893 renaming v973332 → WittCoordIdx
open w439130.w873140 renaming v394629 → boxParameters, w614340 → gridCoordinateWeight,
  w026672 → CoordinateKernelInput, w404550 → Grid
open w357961.w919496 renaming w472769 → val_mono, w181751 → inf_growth_le,
  w391512 → val_sup_add_inf
open w357961.w560388.w779380.w478944 renaming w178482 → outerRegion, w207015 → strip,
  w682062 → truncatedStrip, w880542 → measurable_y, w352401 → measurable_outerRegion,
  w041753 → measurable_truncatedStrip, w450023 → measurable_strip
open w357961.w560388.w779380.w207321 renaming v436134 → discardedCell
open w357961.w560388.w779380.w420888 renaming v121055 → gridRange, w020777 → gridRange_mono,
  v796781 → gridRange_le, v897839 → Graded, v838377 → gridRange_inter, v780494 → project,
  v538152 → gridRange_empty
open w357961.w420018 renaming w872841 → cell_mono, w816944 → cell_union, w950659 → cell_value,
  w966704 → cell_complement
open w357961.v747052.Sub renaming w702029 → image_preimage, w884235 → preimage, v945542 → imageOf,
  w100211 → mem_preimage, w962122 → image_sum_le, w245241 → image_smul_le, w135733 → image_mul,
  w316784 → image_mono, w257148 → image_bot, w830938 → image_one, w661116 → image_zero,
  w457725 → image_le_iff, w275936 → mem_range_idempotent, w588601 → image_add_le,
  v860310 → mem_bottom
open w439130.w873140.v272186 renaming w895121 → lift_restrict

-- Project 11 · P.M28370 · lines 13–28
-- When Y splits across complementary cells and E lies on one side,
-- intersecting with E discards the other side. Only T can add length.
private theorem length_inf_le_of_split {L : Type*} [ValuedLattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hCover : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' :=
      sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := val_mono (inf_le_inf_left E hCover)
  have h₂ := inf_growth_le E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := val_sup_add_inf (Y ⊔ V') T
  have h₄ := ValuedLattice.w919790 ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    val_mono (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

-- Project 11 · P.M28370 · lines 30–33
-- A finite family of measurable constraints defines a measurable box.
private theorem measurableSet_forall_coordinates {B Ω : Type} [Finite B] [MeasurableSpace Ω] {q : B → Ω → Prop}
    (h : ∀ β, MeasurableSet {ω | q β ω}) : MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

-- Project 11 · P.M28370 · lines 35–59
-- Higher powers vanish on A. To control f(g) on A, it is therefore
-- enough to control the first n powers. Stability under g also passes to f(g).
section PolynomialAction
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

private theorem image_aeval_le_of_killed {g : M.tov747052.w775052} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ preimage (g ^ n) ⊥) (h : ∀ i ≤ n, imageOf (g ^ i) A ≤ B) :
    imageOf (Polynomial.aeval g f) A ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine image_sum_le fun i _ => (image_smul_le _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, image_mul]
    exact ((image_mono _ ((image_preimage _).l_le hA)).trans (image_bot _).le).trans bot_le

private theorem image_aeval_le_of_stable {g : M.tov747052.w775052} (f : Polynomial K) {A : M.Sub Unit}
    (hA : imageOf g A ≤ A) : imageOf (Polynomial.aeval g f) A ≤ A := by
  have pow : ∀ i : ℕ, imageOf (g ^ i) A ≤ A := by
    intro i
    induction i with
    | zero => rw [pow_zero, image_one]
    | succ i ih =>
      rw [pow_succ, image_mul]
      exact (image_mono _ hA).trans ih
  rw [Polynomial.aeval_eq_sum_range]
  exact image_sum_le fun i _ => (image_smul_le _ _ _).trans (pow i)

-- Project 11 · P.M28370 · lines 61–69
-- A graded subspace is stable under a sum of coordinate projections.
private theorem image_project_le_of_graded {ι : Type} {G : Grading M ι} {S : M.Sub Unit} (hS : Graded G S)
    (s : Set ι) : imageOf (project G s) S ≤ S := by
  classical
  unfold project Finsupp.sum
  refine image_sum_le fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (image_zero S).trans_le bot_le
-- Project 11 · P.M28370 · lines 70–113
-- The part B killed by projection after f(g) lands in U under f(g).
-- Bézout for f and X^h puts B itself in U. Since B also lies in H, it vanishes.
private theorem length_project_aeval_eq {ι : Type} {G : Grading M ι} {H U : Set ι} (hdisj : Disjoint H U)
    {g : M.tov747052.w775052} (hU : imageOf g (gridRange G U) ≤ gridRange G U)
    (hUnionStable : imageOf g (gridRange G (H ∪ U)) ≤ gridRange G (H ∪ U))
    {f : Polynomial K} (hf : f.coeff 0 = 1) {h : ℕ} {A : M.Sub Unit} (hInBox : A ≤ gridRange G H)
    (hA : A ≤ preimage (g ^ h) ⊥) :
    lengthOf A = lengthOf (imageOf (project G H) (imageOf (Polynomial.aeval g f) A)) := by
  set F := Polynomial.aeval g f with hF
  have project_idem : ∀ s, project G s * project G s = project G s := fun s => by rw [G.w051792, Set.inter_self]
  set B := A ⊓ preimage (project G H * F) ⊥ with hB
  have hImageOverflow : imageOf F B ≤ gridRange G U := by
    rw [image_le_iff]
    intro x hx
    have h₁ := image_aeval_le_of_stable f hUnionStable
      ⟨x, (inf_le_left.trans (hInBox.trans (gridRange_mono G fun t ht _ => Or.inl ht))) hx, rfl⟩
    have h₂ : (project G H).1 (F.1 (x ())) = 0 := congrFun (mem_bottom.1 (mem_preimage.1 hx.2)) ()
    change _ ∈ (imageOf (project G (H ∪ U)) ⊤).1 at h₁
    change _ ∈ (imageOf (project G U) ⊤).1
    rw [mem_range_idempotent (project_idem _)] at h₁ ⊢
    rintro ⟨⟩
    have h₃ := h₁ ()
    rw [G.w513361 hdisj] at h₃
    change (project G H).1 (F.1 (x ())) + (project G U).1 (F.1 (x ())) = F.1 (x ()) at h₃
    rw [h₂, zero_add] at h₃
    exact h₃
  have hCoprime : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have e₀ := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at e₀
    linear_combination -e₀⟩
  obtain ⟨u, w, huw⟩ := hCoprime.pow_right (n := h)
  have one : Polynomial.aeval g u * F + Polynomial.aeval g w * g ^ h = 1 := by
    simpa [hF] using congrArg (Polynomial.aeval g) huw
  have hInOverflow : B ≤ gridRange G U := by
    refine (image_one B).ge.trans ?_
    rw [← one]
    refine (image_add_le _ _ _).trans (sup_le ?_ ?_) <;> rw [image_mul]
    · exact (image_mono _ hImageOverflow).trans (image_aeval_le_of_stable u hU)
    · exact (image_mono _ ((image_preimage _).l_le (inf_le_left.trans hA))).trans
        ((image_bot _).trans_le bot_le)
  have hB0 : B = ⊥ := by
    have h₁ := le_inf (inf_le_left.trans hInBox) hInOverflow
    rwa [← gridRange_inter G, hdisj.inter_eq, gridRange_empty G, le_bot_iff] at h₁
  have h₁ := length_eq_image_add_kernel (project G H * F) A
  rwa [← hB, hB0, length_bottom, add_zero, image_mul] at h₁
end PolynomialAction

-- Project 11 · P.M28370 · lines 115–148
-- A power of the β-shift translates grid weights by i at β and by zero elsewhere.
section CoordinateShift
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem coordinateWeight_add_single (t : WittCoordIdx dep → ℕ) (β β' : WittCoordIdx dep) (i : ℕ) :
    gridCoordinateWeight p (t + Pi.single β (p ^ β.1.2 * i)) β' =
      gridCoordinateWeight p t β' + if β' = β then (i : ℝ) else 0 := by
  unfold gridCoordinateWeight
  rcases eq_or_ne β' β with rfl | h
  · have hp : (p : ℝ) ^ β'.1.2 ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
    push_cast
    field_simp
  · simp [h]

private theorem shift_pow_project_single (Z : Grid p dep) (β : WittCoordIdx dep) (k : ℕ) (t : WittCoordIdx dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + Pi.single β k) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.w727026, ← mul_assoc, ih, mul_assoc, ← pow_succ, add_assoc,
      ← Pi.single_add, add_comm 1 k]

private theorem image_gridRange_le_of_coordinate_shift (Z : Grid p dep) (β : WittCoordIdx dep) (i : ℕ)
    {H H' : Set (WittCoordIdx dep → ℕ)} (h : ∀ t ∈ H, ∀ t' : WittCoordIdx dep → ℕ,
      (∀ β', gridCoordinateWeight p t' β' = gridCoordinateWeight p t β' + if β' = β then (i : ℝ) else 0) → t' ∈ H') :
    imageOf ((Z.ν β ^ p ^ β.1.2) ^ i) (gridRange Z.G H) ≤ gridRange Z.G H' := by
  rw [← pow_mul]
  refine (Z.G.w651474 (φ := (· + Pi.single β (p ^ β.1.2 * i))) (fun t => ?_) H).trans
    (gridRange_mono Z.G ?_)
  · conv_lhs => rw [← Z.G.idem t, ← mul_assoc, shift_pow_project_single]
  · rintro _ ⟨t, ht, rfl⟩ -
    exact h t ht _ (coordinateWeight_add_single t β · i)
end CoordinateShift

-- Project 11 · P.M28370 · lines 150–363
-- The interval for β starts at Δ + 3. Split its upward closure into the
-- original box H and the overflow U, then apply the projection argument.
theorem coordinateKernelBound : CoordinateKernelInput := by
  intro scale len p _ ι _ _ dep n a e σ S I β hβ
  set b := Fintype.card (WittCoordIdx dep)
  set P := boxParameters b n a e σ
  obtain ⟨hDelta, hN, -, hSigma, -, -, -, -⟩ := scale b n a e σ P S.sizes rfl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast S.sizes.blocks
  have ha : 3 ≤ a := S.sizes.tail.1
  have hA : P.A = n * a * σ := rfl
  set h := ⌈P.N⌉₊
  have hhN : (h : ℝ) < P.N + 1 := Nat.ceil_lt_add_one (by linarith)
  have hhNonneg : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hσ : 0 < σ := by linarith
  have hn : (β.1.2 : ℝ) + 1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega : β.1.2 + 1 ≤ n)
  have hn1 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) β.1.2]
  set q := p ^ β.1.2
  obtain ⟨f, hfOne, hf⟩ := S.Z.last β
  set g := S.Z.ν β ^ q with hg
  set F := Polynomial.aeval g f
  set H : Set (WittCoordIdx dep → ℕ) := {t | ∀ β', gridCoordinateWeight p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  set U : Set (WittCoordIdx dep → ℕ) := {t | (∀ β' ≠ β, gridCoordinateWeight p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)) ∧ 2 * P.Δ + 3 ≤ gridCoordinateWeight p t β}
  have hBetaWeight : ∀ t ∈ H, gridCoordinateWeight p t β ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3) := fun t ht => by
    simpa [hβ] using ht β
  have hdisj : Disjoint H U :=
    Set.disjoint_left.2 fun t ht hu => by linarith [(hBetaWeight t ht).2, hu.2]
  set V := gridRange S.Z.G H ⊓ preimage (S.Z.ν β ^ (q * h)) ⊥
  have hKilled : V ≤ preimage (g ^ h) ⊥ := by rw [hg, ← pow_mul]; exact inf_le_right
  have hSupported : V ≤ gridRange S.Z.G H := inf_le_left
  have hOverflowStable : imageOf g (gridRange S.Z.G U) ≤ gridRange S.Z.G U := by
    have := image_gridRange_le_of_coordinate_shift S.Z.tow404550 β 1 (H := U) (H' := U) fun t ht t' ht' => by
      refine ⟨fun β' hne => ?_, ?_⟩
      · simp only [ht' β', hne, ↓reduceIte, add_zero]
        exact ht.1 β' hne
      · simp only [ht' β, ↓reduceIte, Nat.cast_one]
        linarith [ht.2]
    rwa [pow_one] at this
  have hUnionStable : imageOf g (gridRange S.Z.G (H ∪ U)) ≤ gridRange S.Z.G (H ∪ U) := by
    have := image_gridRange_le_of_coordinate_shift S.Z.tow404550 β 1 (H := H ∪ U) (H' := H ∪ U) fun t ht t' ht' => by
      have other : ∀ β' ≠ β, gridCoordinateWeight p t' β' = gridCoordinateWeight p t β' := fun β' hne => by
        simp only [ht' β', hne, ↓reduceIte, add_zero]
      have top : gridCoordinateWeight p t' β = gridCoordinateWeight p t β + 1 := by
        simp only [ht' β, ↓reduceIte, Nat.cast_one]
      rcases ht with ht | ht
      · by_cases hlt : gridCoordinateWeight p t' β < 2 * P.Δ + 3
        · refine Or.inl fun β' => ?_
          rcases eq_or_ne β' β with rfl | hne
          · simp only [hβ, ↓reduceIte, sub_zero]
            exact ⟨by linarith [(hBetaWeight t ht).1], hlt⟩
          · rw [other β' hne]
            exact ht β'
        · exact Or.inr ⟨fun β' hne => (other β' hne).symm ▸ ht β', not_lt.1 hlt⟩
      · exact Or.inr ⟨fun β' hne => (other β' hne).symm ▸ ht.1 β' hne, by linarith [ht.2]⟩
    rwa [pow_one] at this
  have step₁ : lengthOf V = lengthOf (imageOf (project S.Z.G H) (imageOf F V)) :=
    length_project_aeval_eq hdisj hOverflowStable hUnionStable hfOne hSupported hKilled
  -- At the two cuts a₀ and a′, the image belongs to both the lifted
  -- coordinate condition and the translated cell from the last grid axiom.
  set a' := P.A - P.Δ - 9 with ha'
  set a₀ := P.A - P.Δ - h - 6 with ha₀
  set shiftedCell := S.X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 a'
  set Ξ := S.X.Ξ β (a₀ + a')
  set E := (truncatedStrip P) ∩ {ω : PairSample (WittCoordIdx dep) | a₀ ≤ (ω β).1}
  set wideBox := truncatedStrip P ∩ {ω : PairSample (WittCoordIdx dep) | ∀ β',
    P.y ω β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Icc P.Δ (2 * P.Δ + 6)}
  set T := {ω : PairSample (WittCoordIdx dep) | ∃ β', P.R ≤ (ω β').2} with hT
  have mTrunc : MeasurableSet ((truncatedStrip P) : Set (PairSample (WittCoordIdx dep))) := measurable_truncatedStrip P
  have mOuter : MeasurableSet ((outerRegion P) : Set (PairSample (WittCoordIdx dep))) := measurable_outerRegion P
  have mStrip : MeasurableSet ((strip P) : Set (PairSample (WittCoordIdx dep))) := measurable_strip P
  have mCut : MeasurableSet {ω : PairSample (WittCoordIdx dep) | a₀ ≤ (ω β).1} :=
    measurableSet_le measurable_const (by fun_prop)
  have mE : MeasurableSet E := mTrunc.inter mCut
  have my := measurable_y P (B := WittCoordIdx dep)
  have myCoord : ∀ β', Measurable fun ω : PairSample (WittCoordIdx dep) => P.y ω β' :=
    fun β' => (measurable_pi_apply β').comp my
  have mWide : MeasurableSet wideBox :=
    mTrunc.inter (measurableSet_forall_coordinates fun β' => (myCoord β').sub_const _ measurableSet_Icc)
  have mNear : ∀ τ : WittCoordIdx dep → ℝ,
      MeasurableSet ((truncatedStrip P) ∩ {ω : PairSample (WittCoordIdx dep) | ∀ β', |P.y ω β' - τ β'| ≤ 3}) :=
    fun τ => mTrunc.inter (measurableSet_forall_coordinates fun β' =>
      measurableSet_le (continuous_abs.measurable.comp ((myCoord β').sub_const _)) measurable_const)
  have mTail : MeasurableSet T := by
    rw [hT, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have truncSubset : (truncatedStrip P) ⊆ ((outerRegion P) : Set (PairSample (WittCoordIdx dep))) :=
    fun ω hω β' => ⟨(hω.1 β').1, (hω.2 β').1⟩
  have hCellE : S.X.C.cell E ≤ S.X.M P :=
    cell_mono S.X.C mE mOuter (LE.le.eventuallySubset (Set.inter_subset_left.trans truncSubset))
  set W := imageOf F V
  set liftedCut := S.Z.L.lift Ξ
  have hWY : W ≤ S.Z.L.lift shiftedCell := by
    refine (image_mono _ hSupported).trans (S.Z.G.w712659 fun t ht => hf t a' ?_)
    linarith [(hBetaWeight t ht).2]
  have hWE : W ≤ S.Z.L.lift (S.X.C.cell E) := by
    refine image_aeval_le_of_killed f hKilled fun i hi => ?_
    refine (image_mono _ hSupported).trans ((image_gridRange_le_of_coordinate_shift S.Z.tow404550 β i
      (H' := {t' | ∃ t ∈ H, ∀ β',
        gridCoordinateWeight p t' β' = gridCoordinateWeight p t β' + if β' = β then (i : ℝ) else 0})
      fun t ht t' ht' => ⟨t, ht, ht'⟩).trans (gridRange_le S.Z.G fun t' ht' => ?_))
    obtain ⟨t, ht, ht'⟩ := ht'
    refine (S.Z.L.le_lift t').trans (S.Z.L.mono (cell_mono S.X.C (mNear _) mE
      (LE.le.eventuallySubset fun ω hω => ⟨hω.1, ?_⟩)))
    have h₁ := (abs_le.1 (hω.2 β)).2
    simp only [ht' β, ↓reduceIte, BoxParameters.y] at h₁
    have h₂ := (hBetaWeight t ht).2
    have h₃ : (i : ℝ) ≤ h := by exact_mod_cast hi
    change a₀ ≤ (ω β).1
    linarith
  have discarded_le : discardedCell S.X.tow207321 P ≤ S.X.C.cell (strip P)ᶜ ⊔ S.X.C.cell T := by
    rw [← cell_union S.X.C _ _ mStrip.compl mTail]
    refine cell_mono S.X.C (mOuter.diff mTrunc) (mStrip.compl.union mTail)
      (LE.le.eventuallySubset fun ω hω => ?_)
    by_contra hOutside
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hT, Set.mem_ofPred_eq, not_exists,
      not_le] at hOutside
    exact hω.2 ⟨hOutside.1, fun β' => ⟨(hω.1 β').2, hOutside.2 β'⟩⟩
  have keep : shiftedCell = shiftedCell ⊓ S.X.C.cell (strip P) ⊔ shiftedCell ⊓ S.X.C.cell (strip P)ᶜ :=
    S.X.w402734 β a' {v | ∀ β', P.A ≤ v β' ∧ v β' < P.A + P.Δ} (measurableSet_forall_coordinates fun β' =>
      (measurableSet_le measurable_const (measurable_pi_apply β')).inter
        (measurableSet_lt (measurable_pi_apply β') measurable_const))
  set Q := S.X.C.cell E ⊓ (shiftedCell ⊓ S.X.M P ⊔ discardedCell S.X.tow207321 P)
  have hQ : Q ≤ S.X.M P := inf_le_left.trans hCellE
  have hLengthQ : lengthOf Q ≤ lengthOf (S.X.C.cell E ⊓ shiftedCell) + lengthOf (S.X.C.cell T) :=
    length_inf_le_of_split (cell_complement S.X.C mStrip) keep
      (cell_mono S.X.C mE mStrip (LE.le.eventuallySubset fun ω hω => hω.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left discarded_le)
  have hTailLength : lengthOf (S.X.C.cell T) = (gaussianPairs (level dep) (σ ^ 2)).real T := by
    rw [← val_eq_length, cell_value S.X.C T mTail, S.X.law]
  have hKept : S.X.C.cell E ⊓ shiftedCell ≤ Q ⊓ Ξ :=
    le_inf (le_inf inf_le_left (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans hCellE))))
      ((inf_le_inf_right _
        (cell_mono S.X.C mE mCut (LE.le.eventuallySubset Set.inter_subset_right))).trans
          (S.X.inf_le β a₀ a'))
  -- Outside the lifted cut, only the tail T and one length tolerance remain.
  have hTailLoss : lengthOf W - lengthOf (W ⊓ liftedCut) ≤
      (gaussianPairs (level dep) (σ ^ 2)).real T + 1 / (4 * σ) := by
    have hWQ : W ≤ S.Z.L.lift Q := by
      have h₁ := le_inf hWE hWY
      rwa [← lift_restrict S.Z.L shiftedCell, ← S.Z.L.lift_inf _ _ le_sup_right] at h₁
    have m₁ := length_sup_add_inf W liftedCut
    have m₂ := length_sup_add_inf (S.Z.L.lift Q) liftedCut
    have m₃ := length_mono (sup_le_sup_right hWQ liftedCut)
    have m₄ := length_mono (le_inf (S.Z.L.mono inf_le_left) (S.Z.L.mono inf_le_right) :
      S.Z.L.lift (Q ⊓ Ξ) ≤ S.Z.L.lift Q ⊓ liftedCut)
    have hLiftLoss := (len p (WittCoordIdx dep) (level dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.tow207321 P S.Z.G
      (gridCoordinateWeight p) S.Z.L Q (Q ⊓ Ξ) hQ).2 inf_le_left
    have hIntersection := length_mono hKept
    linarith
  -- Inside the cut, enlarge the grid box by 3 at both endpoints.
  -- The Gaussian tail estimate applies on this wider measurable box.
  have hGaussian : lengthOf (liftedCut ⊓ gridRange S.Z.G H) ≤
      Real.exp (-(a - 1) ^ 2 / 4) * (gaussianPairs (level dep) (σ ^ 2)).real wideBox + 1 / (4 * σ) := by
    have hBoxLift : gridRange S.Z.G H ≤ S.Z.L.lift (S.X.C.cell wideBox) := by
      refine gridRange_le S.Z.G fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono (cell_mono S.X.C
        (mNear _) mWide (LE.le.eventuallySubset fun ω hω => ⟨hω.1, fun β' => ?_⟩)))
      have h₁ := abs_le.1 (hω.2 β')
      have h₂ := ht β'
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have hDiscarded : discardedCell S.X.tow207321 P ≤ S.X.C.cell wideBoxᶜ :=
      cell_mono S.X.C (mOuter.diff mTrunc) mWide.compl (LE.le.eventuallySubset fun ω hω hOutside => hω.2 hOutside.1)
    set S₂ := S.X.C.cell wideBox ⊓ (Ξ ⊓ S.X.M P ⊔ discardedCell S.X.tow207321 P) with hS₂
    have h₁ : liftedCut ⊓ gridRange S.Z.G H ≤ S.Z.L.lift S₂ := by
      rw [hS₂, S.Z.L.lift_inf _ _ le_sup_right, lift_restrict S.Z.L]
      exact le_inf (inf_le_right.trans hBoxLift) inf_le_left
    have h₂ := (Set.mem_Icc.1 (S.Z.L.length S₂)).2
    have h₃ : lengthOf S₂ ≤ lengthOf (S.X.C.cell wideBox ⊓ Ξ) + lengthOf (⊥ : S.Ω.Sub Unit) :=
      length_inf_le_of_split (cell_complement S.X.C mWide) (S.X.w990904 β _ wideBox mWide) le_rfl
        (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
          (hDiscarded.trans (le_sup_right.trans le_sup_left)))
    rw [length_bottom, add_zero] at h₃
    have h₄ := S.X.tail β wideBox (a₀ + a') ((a - 1) * σ) mWide (mul_nonneg (by linarith) hσ.le)
      fun ω hω => by
      obtain ⟨hTrunc, hy⟩ := hω
      have hYBeta := hy β
      simp only [hβ, ↓reduceIte, sub_zero, BoxParameters.y, Set.mem_Icc] at hYBeta
      have hPair := (hTrunc.1 β).2
      simp only [pairSum] at hPair
      have hLevel : (level dep β : ℝ) = β.1.2 := rfl
      rw [hLevel]
      have hLevelNonneg : (0 : ℝ) ≤ β.1.2 := Nat.cast_nonneg _
      have hJ1 : (0 : ℝ) < β.1.2 + 1 := by linarith
      suffices (β.1.2 * (ω β).1 + (ω β).2) / (β.1.2 + 1) ≤ a₀ + a' - (a - 1) * σ - (ω β).1 by
        linarith
      rw [div_le_iff₀ hJ1]
      have hQ : 0 ≤ 2 * P.Δ + h + 15 + (a - 1) * σ := by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) hσ.le]
      have p₁ : 0 ≤ (n - (β.1.2 + 1)) * (2 * P.Δ + h + 15 + (a - 1) * σ) :=
        mul_nonneg (by linarith) hQ
      have p₂ : 0 ≤ (n - 1) * (σ - 2 * P.Δ - h - 15) := mul_nonneg (by linarith) (by linarith)
      have p₃ : 0 ≤ (2 * β.1.2 + 1) * (n * a * σ - (ω β).1) :=
        mul_nonneg (by linarith) (by linarith)
      have lin : (ω β).2 ≤ σ - 2 * P.Δ - h - 15 := by linarith
      rw [ha₀, ha', hA]
      linear_combination p₁ + p₂ + p₃ + lin
    rw [S.X.law] at h₄
    have hExponent : -((a - 1) * σ) ^ 2 / (4 * σ ^ 2) = -(a - 1) ^ 2 / 4 := by
      have := hσ.ne'
      field_simp
    rw [hExponent] at h₄
    have h₅ := length_mono h₁
    have h₆ := length_nonneg (S₂ ⊓ discardedCell S.X.tow207321 P)
    have h₇ := length_mono (inf_le_left : S₂ ⊓ S.X.M P ≤ S₂)
    have h₈ := length_mono (inf_comm (S.X.C.cell wideBox) Ξ ▸ le_rfl : S.X.C.cell wideBox ⊓ Ξ ≤ S.X.C.cell wideBox ⊓ Ξ)
    linarith
  have hη : 1 / (4 * σ) + 1 / (4 * σ) = 1 / (2 * σ) := by
    have := hσ.ne'
    field_simp
    ring
  -- Project both W and its intersection with the cut. Comparing kernels
  -- transfers the two estimates back to the length of V.
  have e₁ := length_eq_image_add_kernel (project S.Z.G H) W
  have e₂ := length_eq_image_add_kernel (project S.Z.G H) (W ⊓ liftedCut)
  have e₃ := length_mono (inf_le_inf_right (preimage (project S.Z.G H) ⊥) (inf_le_left : W ⊓ liftedCut ≤ W))
  have e₄ : imageOf (project S.Z.G H) (W ⊓ liftedCut) ≤ liftedCut ⊓ gridRange S.Z.G H :=
    le_inf ((image_mono _ inf_le_right).trans
      (image_project_le_of_graded (S.Z.L.w582376 _ (S.X.w990904 β _)) H)) (image_mono _ le_top)
  have e₅ := length_mono e₄
  have e₆ := length_nonneg (W ⊓ liftedCut ⊓ preimage (project S.Z.G H) ⊥)
  rw [step₁]
  linarith

end RationalAbcReading.Original
