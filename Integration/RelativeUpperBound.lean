import P.M57609

/-!
# From common vanishing to an upper bound on relative length

Decompose the translated polynomial using the span estimate. The terms of
bounded weight land in the relaxed join, and the high-weight remainder
lands in the lifted tail. Comparing lengths before and after lifting gives
an error of at most 5b/σ, independent of the length of the list.

Reading edition of project 11, P.M76110.
-/

open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open w357961 w357961.w322504 w357961.v747052
open w357961.w560388.w779380.w207321 renaming v129527 → tailCell
open w357961 renaming w322504 → ValuedSpace
open w357961.w560388.w779380 renaming w646443 → ResidueField, w957165 → level,
  v834982 → coordinatesOver, w420888 → Grading
open w357961.w560388.w846893 renaming v973332 → WittCoordIdx, w935783 → dualWeight,
  w502878 → indicatorWeight, v129527 → WittPolynomial, w582451 → dualWeightAtMost,
  w807993 → dualWeightAtLeast
open w439130.w873140 renaming v394629 → boxParameters, w404436 → gridWeight,
  w614340 → gridCoordinateWeight, w185648 → originalAtom, w404550 → Grid,
  w609971 → UpperBoundInput, w556306 → ShiftAndUnits, w213154 → thresholdJoin
open w357961.w560388 renaming w689164 → Word
open w439130 renaming w667447 → Constraint
open w357961.w919496 renaming rel → relativeLength
open w357961.w560388.w779380.w207321 renaming v436134 → discardedCell
open w357961.w560388.w779380.w420888 renaming v121055 → gridRange, v780494 → project
open w357961.v747052.Sub renaming v945542 → imageOf, w135733 → image_mul, w316784 → image_mono,
  w661116 → image_zero, w588601 → image_add_le
open w439130.w873140.w128386 renaming v452872 → liftedAtom

-- Project 11 · P.M76110 · lines 11–40
-- A join indexed by a nonempty list dominates each entry. If every atom
-- is admissible, so is the join.
section ThresholdJoin
variable {ι V : Type} {L : Type*} [Lattice L]

private theorem atom_le_thresholdJoin (f : Constraint ι V → L) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) :
    ∀ v ∈ w :: ws, f (.t v T θ) ≤ (thresholdJoin w ws T θ).eval f := by
  intro v hv
  unfold thresholdJoin Word.v350108
  induction ws with
  | nil =>
    rw [List.mem_singleton] at hv
    subst hv
    rfl
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, Word.eval]
    rcases List.mem_cons.1 hv with rfl | hv'
    · exact (ih List.mem_cons_self).trans le_sup_right
    · rcases List.mem_cons.1 hv' with rfl | hv''
      · exact le_sup_left
      · exact (ih (List.mem_cons_of_mem _ hv'')).trans le_sup_right

private theorem thresholdJoin_all (q : Constraint ι V → Prop) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) (h : ∀ v, q (.t v T θ)) : (thresholdJoin w ws T θ).v783589 q := by
  unfold thresholdJoin Word.v350108
  induction ws with
  | nil => exact h w
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, Word.v783589]
    exact ⟨h u, ih⟩
end ThresholdJoin

-- Project 11 · P.M76110 · lines 42–65
-- Read the support of the image from the nonzero blocks of the operator.
-- The projection onto the complement of the target vanishes on each input block.
section Cells
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem image_le_of_block_support [Fact p.Prime] {N : ValuedSpace.{0} (ResidueField p)}
    {κ : Type} (G : Grading N κ)
    (f : N.tov747052.w775052) {s s' : Set κ}
    (h : ∀ u t, t ∈ s → G.π u * f * G.π t ≠ 0 → u ∈ s') :
    imageOf f (gridRange G s) ≤ gridRange G s' := by
  classical
  refine G.w712659 fun t ht => ?_
  have hNoOutside : project G s'ᶜ * f * G.π t = 0 := by
    simp only [project, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · by_contra hne
      exact hu (h u t ht hne)
    · simp
  have hsplit : f * G.π t = project G s' * (f * G.π t) := by
    have h1 : project G s' + project G s'ᶜ = 1 := by
      rw [← G.w513361 disjoint_compl_right, Set.union_compl_self, G.w482045]
    calc f * G.π t = (project G s' + project G s'ᶜ) * (f * G.π t) := by rw [h1, one_mul]
      _ = project G s' * (f * G.π t) := by rw [add_mul, ← mul_assoc (project G s'ᶜ), hNoOutside, add_zero]
  change imageOf f (imageOf (project G {t}) ⊤) ≤ imageOf (project G s') ⊤
  rw [← image_mul, G.w861796, hsplit, image_mul]
  exact image_mono _ le_top

-- Project 11 · P.M76110 · lines 67–86
-- A nonzero block of the polynomial action comes from at least one
-- monomial in its support. Apply the shift identity to that monomial.
private theorem image_le_of_weight_shift [Fact p.Prime] [Fintype ι] [DecidableEq ι]
    (shift : ShiftAndUnits) (Z : Grid p dep) (ω : ι → ℝ) (φ : WittPolynomial (ResidueField p) dep)
    {s s' : Set (WittCoordIdx dep → ℕ)}
    (h : ∀ a ∈ φ.support, ∀ u t, t ∈ s →
      gridWeight p ω u = gridWeight p ω t + dualWeight p ω a → u ∈ s') :
    imageOf (Z.ϱ φ) (gridRange Z.G s) ≤ gridRange Z.G s' := by
  refine image_le_of_block_support Z.G _ fun u t ht hne => ?_
  obtain ⟨a, ha, hne'⟩ :
      ∃ a ∈ φ.support, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 := by
    by_contra hZeroBlocks
    simp only [not_exists, not_and, ne_eq, not_not] at hZeroBlocks
    apply hne
    conv_lhs => rw [φ.as_sum]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hm : MvPolynomial.monomial a (φ.coeff a) =
        φ.coeff a • MvPolynomial.monomial a (1 : ResidueField p) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, mul_smul_comm, smul_mul_assoc, hZeroBlocks a ha, smul_zero]
  exact h a ha u t ht ((shift p ι dep Z).1 a t u hne' ω)

-- Project 11 · P.M76110 · lines 88–102
-- Indicator weights sum the normalized coordinates over the chosen indices.
private theorem gridWeight_indicator [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (t : WittCoordIdx dep → ℕ) :
    gridWeight p (indicatorWeight T) t = ∑ β ∈ coordinatesOver dep T, gridCoordinateWeight p t β := by
  simp only [gridWeight, indicatorWeight, coordinatesOver, Finset.sum_filter, ite_mul, one_mul, zero_mul]

private theorem coordinateWeight_nonneg (t : WittCoordIdx dep → ℕ) (β : WittCoordIdx dep) :
    0 ≤ gridCoordinateWeight p t β := by
  unfold gridCoordinateWeight
  positivity

private theorem gridWeight_one_nonneg [Fintype ι] (t : WittCoordIdx dep → ℕ) :
    0 ≤ gridWeight p (1 : ι → ℝ) t :=
  Finset.sum_nonneg fun β _ => by
    rw [Pi.one_apply, one_mul]
    exact coordinateWeight_nonneg t β
end Cells

-- Project 11 · P.M76110 · lines 104–207
-- Take the target threshold on T′. The span hypothesis expresses its
-- translation as a sum of contributions from T and a high-weight remainder.
theorem upperRelativeBound : UpperBoundInput := by
  intro scale shift len weight threshold word point p _ ι _ _ dep n a e σ S z w ws T T' x x' hT hTT' hz
  set P := boxParameters (Fintype.card (WittCoordIdx dep)) n a e σ
  obtain ⟨hΔ, hN, heN, hScale, -, -, hσ, -⟩ := scale _ n a e σ P S.sizes rfl
  set b : ℝ := (Fintype.card (WittCoordIdx dep) : ℝ) with hb
  have hb1 : (1 : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast S.sizes.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.w938749
  have hσ1 : 1 ≤ σ := by nlinarith
  have hSigmaPrime : σ ≤ p := (le_self_pow₀ hσ1 (by norm_num : (3 : ℕ) ≠ 0)).trans S.prime
  have hNpos : 0 < P.N := by linarith
  have hCutoff : (1 + e) * P.N ≤ p := by nlinarith
  obtain ⟨π, hπ⟩ := S.dist
  have hE :=
    point p ι dep π S.E hπ ((1 + e) * P.N) (x * P.N) z (w :: ws) T (mul_pos (by linarith) hNpos)
      hCutoff hz
  have hT' : T'.Nonempty := hT.mono hTT'
  have hWeight := weight p ι dep n a e σ S
  have hW := word p ι dep n a e σ S (thresholdJoin w ws T (x + x' + e))
    (thresholdJoin_all _ w ws T _ fun _ => hT)
  have hThreshold := threshold p ι dep n a e σ S z T' x' hT'
  set liftedJoin := (thresholdJoin w ws T (x + x' + e)).eval (liftedAtom S.Z)
  have hAtomJoin : ∀ v ∈ w :: ws, (liftedAtom S.Z) (.t v T (x + x' + e)) ≤ liftedJoin :=
    atom_le_thresholdJoin (liftedAtom S.Z) w ws T _
  have hTailJoin : S.Z.L.lift (tailCell S.X.tow207321 P) ≤ liftedJoin :=
    le_sup_right.trans (hAtomJoin w List.mem_cons_self)
  set sz : Set (WittCoordIdx dep → ℕ) :=
    {t | ∑ β ∈ coordinatesOver dep T', (gridCoordinateWeight p t β - P.Δ + 6) ≤ x' * P.N} with hsz
  have hZero : imageOf (S.Z.ϱ 0) (gridRange S.Z.G sz) ≤ liftedJoin := by
    rw [map_zero, image_zero]
    exact bot_le
  have hAdd : ∀ f g, imageOf (S.Z.ϱ f) (gridRange S.Z.G sz) ≤ liftedJoin →
      imageOf (S.Z.ϱ g) (gridRange S.Z.G sz) ≤ liftedJoin →
      imageOf (S.Z.ϱ (f + g)) (gridRange S.Z.G sz) ≤ liftedJoin :=
    fun f g hf hg => by
    rw [map_add]
    exact (image_add_le _ _ _).trans (sup_le hf hg)
  have hsub : coordinatesOver dep T ⊆ coordinatesOver dep T' := fun β hβ => by
    simp only [coordinatesOver, Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, hTT' hβ.2⟩
  have hcard : ((coordinatesOver dep T').card : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast Finset.card_le_univ _
  -- A multiplier of indicator weight at most xN raises the bound x′N
  -- to (x + x′ + e)N. The extra eN covers the coordinate offsets.
  have hTranslated : ∀ v ∈ w :: ws, ∀ φ ∈ dualWeightAtMost p dep (ResidueField p) (indicatorWeight T) (x * P.N),
      imageOf (S.Z.ϱ (S.E v * φ)) (gridRange S.Z.G sz) ≤ liftedJoin := by
    intro v hv φ hφ
    rw [map_mul, image_mul]
    refine (image_mono _ (image_le_of_weight_shift shift S.Z.tow404550 (indicatorWeight T) φ
      (s' := {t | ∑ β ∈ coordinatesOver dep T, (gridCoordinateWeight p t β - P.Δ + 6) ≤ (x + x' + e) * P.N})
      ?_)).trans
      (le_sup_left.trans (hAtomJoin v hv))
    intro c hc u t ht hut
    have hc' : dualWeight p (indicatorWeight T) c ≤ x * P.N := ((MvPolynomial.mem_restrictSupport_iff _).1 hφ) hc
    rw [gridWeight_indicator, gridWeight_indicator] at hut
    have hmono :
        ∑ β ∈ coordinatesOver dep T, gridCoordinateWeight p t β ≤
          ∑ β ∈ coordinatesOver dep T', gridCoordinateWeight p t β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ => coordinateWeight_nonneg t β
    rw [hsz] at ht
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul] at ht ⊢
    have h1 : ((coordinatesOver dep T').card : ℝ) * P.Δ ≤ b * P.Δ :=
      mul_le_mul_of_nonneg_right hcard (by linarith)
    have h2 : 0 ≤ ((coordinatesOver dep T).card : ℝ) * (P.Δ - 6) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  -- The remainder already has weight at least (1 + e)N. Its entire
  -- image therefore lies in the tail, which every lifted threshold includes.
  have hHigh : ∀ χ ∈ dualWeightAtLeast p dep (ResidueField p) 1 ((1 + e) * P.N),
      imageOf (S.Z.ϱ χ) (gridRange S.Z.G sz) ≤ liftedJoin := by
    intro χ hχ
    refine (image_le_of_weight_shift shift S.Z.tow404550 1 χ ?_).trans
      (hWeight.2.2.1.trans hTailJoin)
    intro c hc u t _ hut
    have hc' : (1 + e) * P.N ≤ dualWeight p 1 c := ((MvPolynomial.mem_restrictSupport_iff _).1 hχ) hc
    have := gridWeight_one_nonneg (p := p) t
    simp only [Set.mem_ofPred_eq]
    linarith
  -- Combine the two cases by induction over the translated span.
  have hTargetJoin : (liftedAtom S.Z) (.t z T' x') ≤ liftedJoin := by
    refine sup_le ?_ hTailJoin
    obtain ⟨y, hy, χ, hχ, hDecomp⟩ := Submodule.mem_sup.1 hE
    rw [← hDecomp]
    refine hAdd y χ ?_ (hHigh χ hχ)
    refine Submodule.iSup_induction _ (motive := fun f => imageOf (S.Z.ϱ f) (gridRange S.Z.G sz) ≤ liftedJoin) hy
      (fun v f hf => ?_) hZero hAdd
    refine Submodule.iSup_induction _ (motive := fun f => imageOf (S.Z.ϱ f) (gridRange S.Z.G sz) ≤ liftedJoin) hf
      (fun hv g hg => ?_) hZero hAdd
    obtain ⟨φ, hφ, rfl⟩ := hg
    exact hTranslated v hv φ hφ
  -- Return to the original cells. Only the target threshold incurs its
  -- slab error, since the join on the right only needs an inclusion.
  set target := originalAtom S.X.tow207321 P (.t z T' x')
  set J := (thresholdJoin w ws T (x + x' + e)).eval (originalAtom S.X.tow207321 P)
  have hTargetOuter : target ≤ S.X.M P := sup_le inf_le_left hWeight.2.1
  have hDiscardedTarget : discardedCell S.X.tow207321 P ≤ target := hWeight.1.trans le_sup_right
  have hlen := ((len p (WittCoordIdx dep) (level dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.tow207321 P S.Z.G
    (gridCoordinateWeight p) S.Z.L target J hTargetOuter).1 hDiscardedTarget (hWeight.1.trans hW.1.1) hW.1.2).1
  have hrel : relativeLength (S.Z.L.lift target) (S.Z.L.lift J) ≤
      relativeLength (S.Z.L.lift target) ((liftedAtom S.Z) (.t z T' x')) :=
    sub_le_sub_left (w357961.w919496.strict.monotone (inf_le_inf_left _ (hTargetJoin.trans hW.2.1))) _
  have hSigmaPos : 0 < σ := by linarith
  have hsum : (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) = (18 / 5 * b + 1) / σ := by
    field_simp
    ring
  calc relativeLength target J ≤ relativeLength (S.Z.L.lift target) (S.Z.L.lift J) + 1 / (4 * σ) := by
        linarith [(abs_le.1 hlen).2]
    _ ≤ (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) := by linarith [hThreshold.2]
    _ = (18 / 5 * b + 1) / σ := hsum
    _ ≤ 5 * b / σ := div_le_div_of_nonneg_right (by linarith) hSigmaPos.le

end RationalAbcReading.Original
