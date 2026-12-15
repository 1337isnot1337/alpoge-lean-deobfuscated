/- Reading edition
Uses independence and finite sum comparisons to bound the effect of a divisible upper
coordinate shift on a glued family by its single changed component.
-/

module

public import P.Zeta.U.UpperTranslationsAndTernaryCarries

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer

open ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.UpperTranslations

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests

section PartitionPath
variable {w : ZeroEstimates.Setup2} {Γ Δ Δ' : Type} [Fintype Γ]

theorem partition_box_assoc_of_indep {β : SampleDomain → Δ} (hβ : Loc β) {Z : SampleDomain → Δ'} (h : Indep β Z) {y y' : w.A.M.F}
    (hy : Invariant2 Z y) (hy' : Invariant2 Z y') :
    partitionValue w.A.toEquivariantModel β ⊞₂ (y ⊞₂ y') = (partitionValue w.A.toEquivariantModel β ⊞₂ y) ⊞₂ y' :=
  (dist_box_and_assoc_of_indep h (polar_partitionElement hβ) (partitionElement_fixedByStabilizer hβ) hy hy').2

theorem fold_add_eval_congr {ι : Type} (P : ι → StructuralData w Γ) {B B' : SampleDomain → Γ} :
    ∀ l : List ι, (∀ j ∈ l, (P j).Y B = (P j).Y B') →
      ((l.map P).foldr add topPath).Y B = ((l.map P).foldr add topPath).Y B'
  | [], _ => rfl
  | j :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    show (P j).Y B ⊞₂ _ = (P j).Y B' ⊞₂ _
    rw [h j List.mem_cons_self, fold_add_eval_congr P l fun k hk => h k (List.mem_cons_of_mem _ hk)]

theorem fold_add_dist_le_single_change {ι : Type} {β : SampleDomain → Δ} (hβ : Loc β) (P : ι → StructuralData w Γ) {B B' : SampleDomain → Γ}
    (hB : Uniform2 B) (hB' : Uniform2 B') (hSquareBound4 : Indep β B) (hBetaNondegenerate : Indep β B') (i₀ : ι)
    (hP : ∀ i, i ≠ i₀ → (P i).Y B = (P i).Y B') :
    ∀ l : List ι, l.Nodup →
      dist (partitionValue w.A.toEquivariantModel β ⊞₂ ((l.map P).foldr add topPath).Y B)
          (partitionValue w.A.toEquivariantModel β ⊞₂ ((l.map P).foldr add topPath).Y B') ≤
        dist (partitionValue w.A.toEquivariantModel β ⊞₂ (P i₀).Y B) (partitionValue w.A.toEquivariantModel β ⊞₂ (P i₀).Y B')
  | [], _ => by
    show dist (partitionValue w.A.toEquivariantModel β ⊞₂ (0 : w.A.M.F)) (partitionValue w.A.toEquivariantModel β ⊞₂ (0 : w.A.M.F)) ≤ _
    rw [dist_self]
    exact dist_nonneg
  | i :: l, hl => by
    obtain ⟨hNotMem, hnd⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    set R : StructuralData w Γ := (l.map P).foldr add topPath with hRAux
    show dist (partitionValue w.A.toEquivariantModel β ⊞₂ ((P i).Y B ⊞₂ R.Y B))
      (partitionValue w.A.toEquivariantModel β ⊞₂ ((P i).Y B' ⊞₂ R.Y B')) ≤ _
    by_cases hi : i = i₀
    · subst hi
      have hR : R.Y B = R.Y B' :=
        fold_add_eval_congr P l fun j hj => hP j fun hji => hNotMem (hji ▸ hj)
      rw [partition_box_assoc_of_indep hβ hSquareBound4 ((P i).fix B hB) (R.fix B hB),
        partition_box_assoc_of_indep hβ hBetaNondegenerate ((P i).fix B' hB') (R.fix B' hB'), hR]
      refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
      simp
    · rw [box_comm ((P i).Y B), box_comm ((P i).Y B'),
        partition_box_assoc_of_indep hβ hSquareBound4 (R.fix B hB) ((P i).fix B hB),
        partition_box_assoc_of_indep hβ hBetaNondegenerate (R.fix B' hB') ((P i).fix B' hB'), hP i hi]
      refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
      simpa using fold_add_dist_le_single_change hβ P hB hB' hSquareBound4 hBetaNondegenerate i₀ hP l hnd

end PartitionPath

section Frame
variable {w : ZeroEstimates.Setup2} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  [Fintype Rest] {e : PairDecomposition Pl Rest σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)]

theorem glued_dist_le_upper_shift_dist (hCompatible5 : e.AdmissibleScale a Q) (J' : ∀ α, StructuralData w (ZMod (e.scaledModuli a Q α)))
    (hVanishing : ∀ π, StructuralData w (ZMod (Q (e.lo π)))) {Δ : Type} {β : SampleDomain → Δ} (hβ : Loc β) {B B' : SampleDomain → Box (e.scaledModuli a Q)}
    (hB : Uniform2 B) (hB' : Uniform2 B') (hSquareBound4 : Indep β B) (hBetaNondegenerate : Indep β B') (π₀ : Pl) (k : Δ → ℤ)
    (hk : ∀ d, (a : ℤ) ∣ k d)
    (hBPrimeEq : B' = fun o => translateSlot e 0 (fun π => if π = π₀ then k (β o) else 0) (B o)) :
    dist ((gluedFamily e hCompatible5 J' hVanishing).Y B ⊞₂ partitionValue w.A.toEquivariantModel β)
        ((gluedFamily e hCompatible5 J' hVanishing).Y B' ⊞₂ partitionValue w.A.toEquivariantModel β) ≤
      dist ((J' (e.up π₀)).Y (shift2 (fun o => B o (e.up π₀)) (k ∘ β)) ⊞₂ partitionValue w.A.toEquivariantModel β)
        ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ partitionValue w.A.toEquivariantModel β) := by
  set F := partitionValue w.A.toEquivariantModel β with hDiff
  set P : Pl → StructuralData w (Box (e.scaledModuli a Q)) := fun π => add (comap2 (proj (e.up π)) (proj_balanced _) (J' (e.up π)))
    (comap2 (lowerResidueProj e a π) (lower_residue_proj_balanced e hCompatible5 π) (hVanishing π)) with hNatDegEq
  set I : Rest → StructuralData w (Box (e.scaledModuli a Q)) := fun i =>
    comap2 (proj (e (Sum.inr i))) (proj_balanced _) (J' (e (Sum.inr i))) with hId
  have hAddEq : gluedFamily e hCompatible5 J' hVanishing = add (sumFamilies P) (sumFamilies I) := rfl
  have hc : ∀ o π, (a : ℤ) ∣ (if π = π₀ then k (β o) else 0) := by
    intro o π; split_ifs
    · exact hk _
    · exact dvd_zero _
  have hMapEq : ∀ π, (fun o => lowerResidueProj e a π (B' o)) = fun o => lowerResidueProj e a π (B o) := by
    intro π; funext o
    simp only [hBPrimeEq, lowerResidueProj]
    rw [merged_low_translate_up_of_dvd e _ (hc o)]
  have hUpEqOfNe : ∀ π, π ≠ π₀ → (fun o => B' o (e.up π)) = fun o => B o (e.up π) := by
    intro π hπ; funext o
    simp only [hBPrimeEq]
    rw [translate_up_apply_up]
    simp [hπ]
  have hInrEq : ∀ i, (fun o => B' o (e (Sum.inr i))) = fun o => B o (e (Sum.inr i)) := by
    intro i; funext o
    simp only [hBPrimeEq]
    rw [translate_up_apply_rest]
  have hP : ∀ π, π ≠ π₀ → (P π).Y B = (P π).Y B' := by
    intro π hπ
    show (J' (e.up π)).Y (fun o => B o (e.up π)) ⊞₂ (hVanishing π).Y (fun o => lowerResidueProj e a π (B o)) =
      (J' (e.up π)).Y (fun o => B' o (e.up π)) ⊞₂ (hVanishing π).Y (fun o => lowerResidueProj e a π (B' o))
    rw [hUpEqOfNe π hπ, hMapEq π]
  have hI : (sumFamilies I).Y B = (sumFamilies I).Y B' :=
    fold_add_eval_congr I _ fun i _ => by
      show (J' (e (Sum.inr i))).Y (fun o => B o (e (Sum.inr i))) =
        (J' (e (Sum.inr i))).Y (fun o => B' o (e (Sum.inr i)))
      rw [hInrEq i]
  rw [box_comm _ F, box_comm _ F, hAddEq]
  show dist (F ⊞₂ ((sumFamilies P).Y B ⊞₂ (sumFamilies I).Y B)) (F ⊞₂ ((sumFamilies P).Y B' ⊞₂ (sumFamilies I).Y B')) ≤ _
  rw [partition_box_assoc_of_indep hβ hSquareBound4 ((sumFamilies P).fix B hB) ((sumFamilies I).fix B hB),
    partition_box_assoc_of_indep hβ hBetaNondegenerate ((sumFamilies P).fix B' hB') ((sumFamilies I).fix B' hB'), hI]
  refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
  rw [dist_self, add_zero]
  refine le_trans (fold_add_dist_le_single_change hβ P hB hB' hSquareBound4 hBetaNondegenerate π₀ hP _ (Finset.nodup_toList _)) ?_
  set U := comap2 (proj (e.up π₀)) (proj_balanced _) (J' (e.up π₀)) with hUAux3
  set V := comap2 (lowerResidueProj e a π₀) (lower_residue_proj_balanced e hCompatible5 π₀) (hVanishing π₀) with hAuxEq6
  have hV : V.Y B = V.Y B' := by
    show (hVanishing π₀).Y (fun o => lowerResidueProj e a π₀ (B o)) = (hVanishing π₀).Y (fun o => lowerResidueProj e a π₀ (B' o))
    rw [hMapEq π₀]
  show dist (F ⊞₂ (U.Y B ⊞₂ V.Y B)) (F ⊞₂ (U.Y B' ⊞₂ V.Y B')) ≤ _
  rw [partition_box_assoc_of_indep hβ hSquareBound4 (U.fix B hB) (V.fix B hB), partition_box_assoc_of_indep hβ hBetaNondegenerate (U.fix B' hB') (V.fix B' hB'),
    hV]
  refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, box_comm F, box_comm F]
  have hUpAtEq : (fun o => B' o (e.up π₀)) = shift2 (fun o => B o (e.up π₀)) (k ∘ β) := by
    funext o
    simp only [hBPrimeEq, shift2, Function.comp]
    rw [translate_up_apply_up]
    simp
  show dist ((J' (e.up π₀)).Y (fun o => B' o (e.up π₀)) ⊞₂ F) ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ F) ≤ _
  rw [hUpAtEq]

end Frame

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer
