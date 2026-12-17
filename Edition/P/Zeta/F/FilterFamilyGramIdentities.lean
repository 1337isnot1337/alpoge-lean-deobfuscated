/- Reading edition
Proves two identities. The negated signed-digit expansion has mean2 equal to
zero. For uniform X and a signed-digit expansion B with B.Is X, the pairing of
the filter-family value at X with the negated expansion equals minus the sum
over i < m of H of the prefix rows. Private lemmas show locality is preserved
under composition, partition values are invariant, and cancels-on-steps is
preserved under box foldr with pairing adding over the list.
Name warnings: gram in gram_filterFamily_eq means pairing2. firstMoment in
neg_firstMoment_eq_zero means mean2. The data are uniform, not nondegenerate.
-/

module

public import P.Zeta.N.NodeFilterFamilies
public import P.Filtrations.O.OppositePairBoxCompatibility

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.FilterFamilyGram

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {w : ZeroEstimates.Setup2}

private theorem loc_comp {Γ Δ : Type} {X : SampleDomain → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

private theorem partitionElement_comp_fixed {Γ Δ : Type} {X : SampleDomain → Γ} (hX : Loc X) (f : Γ → Δ) :
    Invariant2 X (partitionValue w.A.toEquivariantModel (f ∘ X)) := by
  intro g hg
  refine partitionElement_fixedByStabilizer (loc_comp hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

private theorem cancels_on_steps_foldr_box_and_gram_eq_sum {n n' : w.A.M.F} (h : Filtration2.IsOpposite n n') (u : ℕ → w.A.M.F) (l : List ℕ)
    (hu : ∀ i ∈ l, Filtration2.CancelsOnSteps n n' (u i)) :
    Filtration2.CancelsOnSteps n n' (List.foldr (fun a b => box a b) 0 (l.map u)) ∧
      pairing2 n (List.foldr (fun a b => box a b) 0 (l.map u)) = (l.map fun i => pairing2 n (u i)).sum := by
  induction l with
  | nil => exact ⟨h.compatible_const 0, by simp [inner_zero_right2]⟩
  | cons a l ih =>
    obtain ⟨hk, hs⟩ := ih fun i hi => hu i (by simp [hi])
    have ha := hu a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.compatible_box ha hk, by rw [h.inner_box_of_compatible ha hk, hs]⟩

theorem neg_firstMoment_eq_zero (B : SignedDigitExpansion) : (SignedDigitExpansion.neg2 w.A.toEquivariantModel B).mean2 = 0 := by
  have hIs : B.Is (Quotient.mk'' : SampleDomain → Quotient B.coord3) := Setoid.ker_mk_eq B.coord3
  rw [(SignedDigitExpansion.of_equiv2 (W := w.A.toEquivariantModel) B).mean2, hIs.top, neg_eq_zero]
  exact (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hIs.compare_of_coordinate_dependence)).1

theorem gram_filterFamily_eq {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : SampleDomain → Γ) (hX : Uniform2 X) (B : SignedDigitExpansion) (hB : B.Is X) :
    pairing2 ((filterFamily (w := w) m v T).Y X) (SignedDigitExpansion.neg2 w.A.toEquivariantModel B) =
      -∑ i ∈ Finset.range m, H (fun o => prefixRows v i (T (X o))) := by
  have hLocX : Loc X := hX.1
  have hIsOppositeTopNeg := SignedDigitExpansion.of_equiv2 (W := w.A.toEquivariantModel) B
  have hTopNegCancelsOnSteps : Filtration2.CancelsOnSteps (SignedDigitExpansion.top w.A.toEquivariantModel B) (SignedDigitExpansion.neg2 w.A.toEquivariantModel B)
      ((filterFamily (w := w) m v T).Y X) :=
    SignedDigitExpansion.cancelsOnSteps_of_on (DigitPartitions.on_of_fixed hB (filterSum_fixed v T X hX))
  rw [hIsOppositeTopNeg.inner_opposite_eq_neg hTopNegCancelsOnSteps, inner_comm]
  congr 1
  have hk : ∀ i ∈ (Finset.range m).toList, Filtration2.CancelsOnSteps (SignedDigitExpansion.top w.A.toEquivariantModel B)
      (SignedDigitExpansion.neg2 w.A.toEquivariantModel B) (partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o))) :=
    fun i _ => SignedDigitExpansion.cancelsOnSteps_of_on (DigitPartitions.on_of_fixed hB (partitionElement_comp_fixed hLocX (fun x => prefixRows v i (T x))))
  change pairing2 _ (coneSum (Finset.range m) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o))) = _
  unfold coneSum
  rw [(cancels_on_steps_foldr_box_and_gram_eq_sum hIsOppositeTopNeg _ _ hk).2, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB.top]
  exact gram_partitionElement_of_coarser hLocX (DigitPartitions.determined_comp X (fun x => prefixRows v i (T x)))

end ZetaTheory.Filter.FilterFamilyGram
