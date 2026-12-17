/- Reading edition
Finds a finite renaming that fixes the state point and every embedded element
supported on the first index set. It moves elements supported on a disjoint index set
onto a fresh target support. The target avoids the zero direction and is disjoint from
the state support index set.
Warning: the plain names `hoff` and `hNormComparison` are a fresh copy index avoiding
a finite set and a membership hypothesis. Suffixes in shared names such as `point2`
carry no meaning.
-/

module

public import P.Zeta.S.ShiftedHeightTransferSiteConstruction
public import P.Zeta.F.FiniteIndexCopySwap

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.CopySwap

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_fixing_shift_to_fresh_support {h : LocalExpansionData L} {p : Place2 L} (s : SumProductState h p) (J₀ : Finset CoordSlot)
    (hs : ∀ z ∈ s.elems, SupportedOn J₀ z) {I₀ J : Finset CoordSlot} (hIJ : Disjoint I₀ J) :
    ∃ σ : finiteRenamingGroup CoordSlot, (h.localAction p).actOnChains σ s.point2 = s.point2 ∧
      (∀ x : h.W.M.F, SupportedOn I₀ x → σ • (permutingSymmetry h.toExt).φ x = (permutingSymmetry h.toExt).φ x) ∧
      ∃ targetSupport : Finset CoordSlot, AvoidsZeroDirection targetSupport ∧ Disjoint targetSupport J₀ ∧
        ∀ x : h.W.M.F, SupportedOn J x → SupportedOn targetSupport (σ • (permutingSymmetry h.toExt).φ x) := by
  classical
  let supportIndices : h.W.M.F → Finset CoordSlot := fun z => if hz : z ∈ s.elems then (s.eventually_low_gap_top z hz).choose else ∅
  have hSupportIndices : ∀ z ∈ s.elems, AvoidsZeroDirection (supportIndices z) ∧ SupportedOn (supportIndices z) z := fun z hz => by
    simp only [supportIndices, dif_pos hz]
    exact (s.eventually_low_gap_top z hz).choose_spec
  let D : Finset CoordSlot := J.image (CoordSlot.copyIndex 0)
  let A : Finset CoordSlot := J₀ ∪ (I₀ ∪ J).image (CoordSlot.copyIndex 0) ∪ s.elems.toFinset.biUnion supportIndices
  let c : ℕ := A.sup Prod.snd + 1
  have hA : ∀ n ∈ A, n.2 < c := fun n hn => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hn)
  have hDA : D ⊆ A := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨m, Finset.mem_union_right _ hm, rfl⟩))
  have hc : ∀ n ∈ D, n.2 < c := fun n hn => hA n (hDA hn)
  have hoff : ∀ n, CoordSlot.copyIndex c n ∉ A := fun n hn =>
    absurd (hA _ hn) (not_lt.2 (Nat.left_le_pair c n.2))
  obtain ⟨σ, hσ⟩ := exists_involutive_copy_swap D hc
  have hRenamingUnion : Renaming σ.1 (D ∪ D.image (CoordSlot.copyIndex c)) := (isInvolutiveSwap.renaming hσ).1
  have hCopyDisjointA : Disjoint (D.image (CoordSlot.copyIndex c)) A := by
    rw [Finset.disjoint_left]
    intro n hn hnA
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact hoff m hnA
  have hdisj : ∀ I : Finset CoordSlot, I ⊆ A → Disjoint I D → Disjoint I (D ∪ D.image (CoordSlot.copyIndex c)) :=
    fun I hI hID => Finset.disjoint_union_right.2 ⟨hID, (hCopyDisjointA.mono_right hI).symm⟩
  have hz : ∀ z ∈ s.elems, σ • z = z := fun z hz => by
    obtain ⟨hF, hL⟩ := hSupportIndices z hz
    refine hL σ _ hRenamingUnion (hdisj _ ?_ ?_)
    · intro n hn
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, List.mem_toFinset.2 hz, hn⟩)
    · rw [Finset.disjoint_left]
      intro n hn hNormComparison
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hNormComparison
      exact hF _ hn m rfl
  have hFixedList : ∀ (l : List h.W.M.F) (n : (h.matrixBlock p).T.toMeasuredLattice.X), (∀ z ∈ l, σ • z = z) →
      (h.localAction p).actOnChains σ n = n →
        (h.localAction p).actOnChains σ (l.foldl (upperRay (h.matrixBlock p)) n) = l.foldl (upperRay (h.matrixBlock p)) n := by
    intro l
    induction l with
    | nil => intro n _ hn; exact hn
    | cons z l ih =>
      intro n hl hn
      simp only [List.foldl_cons]
      apply ih _ (fun z' hz' => hl z' (List.mem_cons_of_mem _ hz'))
      rw [actOnChains_upperRay (h.matrixBlock p) (h.localAction p) ⟨h.W.act, h.W.hActDim⟩ (h.action_frobenius_lift_comm p), hn]
      congr 1
      exact hl z (by simp)
  refine ⟨σ, hFixedList s.elems ImportedChain.o hz ((h.localAction p).actOnChains_origin σ), ?_, D.image (CoordSlot.copyIndex c), ?_, ?_, ?_⟩
  · intro x hx
    have hl := supportedOn_copyEmbed (hd := ext_generatedDense h.toExt) hx
    refine hl σ _ hRenamingUnion (hdisj _ ?_ ?_)
    · intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_union_left _ hm, rfl⟩))
    · rw [Finset.disjoint_left]
      intro n hn hNormComparison
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', hm', he⟩ := Finset.mem_image.1 hNormComparison
      obtain rfl := (CoordSlot.copyIndex_inj he).2
      exact Finset.disjoint_left.1 hIJ hm hm'
  · intro n hn m he
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hn
    exact Nat.succ_ne_zero _ (CoordSlot.copyIndex_inj he).1.symm
  · exact hCopyDisjointA.mono_right (fun n hn => Finset.mem_union_left _ (Finset.mem_union_left _ hn))
  · intro x hx
    have hl := supportedOn_copyEmbed (hd := ext_generatedDense h.toExt) hx
    have h2 := SupportedOn.swap_action (I := ∅) (I₁ := D) (by rw [Finset.empty_union]; exact hl) hσ
      (Finset.disjoint_empty_left _)
    rw [Finset.empty_union] at h2
    exact h2

end ZetaTheory.ScalarExtensionEquiv.CopySwap
