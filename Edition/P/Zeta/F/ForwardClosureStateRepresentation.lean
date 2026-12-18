/- Reading edition
Shows the origin lies in the bounded zero volume points. Points reached in at most
k steps are represented by states with list length at most k, under zero first
moment, bounded step, per step norm, and support hypotheses. The residue quantity
is a total norm, not a count. Warning: `IsAdmissibleExtension` here names the set
of allowed steps. Elsewhere the same name is a predicate.
-/

module

public import P.Zeta.U.UpperRayFoldStateProperties

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L}

theorem origin_mem_ray_domain : (ImportedChain.o : (h.matrixBlock p).T.toMeasuredLattice.X) ∈ boundedZeroVolumePoints (h.matrixBlock p) := by
  refine ⟨(h.matrixBlock p).stageFactor.height_origin, (ImportedChain.o : (h.matrixBlock p).T.toMeasuredLattice.X).pt.2, 0, ?_⟩
  have e : (ImportedChain.o : (h.matrixBlock p).T.toMeasuredLattice.X).pt.1 = (h.matrixBlock p).T.o := by
    show (h.matrixBlock p).T.toMeasuredLattice.o.pow Unit = (h.matrixBlock p).T.o
    exact Closed2.pow_unit _
  have hm : (h.matrixBlock p).T.o ∈ (h.matrixBlock p).T.L Unit := e ▸ (ImportedChain.o : (h.matrixBlock p).T.toMeasuredLattice.X).pt.2
  have hz := Closed2.shift_zero ((h.matrixBlock p).T.closure3 _ hm)
  rw [e]
  exact ⟨by rw [hz], by rw [neg_zero, hz]⟩

theorem SumProductState.exists_state_of_mem_forwardClosure {IsAdmissibleExtension : Set h.W.M.F} {r' : ℝ} (hr' : 0 ≤ r')
    (hStepProperties : ∀ z ∈ IsAdmissibleExtension, HasZeroFirstMoment z ∧ IsBoundedStep2 z ∧ norm2 z ≤ r' ∧ ∃ I : Finset CoordSlot, AvoidsZeroDirection I ∧ SupportedOn I z)
    {k : ℕ} {Λ : (h.matrixBlock p).T.toMeasuredLattice.X}
    (hΛ : Λ ∈ (IntegralModelData.rayGeometry (h.matrixBlock p)).reachableWithin IsAdmissibleExtension ImportedChain.o k) :
    ∃ s : SumProductState h p, s.point2 = Λ ∧ s.elems.length ≤ k ∧ s.residueCount ≤ k * r' ∧ ∀ z ∈ s.elems, z ∈ IsAdmissibleExtension := by
  induction k generalizing Λ with
  | zero =>
    have e : Λ = ImportedChain.o := hΛ
    subst e
    exact ⟨⟨[], by simp, by simp, by simp⟩, rfl, by simp, by simp [SumProductState.residueCount], by simp⟩
  | succ k ih =>
    obtain hΛ | ⟨n', hn', z, hz, rfl⟩ := hΛ
    · obtain ⟨s, h1, h2, h3, h4⟩ := ih hΛ
      refine ⟨s, h1, by omega, ?_, h4⟩
      push_cast
      linarith
    · obtain ⟨s, rfl, h2, h3, h4⟩ := ih hn'
      obtain ⟨hc, hb, hn, hSupportAvoidingZeroDirection⟩ := hStepProperties z hz
      refine ⟨⟨s.elems ++ [z], ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.hMeanZero8 w hw
        · rw [List.mem_singleton.1 hw]
          exact hc
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.bdd w hw
        · rw [List.mem_singleton.1 hw]
          exact hb
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact s.eventually_low_gap_top w hw
        · rw [List.mem_singleton.1 hw]
          exact hSupportAvoidingZeroDirection
      · show (s.elems ++ [z]).foldl (upperRay (h.matrixBlock p)) ImportedChain.o = upperRay (h.matrixBlock p) (s.elems.foldl (upperRay (h.matrixBlock p)) ImportedChain.o) z
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      · simp only [List.length_append, List.length_singleton]
        omega
      · show ((s.elems ++ [z]).map norm2).sum ≤ ((k + 1 : ℕ) : ℝ) * r'
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hNormSumLe : (s.elems.map norm2).sum ≤ k * r' := h3
        push_cast
        linarith
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact h4 w hw
        · rw [List.mem_singleton.1 hw]
          exact hz

end ZetaTheory.ScalarExtensionEquiv
