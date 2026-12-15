/- Reading edition
Produces a symmetry fixing the selected point and embedded elements on a given support
while moving another disjoint support onto fresh copy indices avoiding a prescribed set.
-/

module

public import P.Zeta.S.ShiftedHeightTransferSiteConstruction
public import P.Zeta.S.SupportRelocationFixingStateAndCopies
public import P.Zeta.B.BoundedCenteredSupportApproximation

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_disjoint_uniform_copy (h : Ext L) {A B : Set h.W.M.F} (hAB : IsSeparatedSupport h A B) (g : finiteRenamingGroup CoordSlot)
    (J₀ : Finset CoordSlot) :
    ∃ (k : finiteRenamingGroup CoordSlot) (I J : Finset CoordSlot), Disjoint J J₀ ∧ Disjoint I J ∧
      (∀ y ∈ A, k • y = g • y ∧ SupportedOn I (k • y)) ∧ ∀ z ∈ B, SupportedOn J (k • z) := by
  obtain ⟨g₀, I, I', hIndexPair, hA, hB⟩ := hAB
  obtain ⟨S, hS⟩ := (g * g₀⁻¹).2
  obtain ⟨e, I'', hNewIndexSet, he⟩ := exists_involutive_swap_disjoint I' (I ∪ S ∪ J₀)
  have heR := (isInvolutiveSwap.renaming he).1
  simp only [Finset.disjoint_union_right] at hNewIndexSet
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hNewIndexSet
  refine ⟨g * g₀⁻¹ * e * g₀, I ∪ S, I'', h4, Finset.disjoint_union_left.2 ⟨h2.symm, h3.symm⟩, ?_, ?_⟩
  · intro y hy
    have hfix : e • g₀ • y = g₀ • y :=
      hA y hy e (I' ∪ I'') heR (Finset.disjoint_union_right.2 ⟨hIndexPair, h2.symm⟩)
    have hk : (g * g₀⁻¹ * e * g₀) • y = (g * g₀⁻¹) • g₀ • y := by
      simp only [mul_smul, hfix]
    refine ⟨by rw [hk, mul_smul, inv_smul_smul], ?_⟩
    rw [hk]
    exact ((hA y hy).mono Finset.subset_union_left).renaming (hS.mono Finset.subset_union_right)
  · intro z hz
    have hz' : SupportedOn I'' (e • g₀ • z) := by
      have := SupportedOn.swap_action (I := ∅) (by simpa using hB z hz) he (Finset.disjoint_empty_left _)
      simpa using this
    have hk : (g * g₀⁻¹ * e * g₀) • z = e • g₀ • z := by
      have hfix : (g * g₀⁻¹) • e • g₀ • z = e • g₀ • z := hz' (g * g₀⁻¹) S hS h3
      rw [← hfix]
      simp only [mul_smul]
    rw [hk]
    exact hz'

theorem exists_fixing_shift_to_fresh_support {h : LocalExpansionData L} {p : Place2 L} (s : SumProductState h p) (J₀ : Finset CoordSlot)
    (hs : ∀ z ∈ s.elems, SupportedOn J₀ z) {I₀ J : Finset CoordSlot} (hIJ : Disjoint I₀ J) :
    ∃ σ : finiteRenamingGroup CoordSlot, (h.localAction p).actOnChains σ s.point2 = s.point2 ∧
      (∀ x : h.W.M.F, SupportedOn I₀ x → σ • (permutingSymmetry h.toExt).φ x = (permutingSymmetry h.toExt).φ x) ∧
      ∃ targetSupport : Finset CoordSlot, AvoidsZeroDirection targetSupport ∧ Disjoint targetSupport J₀ ∧
        ∀ x : h.W.M.F, SupportedOn J x → SupportedOn targetSupport (σ • (permutingSymmetry h.toExt).φ x) := by
  exact CopySwap.exists_fixing_shift_to_fresh_support s J₀ hs hIJ

theorem exists_truncate_rep_stepsIn (h : Ext L) {z : h.W.M.F} (hz : z.mean2 = 0) {J : Finset CoordSlot} (hIndexJ : SupportedOn J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, HasZeroFirstMoment z' ∧ IsBoundedStep2 z' ∧ SupportedOn J z' ∧ dist z z' ≤ ε := by
  exact CenteredSupportApproximation.exists_truncate_rep_stepsIn h hz hIndexJ hε

end ZetaTheory.ScalarExtensionEquiv
