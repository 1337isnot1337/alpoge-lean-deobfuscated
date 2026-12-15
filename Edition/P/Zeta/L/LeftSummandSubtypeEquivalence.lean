/- Reading edition
Proves residue recasting is the identity for equal moduli, that left summands avoid the
right summand set, and builds an equivalence from left coordinates to the complementary
index subtype.
-/

module

public import P.Zeta.M.MixedModulusCoordinateMerge
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.CoordinateMerge

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.SieveParams.DigitMap

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem val_cast_val_eq {m n : ℕ} [NeZero n] (h : m = n) (a : ZMod n) : (((a.val : ZMod m)).val : ZMod n) = a := by
  subst h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem unit_box_inl (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (i : σ₁) (l : Fin N) :
    ZetaTheory.chosenModulus N (rightSummands σ₁ σ₀) q (mixedModuli q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [ZetaTheory.chosenModulus, rightSummands]

omit [DecidableEq σ₁] [DecidableEq σ₀] in
theorem inl_not_mem_rightSummands (i : σ₁) : (Sum.inl i : σ₁ ⊕ σ₀) ∉ rightSummands σ₁ σ₀ := by
  simp [rightSummands]

def leftSubtypeEquiv (N : ℕ) : σ₁ × Fin N ≃ {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ rightSummands σ₁ σ₀} :=
  Equiv.ofBijective (fun k => ⟨(Sum.inl k.1, k.2), inl_not_mem_rightSummands k.1⟩)
    ⟨fun a b h => by
      have h' := congrArg Subtype.val h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h'
      exact Prod.ext h'.1 h'.2,
    fun k => by
      obtain ⟨⟨a, l⟩, h⟩ := k
      cases a with
      | inl i => exact ⟨(i, l), rfl⟩
      | inr j => exact absurd h (by simp [rightSummands])⟩

end ZetaTheory.SieveParams.CoordinateMerge
