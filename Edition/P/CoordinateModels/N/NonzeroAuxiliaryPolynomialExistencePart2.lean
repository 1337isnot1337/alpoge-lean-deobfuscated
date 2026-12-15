/- Reading edition
Proves existence of a nonzero auxiliary polynomial in the size-bounded subspace, with
uniform parameters, whenever the residue bound is below p and the target is quadratically
large.
-/

module
public import P.CoordinateModels.L.LocalJetVanishingAndAuxiliarySpaces
public import Q.SpecialSubvarieties.W.WittConstraintSystemSetup
public import Q.SpecialSubvarieties.T.TorusReflectionWeightAndPoleOrder
import P.CoordinateModels.S.SectorMatrixVanishingOrderPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

theorem exists_nonzero_auxiliary_poly : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ),
      r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ hasSizeBound p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := WittAuxiliary.exists_nonzero_auxiliary_poly 2 3
  refine ⟨c + 2, fun l => (hc l).imp fun m hm p _ K _ _ _ r T hr hT => ?_⟩
  have hPrimePowPos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨P, hP⟩ :=
    hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (SectorVanishing.sectorMatrix (WittVector p K))
  obtain ⟨Q, rfl⟩ := SectorVanishing.exists_rename_eq_of_supported hP.supp
  refine ⟨Q, fun h0 => hP.ne (by simp [h0]), mem_auxiliary_space_iff.2 ⟨fun i => mem_weightAtMost_iff.2 fun a ha => ?_,
    fun v e he hLocalCondition => mem_vanishingConditions_iff.2 fun I a ha => ?_⟩⟩
  ·
    have hUpZero := hP.up 0 i
    rw [show SectorVanishing.sectorMatrix (WittVector p K) 0 = 1 from rfl, WittAuxiliary.arithmeticAction_one_apply, WittAuxiliary.ev_witt_variables] at hUpZero
    have hinj : Function.Injective fun w : CoordIndex (constantDepth 2 (m + 1)) => w.1 := Subtype.val_injective
    have hw := (Nat.cast_le (α := ℝ)).2
      (hUpZero _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha))
    push_cast at hw
    rw [SectorVanishing.indexWeight_indicator_single, div_le_iff₀ hPrimePowPos]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg T) hPrimePowPos.le]
  ·
    have hx := SectorVanishing.vanishing_order_le_exponent hP v (Nat.not_dvd_of_pos_of_lt he (hLocalCondition.trans_lt hr)) I ha
    have hx' := (Nat.cast_le (α := ℝ)).2 (tsub_le_iff_right.1 (tsub_le_iff_right.1 hx))
    push_cast at hx'
    have hc0 : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg T) hPrimePowPos.le)
        (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    have hwt : ((e : ℝ) + m + 1) * ((SectorVanishing.wt p I : ℝ) / (p : ℝ) ^ m) * (p : ℝ) ^ m =
        ((e : ℝ) + m + 1) * (SectorVanishing.wt p I : ℝ) := by field_simp
    rw [Set.mem_ofPred_eq, SectorVanishing.indexWeight_constantDepth, le_div_iff₀ hPrimePowPos]
    push_cast
    nlinarith

end AuxiliaryTheory.CoordinateModels.WittPolynomials
