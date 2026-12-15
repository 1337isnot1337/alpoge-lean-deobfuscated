/- Reading edition
Obtains a common lattice bound for images of finite-step filtrations with a prescribed
bound after shifting the base to a bounded lattice.
-/

module

public import P.Zeta.R.RebasedAndComposedFrobeniusLifts
public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.ShiftedImageBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓)

theorem exists_uniform_shifted_image_bound {Λ : B.T.Sub Unit} (h : IsBoundedLattice B.T Λ) (a : ℝ) :
    ∃ φ : ℝ, ∀ z : M.F, (Set.range z.step).Finite → IsBoundedBy z a →
      B.T.Bounded2 ((B.absorb_shift Λ h).stageFactor.nu2 z).pt.1 φ := by
  set v := (B.absorb_shift Λ h).stageFactor with hWitness
  refine ⟨2 * a + rowSchedule h, fun z hfin hz => ?_⟩
  have hLambdaMem : Λ ∈ B.T.C Unit := B.T.closure3 _ h.1
  have hOriginMem : B.T.o ∈ B.T.C Unit := by
    have h0 : B.T.o.pow Unit ∈ B.T.C Unit := AuxiliaryTheory.Closed2.base_pow_mem_closed
    simpa [AuxiliaryTheory.Closed2.pow_unit] using h0
  have hLubBounds := v.lubMapSpec z hfin
  have hFrobeniusLiftMem : ∀ S, v.placeImage S ∈ B.T.C Unit := fun S => (v.pure S).1
  have hFrobeniusLiftLeOrigin : ∀ S, v.placeImage S ≤ v.T.o := fun S => by
    simpa [AuxiliaryTheory.Closed2.pow_unit] using (v.pure S).2.1
  have hLubPointMem : (v.lubMap z).pt.1 ∈ B.T.L Unit := (v.lubMap z).pt.2
  have hXC : (v.lubMap z).pt.1 ∈ B.T.C Unit := B.T.closure3 _ hLubPointMem
  have hTensorPowLeLub : B.T.scale2 a Λ ≤ (v.lubMap z).pt.1 := by
    apply hLubBounds.1
    refine ⟨-a, ?_⟩
    dsimp only
    rw [hz.1, v.lift_top2, neg_neg]
    rfl
  have hLubLeNegTensorPow : (v.lubMap z).pt.1 ≤ B.T.scale2 (-a) Λ := by
    apply hLubBounds.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    by_cases hβ : a < β
    · rw [hz.2 β hβ, v.lift_bot]
      change B.T.scale2 (-β) ⊥ ≤ B.T.scale2 (-a) Λ
      rw [AuxiliaryTheory.Closed2.shift_bot]
      exact bot_le
    · push_neg at hβ
      change B.T.scale2 (-β) (v.placeImage (z.step β)) ≤ B.T.scale2 (-a) Λ
      exact ((AuxiliaryTheory.Closed2.shift_le_shift_iff (-β) (hFrobeniusLiftMem _) hLambdaMem).2 (hFrobeniusLiftLeOrigin _)).trans
        (AuxiliaryTheory.Closed2.shift_antitone (by linarith) hLambdaMem)
  have hY : (v.nu2 z).pt.1 = B.T.scale2 z.mean2 (v.lubMap z).pt.1 := v.center_pt z
  have hm := abs_le.1 (AuxiliaryTheory.PrimeCoordinates.IsBoundedBy.norm_le_of_boundedBy hz v.mass_eq_one).2
  have hΛ := bounded_boundShift h
  rw [hY]
  refine ⟨?_, ?_⟩
  · calc B.T.scale2 (2 * a + rowSchedule h) B.T.o ≤ B.T.scale2 (z.mean2 + a + rowSchedule h) B.T.o :=
          AuxiliaryTheory.Closed2.shift_antitone (by linarith) hOriginMem
      _ = B.T.scale2 z.mean2 (B.T.scale2 a (B.T.scale2 (rowSchedule h) B.T.o)) := by
          rw [AuxiliaryTheory.Closed2.shift_add5 _ _ hOriginMem, AuxiliaryTheory.Closed2.shift_add5 _ _ (B.T.tensorPow_mem _ _ hOriginMem)]
      _ ≤ B.T.scale2 z.mean2 (B.T.scale2 a Λ) :=
          (AuxiliaryTheory.Closed2.shift_le_shift_iff _ (B.T.tensorPow_mem _ _ (B.T.tensorPow_mem _ _ hOriginMem)) (B.T.tensorPow_mem _ _ hLambdaMem)).2
            ((AuxiliaryTheory.Closed2.shift_le_shift_iff _ (B.T.tensorPow_mem _ _ hOriginMem) hLambdaMem).2 hΛ.1)
      _ ≤ B.T.scale2 z.mean2 (v.lubMap z).pt.1 :=
          (AuxiliaryTheory.Closed2.shift_le_shift_iff _ (B.T.tensorPow_mem _ _ hLambdaMem) hXC).2 hTensorPowLeLub
  · calc B.T.scale2 z.mean2 (v.lubMap z).pt.1 ≤ B.T.scale2 z.mean2 (B.T.scale2 (-a) Λ) :=
          (AuxiliaryTheory.Closed2.shift_le_shift_iff _ hXC (B.T.tensorPow_mem _ _ hLambdaMem)).2 hLubLeNegTensorPow
      _ ≤ B.T.scale2 z.mean2 (B.T.scale2 (-a) (B.T.scale2 (-rowSchedule h) B.T.o)) :=
          (AuxiliaryTheory.Closed2.shift_le_shift_iff _ (B.T.tensorPow_mem _ _ hLambdaMem) (B.T.tensorPow_mem _ _ (B.T.tensorPow_mem _ _ hOriginMem))).2
            ((AuxiliaryTheory.Closed2.shift_le_shift_iff _ hLambdaMem (B.T.tensorPow_mem _ _ hOriginMem)).2 hΛ.2)
      _ = B.T.scale2 (z.mean2 + -a + -rowSchedule h) B.T.o := by
          rw [AuxiliaryTheory.Closed2.shift_add5 _ _ hOriginMem, AuxiliaryTheory.Closed2.shift_add5 _ _ (B.T.tensorPow_mem _ _ hOriginMem)]
      _ ≤ B.T.scale2 (-(2 * a + rowSchedule h)) B.T.o := AuxiliaryTheory.Closed2.shift_antitone (by linarith) hOriginMem

end ZetaTheory.ScalarExtensionEquiv.ShiftedImageBounds
