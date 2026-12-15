/- Reading edition
Builds least-upper-bound points from closed lattice elements, computes their volume and
monotonicity, and shows the resulting upper ray retraction does not increase distance.
-/

module
public import P.Zeta.U.UpperRayRetraction
public import P.Auxiliary.S.ShiftOverlapChainDistancePart2

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {n n' : B.T.toMeasuredLattice.X}

private theorem origin_mem_closed_family (T : AuxiliaryTheory.Closed2) : T.o ∈ T.C Unit :=
  T.closure3 Unit (by simpa only [AuxiliaryTheory.Closed2.pow_unit] using T.base_mem_closed Unit)

private theorem closed_tensorPow {T : AuxiliaryTheory.Closed2} {Λ : T.Sub Unit} (h : IsBoundedLattice T Λ) (t : ℝ) : IsBoundedLattice T (T.scale2 t Λ) := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  have ho := origin_mem_closed_family T
  have hΛ := T.closure3 Unit hL
  have hlo : T.scale2 (φ + |t|) T.o ≤ T.scale2 t Λ :=
    calc T.scale2 (φ + |t|) T.o ≤ T.scale2 (t + φ) T.o :=
          AuxiliaryTheory.Closed2.shift_antitone (by linarith [le_abs_self t, neg_abs_le t]) ho
      _ = T.scale2 t (T.scale2 φ T.o) := AuxiliaryTheory.Closed2.shift_add5 _ _ ho
      _ ≤ T.scale2 t Λ := (AuxiliaryTheory.Closed2.shift_le_shift_iff t (T.tensorPow_mem _ _ ho) hΛ).2 h1
  have hTensorPowLe : T.scale2 t Λ ≤ T.scale2 (-(φ + |t|)) T.o :=
    calc T.scale2 t Λ ≤ T.scale2 t (T.scale2 (-φ) T.o) := (AuxiliaryTheory.Closed2.shift_le_shift_iff t hΛ (T.tensorPow_mem _ _ ho)).2 h2
      _ = T.scale2 (t + -φ) T.o := (AuxiliaryTheory.Closed2.shift_add5 _ _ ho).symm
      _ ≤ T.scale2 (-(φ + |t|)) T.o := AuxiliaryTheory.Closed2.shift_antitone (by linarith [le_abs_self t, neg_abs_le t]) ho
  exact ⟨AuxiliaryTheory.Closed2.shift_mem_lattice t hL, φ + |t|, hlo, hTensorPowLe⟩

private theorem closed_inf {T : AuxiliaryTheory.Closed2} {Λ Λ' : T.Sub Unit} (h : IsBoundedLattice T Λ) (h' : IsBoundedLattice T Λ') :
    IsBoundedLattice T (Λ ⊓ Λ') := by
  obtain ⟨hL, φ, h1, h2⟩ := h
  obtain ⟨hL', φ', hPhiSpec, -⟩ := h'
  have ho := origin_mem_closed_family T
  exact ⟨(T.L Unit).inf_mem hL hL', max φ φ',
    le_inf ((AuxiliaryTheory.Closed2.shift_antitone (le_max_left φ φ') ho).trans h1)
      ((AuxiliaryTheory.Closed2.shift_antitone (le_max_right φ φ') ho).trans hPhiSpec),
    inf_le_left.trans (h2.trans (AuxiliaryTheory.Closed2.shift_antitone (neg_le_neg (le_max_left φ φ')) ho))⟩

private def translateStagePoint {Λ : B.T.Sub Unit} (h : IsBoundedLattice B.T Λ) (w : M.F) : B.T.toMeasuredLattice.X :=
  translateWitt h ((B.absorb_shift Λ h).stageFactor.lubMap w)

private theorem lubPoint_pt {Λ : B.T.Sub Unit} (h : IsBoundedLattice B.T Λ) (w : M.F) :
    (translateStagePoint h w).pt.1 = ((B.absorb_shift Λ h).stageFactor.lubMap w).pt.1 := by
  unfold translateStagePoint
  exact rebaseIsometry_apply_pt h _

private theorem isLUB_rebased_lubMap {Λ : B.T.Sub Unit} (h : IsBoundedLattice B.T Λ) {w : M.F}
    (hw : (Set.range w.step).Finite) :
    IsLUB (Set.range fun β : ℝ => B.T.scale2 (-β) (rebaseSub h (B.placeImage (w.step β))))
      ((B.absorb_shift Λ h).stageFactor.lubMap w).pt.1 :=
  (B.absorb_shift Λ h).stageFactor.lubMapSpec w hw

private theorem isLUB_lubPoint_truncated {Λ : B.T.Sub Unit} (h : IsBoundedLattice B.T Λ) {w : M.F} (hw : (Set.range w.step).Finite)
    {E : ℝ} (hE : rowSchedule h ≤ E) :
    IsLUB (Set.range fun β : ℝ => B.T.scale2 (-β) (Λ ⊓ B.T.scale2 (-E) (B.placeImage (w.step β)))) (translateStagePoint h w).pt.1 := by
  have e : ∀ β, rebaseSub h (B.placeImage (w.step β)) = Λ ⊓ B.T.scale2 (-E) (B.placeImage (w.step β)) := fun β => by
    rw [← inf_shift_eq_rebaseSub_of_le h (B.pure2 _).1 hE, AuxiliaryTheory.Closed2.pow_unit]
  rw [lubPoint_pt]
  simp only [← e]
  exact isLUB_rebased_lubMap h hw

private theorem volume_lubPoint {Λ : B.T.Sub Unit} (h : IsBoundedLattice B.T Λ) (w : M.F) :
    B.T.toMeasuredLattice.volume3 (translateStagePoint h w).pt.1 = B.T.toMeasuredLattice.volume3 Λ + w.mean2 := by
  have h1 : (B.T.absorb_shift Λ h).toMeasuredLattice.volume3 ((B.absorb_shift Λ h).stageFactor.lubMap w).pt.1 = w.mean2 :=
    (B.absorb_shift Λ h).stageFactor.height_map2 w
  rw [rebase_volume h ((B.absorb_shift Λ h).stageFactor.lubMap w).pt.2] at h1
  simp only [Fintype.card_unit, Nat.cast_one, one_mul] at h1
  rw [lubPoint_pt]
  linarith

private theorem lubPoint_mono {Λ₁ Λ₂ : B.T.Sub Unit} (h₁ : IsBoundedLattice B.T Λ₁) (h₂ : IsBoundedLattice B.T Λ₂) (hle : Λ₁ ≤ Λ₂)
    {w : M.F} (hw : (Set.range w.step).Finite) : (translateStagePoint h₁ w).pt.1 ≤ (translateStagePoint h₂ w).pt.1 := by
  have l₂ := isLUB_lubPoint_truncated h₂ hw (le_max_right (rowSchedule h₁) (rowSchedule h₂))
  refine (isLUB_lubPoint_truncated h₁ hw (le_max_left (rowSchedule h₁) (rowSchedule h₂))).2 ?_
  rintro _ ⟨β, rfl⟩
  refine le_trans ?_ (l₂.1 ⟨β, rfl⟩)
  have hX := B.T.tensorPow_mem (-max (rowSchedule h₁) (rowSchedule h₂)) _ (B.pure2 (w.step β)).1.1
  exact (AuxiliaryTheory.Closed2.shift_le_shift_iff (-β) ((B.T.C Unit).inf_mem (B.T.closure3 Unit h₁.1) hX)
    ((B.T.C Unit).inf_mem (B.T.closure3 Unit h₂.1) hX)).2 (inf_le_inf_right _ hle)

private theorem tensorPow_shift_inf_comm (t β E : ℝ) {Λ S : B.T.Sub Unit} (hΛ : Λ ∈ B.T.C Unit) (hS : S ∈ B.T.C Unit) :
    B.T.scale2 t (B.T.scale2 (-β) (Λ ⊓ B.T.scale2 (-(E + t)) S)) = B.T.scale2 (-β) (B.T.scale2 t Λ ⊓ B.T.scale2 (-E) S) := by
  have hX : Λ ⊓ B.T.scale2 (-(E + t)) S ∈ B.T.C Unit := (B.T.C Unit).inf_mem hΛ (B.T.tensorPow_mem _ S hS)
  rw [← AuxiliaryTheory.Closed2.shift_add5 _ _ hX, show t + -β = -β + t by ring, AuxiliaryTheory.Closed2.shift_add5 _ _ hX,
    AuxiliaryTheory.Closed2.shift_inf _ hΛ (B.T.tensorPow_mem _ S hS), ← AuxiliaryTheory.Closed2.shift_add5 _ _ hS, show t + -(E + t) = -E by ring]

private theorem lubPoint_tensorPow {Λ : B.T.Sub Unit} (h : IsBoundedLattice B.T Λ) (t : ℝ) (ht : IsBoundedLattice B.T (B.T.scale2 t Λ))
    {w : M.F} (hw : (Set.range w.step).Finite) : (translateStagePoint ht w).pt.1 = B.T.scale2 t (translateStagePoint h w).pt.1 := by
  obtain ⟨E, hE, hScheduleLeAdd⟩ : ∃ E, rowSchedule ht ≤ E ∧ rowSchedule h ≤ E + t :=
    ⟨rowSchedule ht + rowSchedule h + |t|, by linarith [boundShift_nonneg h, abs_nonneg t],
      by linarith [boundShift_nonneg ht, neg_abs_le t]⟩
  have lt := isLUB_lubPoint_truncated ht hw hE
  have l := isLUB_lubPoint_truncated h hw hScheduleLeAdd
  have hΛ := B.T.closure3 Unit h.1
  have hS : ∀ β, B.placeImage (w.step β) ∈ B.T.C Unit := fun β => (B.pure2 _).1.1
  have hf : ∀ β, B.T.scale2 (-β) (Λ ⊓ B.T.scale2 (-(E + t)) (B.placeImage (w.step β))) ∈ B.T.C Unit := fun β =>
    B.T.tensorPow_mem _ _ ((B.T.C Unit).inf_mem hΛ (B.T.tensorPow_mem _ _ (hS β)))
  have hU := B.T.closure3 Unit (translateStagePoint h w).pt.2
  have hU' := B.T.closure3 Unit (translateStagePoint ht w).pt.2
  apply le_antisymm
  · apply lt.2
    rintro _ ⟨β, rfl⟩
    dsimp only
    rw [← tensorPow_shift_inf_comm t β E hΛ (hS β)]
    exact (AuxiliaryTheory.Closed2.shift_le_shift_iff t (hf β) hU).2 (l.1 ⟨β, rfl⟩)
  · have h1 : (translateStagePoint h w).pt.1 ≤ B.T.scale2 (-t) (translateStagePoint ht w).pt.1 := by
      apply l.2
      rintro _ ⟨β, rfl⟩
      dsimp only
      have hb := lt.1 ⟨β, rfl⟩
      dsimp only at hb
      rw [← tensorPow_shift_inf_comm t β E hΛ (hS β)] at hb
      have e : B.T.scale2 (-t) (B.T.scale2 t (B.T.scale2 (-β) (Λ ⊓ B.T.scale2 (-(E + t)) (B.placeImage (w.step β))))) =
          B.T.scale2 (-β) (Λ ⊓ B.T.scale2 (-(E + t)) (B.placeImage (w.step β))) := by
        rw [← AuxiliaryTheory.Closed2.shift_add5 _ _ (hf β), neg_add_cancel, AuxiliaryTheory.Closed2.shift_zero (hf β)]
      rw [← e]
      exact (AuxiliaryTheory.Closed2.shift_le_shift_iff (-t) (B.T.tensorPow_mem _ _ (hf β)) hU').2 hb
    calc B.T.scale2 t (translateStagePoint h w).pt.1 ≤ B.T.scale2 t (B.T.scale2 (-t) (translateStagePoint ht w).pt.1) :=
          (AuxiliaryTheory.Closed2.shift_le_shift_iff t hU (B.T.tensorPow_mem _ _ hU')).2 h1
      _ = (translateStagePoint ht w).pt.1 := by
          rw [← AuxiliaryTheory.Closed2.shift_add5 _ _ hU', add_neg_cancel, AuxiliaryTheory.Closed2.shift_zero hU']

private theorem shiftOverlap_lubPoint_le {x x' : B.T.toMeasuredLattice.X} (hx : IsBoundedLattice B.T x.pt.1) (hx' : IsBoundedLattice B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) (r : ℝ) :
    ImportedChain.shiftOverlap (translateStagePoint hx w) (translateStagePoint hx' w) r ≤ ImportedChain.shiftOverlap x x' r := by
  have hShiftFst : ∀ A : B.T.L Unit, (ShiftValuedLattice.shift r A).1 = B.T.scale2 (-r) A.1 := fun A => by
    rw [B.T.tensorPowEqShift, neg_neg]
    rfl
  have h'' := closed_tensorPow hx' (-r)
  have h0 := closed_inf hx h''
  have hb : ShiftValuedLattice.shift r (translateStagePoint hx' w).pt = (translateStagePoint h'' w).pt :=
    Subtype.ext (by rw [hShiftFst, lubPoint_tensorPow hx' (-r) h'' hw])
  have hca : (translateStagePoint h0 w).pt ≤ (translateStagePoint hx w).pt := lubPoint_mono h0 hx inf_le_left hw
  have hcb : (translateStagePoint h0 w).pt ≤ (translateStagePoint h'' w).pt := lubPoint_mono h0 h'' inf_le_right hw
  have hValEq : ∀ A : B.T.L Unit, ValuedLattice.val A = B.T.toMeasuredLattice.volume3 A.1 := fun A => rfl
  unfold ImportedChain.shiftOverlap
  rw [hb]
  refine (ValuedLattice.rel_anti_right _ hcb).trans (le_of_eq ?_)
  simp only [ValuedLattice.rel]
  rw [inf_eq_right.2 hca]
  simp only [hValEq, Sublattice.coe_inf, volume_lubPoint, hShiftFst]
  ring

private theorem dist_lubPoint_le {x x' : B.T.toMeasuredLattice.X} (hx : IsBoundedLattice B.T x.pt.1) (hx' : IsBoundedLattice B.T x'.pt.1)
    {w : M.F} (hw : (Set.range w.step).Finite) : dist (translateStagePoint hx w) (translateStagePoint hx' w) ≤ dist x x' := by
  show ImportedChain.chainDist _ _ ≤ ImportedChain.chainDist _ _
  unfold ImportedChain.chainDist
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact MeasureTheory.setIntegral_mono_on
    ((ImportedChain.integrableOn_shiftOverlap _ _).add (ImportedChain.integrableOn_shiftOverlap _ _))
    ((ImportedChain.integrableOn_shiftOverlap _ _).add (ImportedChain.integrableOn_shiftOverlap _ _)) measurableSet_Ioi
    fun r _ => add_le_add (shiftOverlap_lubPoint_le hx hx' hw r) (shiftOverlap_lubPoint_le hx' hx hw r)

theorem dist_upperRay_le (h : IsBoundedLattice B.T n.pt.1) (h' : IsBoundedLattice B.T n'.pt.1) (hn : B.stageFactor.volume3 n = 0)
    (hn' : B.stageFactor.volume3 n' = 0) (z : M.F) : dist (upperRay B n z) (upperRay B n' z) ≤ dist n n' := by
  have hDistSetClosed : IsClosed {w : M.F | dist (translateStagePoint h w) (translateStagePoint h' w) ≤ dist n n'} :=
    isClosed_le (((translateWitt h).continuous.comp (B.absorb_shift _ h).stageFactor.lubContinuous).dist
      ((translateWitt h').continuous.comp (B.absorb_shift _ h').stageFactor.lubContinuous)) continuous_const
  have hClosureSubset := (hDistSetClosed.closure_subset_iff (s := {w : M.F | (Set.range w.step).Finite})).2
    fun w hw => dist_lubPoint_le h h' hw
  rw [Filtration2.dense_finite_step_range.closure_eq] at hClosureSubset
  rw [upperRay_of_closed h, upperRay_of_closed h']
  exact hClosureSubset (Set.mem_univ z.center2)

end ZetaTheory.ScalarExtensionEquiv
