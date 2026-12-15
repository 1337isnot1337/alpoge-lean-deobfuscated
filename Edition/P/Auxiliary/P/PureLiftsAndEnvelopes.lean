/- Reading edition
Defines pure lifts from a valued lattice into a closed system and least upper bound
envelopes of filtrations, proving their membership, volume formulas, shift behaviour, and
distance comparisons.
-/

module
public import P.Auxiliary.H.HeightFunctionsOnClosedSystems
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace Filtration2
namespace Closed2

structure PureLift (T : Closed2) (𝔏 : Type) [CompleteValuedLattice 𝔏] where
  mass_eq_one : mass2 𝔏 = 1
  placeImage : 𝔏 →o T.toSubmoduleModel.Sub Unit
  pure : ∀ S, T.isIntegralSaturated (placeImage S)
  valFrobenius : ∀ S, T.growthRate (placeImage S) = val S

namespace PureLift
variable {T : Closed2}

theorem origin_mem_L : T.o ∈ T.L Unit := by simpa only [pow_unit] using T.base_mem_closed Unit
theorem origin_mem_C : T.o ∈ T.C Unit := T.closure3 Unit origin_mem_L
theorem origin_point : (ImportedChain.o : T.toMeasuredLattice.X).pt.1 = T.o := pow_unit T.o
theorem shift_coe (r : ℝ) (A : T.L Unit) : (ShiftValuedLattice.shift r A).1 = T.scale2 (-r) A.1 := by
  rw [T.tensorPowEqShift, neg_neg]; rfl
theorem rank_one2 : ShiftValuedLattice.rank (T.L Unit) = 1 := by
  show ((Fintype.card Unit : ℕ) : ℝ) = 1; simp
theorem point_ext {F G : T.toMeasuredLattice.X} (h : F.pt.1 = G.pt.1) : F = G := ImportedChain.ext (Subtype.ext h)
theorem volume_mono2 {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toMeasuredLattice.volume3 A ≤ T.toMeasuredLattice.volume3 B := ValuedLattice.val_mono (show (⟨A, hA⟩ : T.L ι) ≤ ⟨B, hB⟩ from h)
theorem shift_neg_shift {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.scale2 (-c) (T.scale2 c A) = A := by
  rw [← shift_add5 _ _ hA, neg_add_cancel, shift_zero hA]
theorem pairing_eq_inf (F G : T.toMeasuredLattice.X) (r : ℝ) :
    ImportedChain.shiftOverlap F G r = T.toMeasuredLattice.volume3 F.pt.1 - T.toMeasuredLattice.volume3 (F.pt.1 ⊓ T.scale2 (-r) G.pt.1) := by
  rw [ImportedChain.shiftOverlap, ValuedLattice.rel, ← shift_coe]; rfl
theorem pairing_eq_sup (F G : T.toMeasuredLattice.X) (r : ℝ) :
    ImportedChain.shiftOverlap F G r = T.toMeasuredLattice.volume3 (F.pt.1 ⊔ T.scale2 (-r) G.pt.1) - T.toMeasuredLattice.volume3 (T.scale2 (-r) G.pt.1) := by
  rw [ImportedChain.shiftOverlap, ValuedLattice.rel_eq_val_sup_sub, ← shift_coe]; rfl

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (P : T.PureLift 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem lift_mem_C (S : 𝔏) : P.placeImage S ∈ T.C Unit := (P.pure S).1
theorem lift_le_origin (S : 𝔏) : P.placeImage S ≤ T.o := pow_unit T.o ▸ (P.pure S).2.1
theorem lift_top2 : P.placeImage ⊤ = T.o := by
  have h := saturated_origin_pow_growth_rate (T := T) (ι := Unit)
  rw [← pow_unit T.o]
  refine isIntegralSaturated.eq_of_bound (P.pure ⊤) h.1 (P.pure ⊤).2.1 ?_
  rw [h.2, P.valFrobenius, show val (⊤ : 𝔏) = mass2 𝔏 from rfl, P.mass_eq_one]; simp
theorem lift_bot : P.placeImage ⊥ = ⊥ :=
  (isIntegralSaturated.eq_of_bound (saturated_bot_growth_rate (T := T) (ι := Unit)).1 (P.pure ⊥) bot_le
    (by rw [P.valFrobenius, CompleteValuedLattice.val_bot, (saturated_bot_growth_rate (T := T) (ι := Unit)).2])).symm

def IsEnvelope (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.scale2 (-β) (P.placeImage (s β))) n

theorem exists_envelope (hs : IsBoundedStep s) : ∃ n ∈ T.L Unit, P.IsEnvelope s n ∧ T.toMeasuredLattice.volume3 n = ∫ β, level2 s β := by
  have e : ∀ b, (T.growthRate (P.placeImage (s b)) - if b < 0 then ((Fintype.card Unit : ℕ) : ℝ) else 0) = level2 s b := fun b => by
    rw [P.valFrobenius, level2, Fintype.card_unit, Nat.cast_one, ← P.mass_eq_one]
  have anti : Antitone fun b => P.placeImage (s b) := P.placeImage.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, hc, hWitness⟩ := exists_lub_volume_eq_integral (fun b => P.pure (s b)) anti (by simpa only [e] using hs.integrable_profile)
  obtain ⟨a, ha⟩ := hs.low
  refine ⟨n, hn, isLUB_of_tensor_lub_of_top (fun b => P.pure (s b)) anti
    ⟨a, (congrArg P.placeImage ha).trans (P.lift_top2.trans (pow_unit T.o).symm)⟩ hc hn, ?_⟩
  simpa only [e] using hWitness

variable {P}
theorem IsEnvelope.le (h : P.IsEnvelope s n) (β : ℝ) : T.scale2 (-β) (P.placeImage (s β)) ≤ n := h.1 (mem_range_self β)
theorem IsEnvelope.le_of_bounds (h : P.IsEnvelope s n) {U : T.Sub Unit} (hU : ∀ β, T.scale2 (-β) (P.placeImage (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem IsEnvelope.app_mem (h : P.IsEnvelope s n) (hs : IsBoundedStep s) : n ∈ T.L Unit := by
  obtain ⟨m, hm, hj, -⟩ := P.exists_envelope hs
  rwa [IsLUB.unique h hj]
theorem IsEnvelope.mem_C (h : P.IsEnvelope s n) (hs : IsBoundedStep s) : n ∈ T.C Unit := T.closure3 _ (h.app_mem hs)
theorem IsEnvelope.volume3 (h : P.IsEnvelope s n) (hs : IsBoundedStep s) : T.toMeasuredLattice.volume3 n = ∫ β, level2 s β := by
  obtain ⟨m, -, hj, hWitness⟩ := P.exists_envelope hs
  rwa [IsLUB.unique h hj]
theorem IsEnvelope.mono (h : P.IsEnvelope s n) (h' : P.IsEnvelope s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.le_of_bounds fun β => ((shift_le_shift_iff _ (P.lift_mem_C _) (P.lift_mem_C _)).2 (P.placeImage.monotone (le β))).trans (h'.le β)

theorem IsEnvelope.scale2 (h : P.IsEnvelope s n) (hs : IsBoundedStep s) (c : ℝ) : P.IsEnvelope (fun β => s (β - c)) (T.scale2 (-c) n) := by
  obtain ⟨m, -, hm, -⟩ := P.exists_envelope (hs.sub2 c)
  have hn := h.mem_C hs
  have hShiftSpec := hm.mem_C (hs.sub2 c)
  suffices e : m = T.scale2 (-c) n by rwa [← e]
  refine le_antisymm (hm.le_of_bounds fun β => ?_) ?_
  · rw [show -β = -c + -(β - c) by ring, shift_add5 _ _ (P.lift_mem_C _)]
    exact (shift_le_shift_iff _ (T.tensorPow_mem _ _ (P.lift_mem_C _)) hn).2 (h.le _)
  · have : n ≤ T.scale2 c m := h.le_of_bounds fun β => by
      have := (shift_le_shift_iff c (T.tensorPow_mem _ _ (P.lift_mem_C _)) hShiftSpec).2 (hm.le (β + c))
      rwa [← shift_add5 _ _ (P.lift_mem_C _), add_sub_cancel_right, show c + -(β + c) = -β by ring] at this
    exact ((shift_le_shift_iff _ hn (T.tensorPow_mem _ _ hShiftSpec)).2 this).trans_eq (shift_neg_shift hShiftSpec c)

theorem IsEnvelope.sup2 (h : P.IsEnvelope s n) (h' : P.IsEnvelope s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.IsEnvelope (fun β => s β ⊔ s' β) (n ⊔ n') := by
  constructor
  · rintro _ ⟨β, rfl⟩
    rcases cmp β with c | c
    · exact (sup_eq_right.2 c ▸ h'.le β).trans le_sup_right
    · exact (sup_eq_left.2 c ▸ h.le β).trans le_sup_left
  · intro U hU
    have mono := fun {a b : 𝔏} (e : a ≤ b) β => (shift_le_shift_iff (-β) (P.lift_mem_C a) (P.lift_mem_C b)).2 (P.placeImage.monotone e)
    exact sup_le (h.le_of_bounds fun β => (mono le_sup_left β).trans (hU (mem_range_self β)))
      (h'.le_of_bounds fun β => (mono le_sup_right β).trans (hU (mem_range_self β)))

theorem IsEnvelope.exists_point_of_bounded (h : P.IsEnvelope s n) (hs : IsBoundedStep s) : ∃ F : T.toMeasuredLattice.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.exists_radius_bounds
  refine Closed2.exists_point_of_bounded (h.app_mem hs) (φ := R) ⟨?_, h.le_of_bounds fun β => ?_⟩
  · have := h.le (-R)
    rwa [neg_neg, low _ le_rfl, P.lift_top2] at this
  · rcases le_total β R with hβ | hβ
    · exact ((shift_le_shift_iff _ (P.lift_mem_C _) origin_mem_C).2 (P.lift_le_origin _)).trans
        (shift_antitone (neg_le_neg hβ) origin_mem_C)
    · rw [high _ hβ, P.lift_bot, shift_bot]; exact bot_le

theorem envelope_zero : P.IsEnvelope (0 : Filtration2 𝔏).step T.o := by
  constructor
  · rintro _ ⟨β, rfl⟩
    dsimp only
    rw [zero_step]
    split_ifs with hβ
    · rw [P.lift_top2]; exact T.pow_le_pow_of_le _ (neg_nonneg.2 hβ) _ origin_mem_C
    · rw [P.lift_bot, shift_bot]; exact bot_le
  · intro U hU
    have := hU (mem_range_self (0 : ℝ))
    simpa only [zero_step, le_refl, ↓reduceIte, P.lift_top2, neg_zero, shift_zero origin_mem_C] using this

variable {y y' : Filtration2 𝔏} {F G : T.toMeasuredLattice.X}

theorem IsEnvelope.pairing_le (h : P.IsEnvelope y.step F.pt.1) (h' : P.IsEnvelope y'.step G.pt.1) (hy : IsBoundedStep y.step)
    (hy' : IsBoundedStep y'.step) (r : ℝ) : ImportedChain.shiftOverlap F G r ≤ Filtration2.shiftOverlap y y' r := by
  have hm := h'.scale2 hy' r
  obtain ⟨k, hk, hj, hWitness⟩ := P.exists_envelope (hy.inf2 (hy'.sub2 r))
  have le : k ≤ F.pt.1 ⊓ T.scale2 (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono hm fun _ => inf_le_right)
  have := volume_mono2 hk ((T.L Unit).inf_mem F.pt.2 (shift_mem_lattice _ G.pt.2)) le
  rw [pairing_eq_inf, h.volume3 hy, Filtration2.shiftOverlap, hy.integral_rel_inf (hy'.sub2 r)]
  linarith

theorem IsEnvelope.pairing_eq_of_comparable (h : P.IsEnvelope y.step F.pt.1) (h' : P.IsEnvelope y'.step G.pt.1) (hy : IsBoundedStep y.step)
    (hy' : IsBoundedStep y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    ImportedChain.shiftOverlap F G r = Filtration2.shiftOverlap y y' r := by
  have hm := h'.scale2 hy' r
  have hsup := h.sup2 hm fun β => cmp β (β - r)
  rw [pairing_eq_sup, hsup.volume3 (hy.sup2 (hy'.sub2 r)), hm.volume3 (hy'.sub2 r), Filtration2.shiftOverlap,
    hy.integral_rel_sup (hy'.sub2 r)]

theorem IsEnvelope.dist_le2 (h : P.IsEnvelope y.step F.pt.1) (h' : P.IsEnvelope y'.step G.pt.1) (hy : IsBoundedStep y.step)
    (hy' : IsBoundedStep y'.step) : dist F G ≤ dist y y' := by
  rw [ImportedChain.dist_eq_sqrt_shiftOverlap, Filtration2.dist_eq_sqrt_shiftOverlap]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono
    ((ImportedChain.integrableOn_pair F G).add (ImportedChain.integrableOn_pair G F)) ((hy.integrableOn_pair hy').add
    (hy'.integrableOn_pair hy)) fun r => add_le_add (h.pairing_le h' hy hy' r) (h'.pairing_le h hy' hy r)) zero_le_two)

theorem IsEnvelope.dist_eq2 (h : P.IsEnvelope y.step F.pt.1) (h' : P.IsEnvelope y'.step G.pt.1) (hy : IsBoundedStep y.step)
    (hy' : IsBoundedStep y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  rw [ImportedChain.dist_eq_sqrt_shiftOverlap, Filtration2.dist_eq_sqrt_shiftOverlap]
  simp only [h.pairing_eq_of_comparable h' hy hy' cmp, h'.pairing_eq_of_comparable h hy' hy fun a b => (cmp b a).symm]

theorem IsEnvelope.dist_origin (h : P.IsEnvelope y.step F.pt.1) (hy : IsBoundedStep y.step) : dist F ImportedChain.o = norm2 y := by
  have h0 : P.IsEnvelope (0 : Filtration2 𝔏).step (ImportedChain.o : T.toMeasuredLattice.X).pt.1 := by rw [origin_point]; exact envelope_zero
  exact h.dist_eq2 h0 hy zero_bounded.toBoundedStep fun a b => by rw [zero_step]; split_ifs <;> simp

variable (P) in
theorem exists_continuous_lub_map : ∃ lubMap : Filtration2 𝔏 → T.toMeasuredLattice.X, Continuous lubMap ∧
    ∀ y : Filtration2 𝔏, (range y.step).Finite → P.IsEnvelope y.step (lubMap y).pt.1 := by
  let S := {y : Filtration2 𝔏 | (range y.step).Finite}
  have ex : ∀ y : S, ∃ F : T.toMeasuredLattice.X, P.IsEnvelope y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.exists_envelope (boundedStep_of_finite_range y.2)
    obtain ⟨F, hF⟩ := hn.exists_point_of_bounded (boundedStep_of_finite_range y.2)
    exact ⟨F, hF ▸ hn⟩
  choose f hf using ex
  have hLipschitz : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [NNReal.coe_one, one_mul]
    exact (hf y).dist_le2 (hf y') (boundedStep_of_finite_range y.2) (boundedStep_of_finite_range y'.2)
  have hValUniformInducing := isUniformInducing_val S
  have hCoeDenseRange : DenseRange ((↑) : S → Filtration2 𝔏) := by rw [DenseRange, Subtype.range_coe]; exact dense_finite_range
  refine ⟨(hValUniformInducing.isDenseInducing hCoeDenseRange).extend f,
    (uniformContinuous_uniformly_extend hValUniformInducing hCoeDenseRange hLipschitz.uniformContinuous).continuous, fun y hy => ?_⟩
  have e := uniformly_extend_of_ind hValUniformInducing hCoeDenseRange hLipschitz.uniformContinuous ⟨y, hy⟩
  exact (congrArg (fun F : T.toMeasuredLattice.X => P.IsEnvelope y.step F.pt.1) e).mpr (hf ⟨y, hy⟩)

end PureLift
end Closed2
end AuxiliaryTheory
