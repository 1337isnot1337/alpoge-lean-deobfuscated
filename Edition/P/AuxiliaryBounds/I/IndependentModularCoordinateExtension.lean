/- Reading edition
Extends a nondegenerate modular family by a coordinate approximating an independent
integer lift with error at most m/N while preserving existing error bounds.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

theorem exists_modular_extension_of_indep {σ Γ : Type} [Fintype σ] [DecidableEq σ] {Z : SampleDomain → Γ} (hDataZ : Loc Z) {N m : ℕ} [NeZero N]
    [NeZero m] (hm : m ≤ N) {X : SampleDomain → ZMod N} (hX : Uniform2 X) (hXZ : Indep X Z) {V : σ → SampleDomain → ℤ}
    (hV : ∀ β, determinedBy (V β) Z) {E : σ → SampleDomain → ZMod m} (hE : Uniform2 (fun ω β => E β ω)) :
    ∃ E' : Option σ → SampleDomain → ZMod m, Uniform2 (fun ω α => E' α ω) ∧
      (∀ β, prob (fun ω => E' (some β) ω ≠ project2 m (V β) ω) ≤ prob (fun ω => E β ω ≠ project2 m (V β) ω)) ∧
      prob (fun ω => E' none ω ≠ project2 m (lift2 X) ω) ≤ m / N := by
  classical
  set jointE : SampleDomain → (σ → ZMod m) := fun ω β => E β ω with hLimit
  obtain ⟨I, hISpec, hXI⟩ := Locality.exists_common_dependence hDataZ hX.1
  have hci : condIndep Z jointE Z := by
    refine ⟨hDataZ, hE.1, hDataZ, fun c z e => ?_⟩
    by_cases hce : c = e
    · subst hce
      have h1 : prob (fun ω => Z ω = c ∧ jointE ω = z ∧ Z ω = c) = prob (fun ω => jointE ω = z ∧ Z ω = c) :=
        Locality.prob_congr fun ω => ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2⟩⟩
      have h2 : prob (fun ω => Z ω = c ∧ Z ω = c) = prob (fun ω => Z ω = c) :=
        Locality.prob_congr fun ω => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
      rw [h1, h2, mul_comm]
    · have h1 : prob (fun ω => Z ω = c ∧ jointE ω = z ∧ Z ω = e) = 0 :=
        Locality.prob_eq_zero fun ω h => hce (h.1.symm.trans h.2.2)
      have h2 : prob (fun ω => Z ω = c ∧ Z ω = e) = 0 :=
        Locality.prob_eq_zero fun ω h => hce (h.1.symm.trans h.2)
      rw [h1, h2, zero_mul, zero_mul]
  obtain ⟨g, I₁, hd, hIndexSpec, hDetermined⟩ := hci.exists_renaming_of_fiberCount_eq (fun _ _ h => h) hISpec
  set E₁ : SampleDomain → (σ → ZMod m) := rename2 g jointE with hWithin
  have hT : Indep (restrictTo I₁) (pair2 X Z) :=
    indep_of_disjoint_supports (Locality.restrict_dependsOn I₁)
      (by simpa using Locality.pair_dependsOn_support hXI hISpec) hd.symm
  have hIndepXPair : Indep X (pair2 (restrictTo I₁) Z) := (Indep.box_assoc2 hT hXZ).2
  have hIndepXEOne : Indep X E₁ :=
    hIndepXPair.mono (Locality.factors_through_self X) fun ω ω' h => hDetermined ω ω' (by
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩)
  have hEOneNondeg : Uniform2 E₁ := hE.rename2 g
  have hgV : ∀ β, rename2 g (V β) = V β := fun β => funext fun ω =>
    hV β _ _ (congrFun hIndexSpec ω)
  obtain ⟨ExponentVector, Q, hPairEQNondeg, hIndepPairEOne, hsplit⟩ := exists_splitting_of_ker_le_range hm hX hIndepXEOne
  have hENondeg : Uniform2 ExponentVector := Locality.nondegenerate_fst_of_pair hPairEQNondeg
  have hIndepEEOne : Indep ExponentVector E₁ := hIndepPairEOne.mono (Locality.fst_factors_through_pair ExponentVector Q) (Locality.factors_through_self E₁)
  have hPairEEOneNondeg : Uniform2 (pair2 ExponentVector E₁) := nondegenerate_pair_iff.2 ⟨hENondeg, hEOneNondeg, hIndepEEOne⟩
  refine ⟨fun α ω => Option.elim α (ExponentVector ω) (fun β => E₁ ω β), ?_, fun β => ?_, ?_⟩
  · have h := Locality.nondegenerate_comp_equiv hPairEEOneNondeg (Equiv.piOptionEquivProd (β := fun _ => ZMod m)).symm
    convert h using 2 with ω
    funext α
    cases α <;> rfl
  ·
    have hloc : Loc (fun ω => E β ω ≠ project2 m (V β) ω) :=
      (Loc.pair2 (hE.1.comp fun t => t β) (hDataZ.of_determined (hV β))).comp fun p : ZMod m × ℤ => p.1 ≠ (p.2 : ZMod m)
    have : (fun ω => (Option.elim (some β) (ExponentVector ω) fun β => E₁ ω β) ≠ project2 m (V β) ω) =
        rename2 g (fun ω => E β ω ≠ project2 m (V β) ω) := by
      funext ω
      simp only [Option.elim_some, hWithin, rename2, Function.comp_apply, project2, hLimit]
      rw [show V β (g.1.symm ω) = V β ω from congrFun (hgV β) ω]
    rw [this, prob_rename g hloc]
  ·
    refine le_trans (MeasureTheory.measureReal_mono fun ω (hω : ExponentVector ω ≠ project2 m (lift2 X) ω) => ?_) hsplit
    intro h
    apply hω
    simp only [project2, lift2] at h ⊢
    rw [h]
    push_cast
    simp

end ZeroEstimates
