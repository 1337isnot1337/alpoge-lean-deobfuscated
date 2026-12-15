/- Reading edition
Shows bounded theta relations are monotone in the bound, that the final growth function is
a computable growth function, and assembles all intermediate steps into computability of
the main bound.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.Vojta.T.TopLevelAssemblyOfImportedInputs

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open ArithmeticCore.V.Vojta ArithmeticCore.Specialization12

theorem thetaRelationsBounded_mono {g M s s' : ℕ} (hs : s ≤ s') (h : allThetaRelationsBounded g M s) : allThetaRelationsBounded g M s' := by
  have hb : ∀ {ι D : Type} {H : Set D} {F : ι → D → ℂ}, HasBoundedAlgebraicRelation3 s H F → HasBoundedAlgebraicRelation3 s' H F :=
    fun ⟨P, hP, hB, hPSpec⟩ => ⟨P, hP, ⟨hB.1.trans hs, hB.2.trans (Nat.pow_le_pow_right two_pos hs)⟩, hPSpec⟩
  exact ⟨fun a f => hb (h.1 a f), fun f f' => hb (h.2.1 f f'), fun E f => hb (h.2.2.1 E f),
    fun f c => hb (h.2.2.2 f c)⟩

theorem isGrowthFunction_jump_plus_sum (hT : QuantitativeInputs) (R : ℕ → ℕ) :
    Good fun b => sixfoldJumpGrowth b + ∑ j ∈ Finset.range (b + 1), R j := by
  refine ⟨fun a b hab => Nat.add_le_add (hT.2.1.1 hab) ?_, fun b => (hT.2.1.2 b).trans (Nat.le_add_right _ _)⟩
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

theorem computable_finalGrowth (hT : QuantitativeInputs) (hIndexJ : GrowthAmplificationComputable) {R : ℕ → ℕ} (hR : Computable R) :
    Computable (finalGrowth R) := by
  have hsum : Computable fun b => ∑ j ∈ Finset.range (b + 1), R j := by
    have h := Computable.nat_rec (f := fun b : ℕ => b) (g := fun _ => R 0)
      (h := fun _ (p : ℕ × ℕ) => p.2 + R (p.1 + 1)) Computable.id (Computable.const _)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hR.comp (Computable.succ.comp (Computable.fst.comp Computable.snd))))
    refine h.of_eq fun b => ?_
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.sum_range_succ, ← ih]
  have h₀ : Computable fun b => sixfoldJumpGrowth b + ∑ j ∈ Finset.range (b + 1), R j :=
    Primrec.nat_add.to_comp.comp hT.2.2.1 hsum
  rw [finalGrowth, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
  exact hIndexJ _ (hIndexJ _ (hIndexJ _ h₀))

theorem main_bound_computable_of_steps (hT : QuantitativeInputs) (hIndexJ : GrowthAmplificationComputable) (hInput56 : ModularFieldGenerated)
    (hRegular46 : UniformBoundLift) (hpres : PolynomialRelationLift) (hPairSelection2 : PairSelectionStep) (hcone : ConeDatumStep) (hCech3 : CechVanishingStep)
    (hBase71 : SpecializationLift) (hStepBound25 : WittLiftFromSpecialization) (hComposition : ConeConstruction) (hbelow : AssemblyStep) : MainBoundComputable := by
  intro M₁ M₂ R hL hR
  refine ⟨?_, computable_finalGrowth hT hIndexJ⟩
  have h₀ := isGrowthFunction_jump_plus_sum hT R
  have hR₀ : ∀ j, R j ≤ (fun b => sixfoldJumpGrowth b + ∑ i ∈ Finset.range (b + 1), R i) j := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
      (Nat.le_add_left _ _)
  have hT₀ : ∀ j, sixfoldJumpGrowth j ≤ (fun b => sixfoldJumpGrowth b + ∑ i ∈ Finset.range (b + 1), R i) j := fun _ =>
    Nat.le_add_right _ _
  unfold finalGrowth
  generalize (fun b => sixfoldJumpGrowth b + ∑ i ∈ Finset.range (b + 1), R i) = G₀ at h₀ hR₀ hT₀ ⊢
  have hH := h₀.jump2
  have hMono : ∀ G', (∀ b, G₀ b ≤ G' b) → IsAdmissibleGrowth G' := fun G' h => hT.2.2.2.2 G' fun b => (hT₀ b).trans (h b)
  have tt : HoldsAbove (jump2 G₀)^[99 ^ 0] IsAdmissibleGrowth := fun G' h => hMono G' fun b => (h₀.le_jump b).trans (by simpa using h b)
  have va : HoldsAbove (jump2 G₀)^[99 ^ 0] CechVanishingBound :=
    fun G' h => hCech3 _ G' ⟨h₀, fun b => by simpa using h b⟩ (hMono _ fun _ => le_rfl)
  have fa := hH.holds_above_succ_of_lift 0 fun _ h => hBase71 _ _ h (tt.at hH 0) (va.at hH 0)
  have pa := hH.holds_above_succ_of_lift 0 fun _ h => hPairSelection2 _ _ h (tt.at hH 0)
  have fn := hH.holds_above_succ_of_lift 1 fun _ h => hRegular46 _ _ h
  have pr := hH.holds_above_succ_of_lift 1 fun _ h => hpres hInput56 _ _ h (tt.at hH 1)
  have co := hH.holds_above_succ_of_lift 1 fun _ h => hcone _ _ h (tt.at hH 1) (pa.at hH 1)
  have hStep := hH.holds_above_succ_of_lift 1 fun _ h => hStepBound25 _ _ h (tt.at hH 1) (fa.at hH 1)
  have hle : ∀ b, G₀ b ≤ (jump2 G₀)^[99 ^ 2] b := fun b => by
    have h := hH.iterate_growth_le_tower (i := 1) (j := 99 ^ 2) (b := b) (b' := b) (by norm_num) le_rfl
    rw [Function.iterate_one] at h
    exact (h₀.le_jump b).trans h
  have re : IsUniformLevelBound M₂ (jump2 G₀)^[99 ^ 2] := fun g =>
    ⟨(hR g).1, fun M hM hd => thetaRelationsBounded_mono ((hR₀ _).trans (hle _)) ((hR g).2 M hM hd)⟩
  have li : Lift (jump2 G₀)^[99 ^ 2] (jump2^[3] G₀) := hH.lift_of_iterate_bound 2 fun b =>
    (hH.iterate_le_of_le_ninety_nine (i := 3) (by norm_num) b).trans
      (by simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h₀.jump_iterate_mono 2 1 b)
  exact hbelow hComposition M₁ M₂ _ _ li hL re (fn.at hH 2) (pr.at hH 2) (co.at hH 2) (hStep.at hH 2)

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
