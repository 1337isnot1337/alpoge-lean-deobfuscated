/- Reading edition
Transfers nondegeneracy across fiber-equivalent maps of equal codomain cardinality, splits
prefix partition elements into box sums, and constructs a flat subcone decomposing the
split-prefix descent family.
-/

module

public import P.Zeta.B.BaseDigitsFlatSubcone
public import P.Zeta.P.PrefixResidueAndDigitDetermination
public import P.Zeta.C.CascadeBasicArithmeticAndDigitBounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison.SplitFamilyFlatCone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

theorem card_eq_of_nondegenerate_fiber_eq {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Uniform2 Z)
    (hZ' : Uniform2 Z') (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') [Nonempty Γ] : Fintype.card Γ = Fintype.card Δ := by
  obtain ⟨preimage, -⟩ := hDataZ.surjective (Classical.arbitrary Γ)
  have e1 := hDataZ.2 (Z preimage)
  have e2 := hZ'.2 (Z' preimage)
  have ev : (fun ω => Z ω = Z preimage) = fun ω => Z' ω = Z' preimage := funext fun ω => propext (h ω preimage)
  rw [ev, e2] at e1
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hΔ : (0 : ℝ) < Fintype.card Δ := by
    have : Nonempty Δ := ⟨Z' preimage⟩
    exact_mod_cast Fintype.card_pos
  have := e1
  rw [one_div, one_div, inv_inj] at this
  exact_mod_cast this.symm

theorem nondegenerate_of_fiber_eq_card_eq {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Uniform2 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : Uniform2 Z' := by
  classical
  let e := Fintype.equivOfCardEq hc
  refine Uniform2.of_same_fibers (Locality.nondegenerate_comp_equiv hDataZ e) fun ω ω' => ?_
  rw [e.injective.eq_iff]
  exact h ω ω'

theorem partition_prefix_eq_finsetBoxSum {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L} {Γ : ℕ → Type}
    [∀ i, Fintype (Γ i)] (Y : ∀ i, SampleDomain → Γ i) {n : ℕ} (hU : Uniform2 fun ω (i : Fin n) => Y i ω)
    {𝒦 : Set E.w.W.M.F} (h : FlatSubcone 𝒦) (hm : ∀ i < n, partitionValue E.w.W (Y i) ∈ 𝒦) :
    ∀ k ≤ n, partitionValue E.w.W (fun ω (i : Fin k) => Y i ω) = coneSum (Finset.range k) fun i => partitionValue E.w.W (Y i) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.range_zero, DigitPartitionGeometry.finsetBoxSum_empty, ← partitionElement_const (W := E.w.W) ()]
    exact partitionElement_eq_of_refines (fun _ _ _ => funext fun i => i.elim0) fun _ _ _ => rfl
  | succ k ih =>
    intro hk
    have hKLtN : k < n := hk
    let a : Fin n := ⟨k, hKLtN⟩
    have hs := Locality.nondegenerate_comp_equiv hU (Equiv.piSplitAt a fun i : Fin n => Γ i)
    obtain ⟨-, -, hI⟩ := (nondegenerate_pair_iff (E := Y k) (E' := fun ω (j : {j : Fin n // j ≠ a}) => Y j ω)).1 hs
    have hI' : AuxiliaryTheory.PrimeCoordinates.Indep (Y k) (fun ω (i : Fin k) => Y i ω) := by
      refine hI.mono (fun ω ω' e => e) fun ω ω' e => funext fun i => ?_
      have := congrFun e ⟨⟨i, by omega⟩, fun h' => by
        have := congrArg Fin.val h'
        simp [a] at this
        omega⟩
      exact this
    have hPartitionSuccEq : partitionValue E.w.W (fun ω (i : Fin (k + 1)) => Y i ω) =
        partitionValue E.w.W (pair2 (Y k) (fun ω (i : Fin k) => Y i ω)) := by
      refine partitionElement_eq_of_refines (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · have e' : (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω') := e
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
        funext i
        obtain ⟨i, hILtSucc⟩ := i
        rcases Nat.lt_succ_iff_lt_or_eq.1 hILtSucc with hi | hi
        · exact congrFun e2 ⟨i, hi⟩
        · subst hi
          exact e1
      · show (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω')
        refine Prod.ext ?_ (funext fun i => ?_)
        · exact congrFun e ⟨k, by omega⟩
        · exact congrFun e ⟨i, by omega⟩
    rw [hPartitionSuccEq, (partitionElement_pair_of_indep hI').1, Finset.range_add_one, FlatConeAbelSummation.finset_box_sum_insert_of_flat h Finset.notMem_range_self
      fun i hi => hm i (by simp at hi; omega), ih (by omega)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

theorem exists_flatSubcone_split_family (F : E.DescentStepData) {m : ℕ} (C : SampleDomain → Fin m)
    (hU : Uniform2 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : determinedBy C (fun ω => (F.X.V ω, F.X.A ω)))
    (hVADeterminedByHC : determinedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, FlatSubcone 𝒦 ∧ (∀ i < F.S.r, partitionValue E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, partitionValue E.w.W (F.X.H i) ∈ 𝒦) ∧ partitionValue E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, partitionValue E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = partitionValue E.w.W (F.X.δ j) ⊞₂ partitionValue E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, partitionValue E.w.W (fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))) =
        coneSum (Finset.range (j + 1)) (fun i => partitionValue E.w.W (F.X.δ i)) ⊞₂
          (coneSum (Finset.range F.S.r) (fun i => partitionValue E.w.W (F.X.H i)) ⊞₂ partitionValue E.w.W C) := by
  classical
  obtain ⟨rPred, hr⟩ : ∃ rPred, F.S.r = rPred + 1 := ⟨F.S.r - 1, by have := F.S.hOneLeR4; omega⟩
  have hj0 : rPred < F.S.r := by omega
  have u1 : Uniform2 (fun ω => (F.X.upper_companion (rPred + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine nondegenerate_of_fiber_eq_card_eq (Local2.ModularCascade.ControlData.nondegenerate_prefixMod_V_A F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [BaseDigitsFlatCone.reduction_eq_iff_congruent, BaseDigitsFlatCone.reduction_eq_iff_congruent]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have hDeltaVANondeg : Uniform2 (fun ω => ((fun i : Fin (rPred + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine nondegenerate_of_fiber_eq_card_eq u1 (fun ω ω' => ⟨fun e => Local2.ModularCascade.WeightedSupportSystem.delta_determinedBy_prefixMod F.X rPred hj0 ω ω' e,
      fun e => Local2.ModularCascade.WeightedSupportSystem.prefixMod_determinedBy_delta F.X rPred hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hVANondeg : Uniform2 (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((nondegenerate_pair_iff (E := F.X.upper_companion (rPred + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have hVAEqIff : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (Local2.ModularCascade.Construction3.H_determinedBy_V_A F.X ω ω' e) (hC ω ω' e),
      fun e => hVADeterminedByHC ω ω' e⟩
  have hcard := card_eq_of_nondegenerate_fiber_eq hVANondeg hU hVAEqIff
  have hTripleNondegenerate : Uniform2 (fun ω => ((fun i : Fin (rPred + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
    refine nondegenerate_of_fiber_eq_card_eq hDeltaVANondeg (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((hVAEqIff ω ω').1 e2)
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((hVAEqIff ω ω').2 e2)
    · simp only [Fintype.card_prod] at hcard ⊢
      rw [hcard]
  let Γ : Option (Fin (rPred + 1) ⊕ Fin F.S.r) → Type := fun o => match o with
    | none => Fin m
    | some (Sum.inl _) => ResidueVector E.w.D F.S.P
    | some (Sum.inr j) => ResidueVector E.w.D (F.S.carryModulus j)
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (Fin m))
    | some (Sum.inl _) => inferInstanceAs (Fintype (ResidueVector E.w.D F.S.P))
    | some (Sum.inr j) => inferInstanceAs (Fintype (ResidueVector E.w.D (F.S.carryModulus j)))
  let X : ∀ o, SampleDomain → Γ o := fun o => match o with
    | none => C
    | some (Sum.inl i) => F.X.δ i
    | some (Sum.inr j) => F.X.H j
  let e2 : ((Fin (rPred + 1) → ResidueVector E.w.D F.S.P) × ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.carryModulus j)) × Fin m) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.2
        | some (Sum.inl i) => t.1 i
        | some (Sum.inr j) => t.2.1 j
      invFun := fun g => (fun i => g (some (Sum.inl i)), fun j => g (some (Sum.inr j)), g none)
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | i | j <;> rfl }
  have hX : Uniform2 (fun ω o => X o ω) := by
    have h2 := Locality.nondegenerate_comp_equiv hTripleNondegenerate e2
    convert h2 using 1
    funext ω o
    rcases o with _ | i | j <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := TruncPartitionDecomp.exists_flatSubcone_of_nondegenerate (E := E) hX
  have hDeltaPartitionMem : ∀ i < rPred + 1, partitionValue E.w.W (F.X.δ i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inl ⟨i, hi⟩))
  have hHPartitionMem : ∀ i < F.S.r, partitionValue E.w.W (F.X.H i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inr ⟨i, hi⟩))
  have hCPartitionMem : partitionValue E.w.W C ∈ 𝒦 := hmem none
  obtain ⟨hDeltaNondegenerate, -, hI⟩ := (nondegenerate_pair_iff (E := fun ω (i : Fin (rPred + 1)) => F.X.δ i ω)
    (E' := fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))).1 hTripleNondegenerate
  obtain ⟨hHNondegenerate, -, hCoverAux⟩ := (nondegenerate_pair_iff (E := fun ω (j : Fin F.S.r) => F.X.H j ω) (E' := C)).1 hU
  have hDeltaFamilySpec := partition_prefix_eq_finsetBoxSum (E := E) (fun i => F.X.δ i) hDeltaNondegenerate h hDeltaPartitionMem
  have hHFamilySpec := partition_prefix_eq_finsetBoxSum (E := E) (fun i => F.X.H i) hHNondegenerate h hHPartitionMem
  refine ⟨𝒦, h, fun i hi => hDeltaPartitionMem i (by omega), hHPartitionMem, hCPartitionMem, fun j hj => ?_, fun j hj => ?_⟩
  · have hI1 : AuxiliaryTheory.PrimeCoordinates.Indep (F.X.δ j) (F.X.H j) :=
      hI.mono (fun ω ω' e => congrFun e ⟨j, by omega⟩) (fun ω ω' e => congrFun (Prod.ext_iff.1 e).1 ⟨j, hj⟩)
    exact (partitionElement_pair_of_indep hI1).1
  · have hI2 : AuxiliaryTheory.PrimeCoordinates.Indep (fun ω (i : Fin (j + 1)) => F.X.δ i ω)
        (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) :=
      hI.mono (fun ω ω' e => funext fun i => congrFun e ⟨i, by omega⟩) (fun ω ω' e => e)
    refine ((partitionElement_pair_of_indep hI2).1).trans ?_
    rw [hDeltaFamilySpec (j + 1) (by omega)]
    congr 1
    refine ((partitionElement_pair_of_indep hCoverAux).1).trans ?_
    rw [hHFamilySpec F.S.r le_rfl]

end ZetaTheory.ZeroDensityData2.DescentStepComparison.SplitFamilyFlatCone

end
