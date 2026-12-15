/- Reading edition
Splits jointly nondegenerate digit-valued variables into residue and quotient parts,
bounding failure probabilities by modulus ratios, and controls distances, entropy and the
nondegeneracy of the resulting sums.
-/

module
public import P.AuxiliaryBounds.R.ResidueDigitDecomposition
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability
public import P.AuxiliaryBounds.R.ResidueSplittingOfSummedVariables

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Split2

def pairFamily {q q' : σ → ℕ} (Z : SampleDomain → (α : σ) → ResidueVector D (q α)) (X' : SampleDomain → (α : σ) → ResidueVector D (q' α)) :
    (β : σ ⊕ σ) → SampleDomain → ResidueVector D (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem determinedBy_of_ker_eq2 {Γ Δ : Type} {A : SampleDomain → Γ} {B : SampleDomain → Δ} (h : Setoid.ker A = Setoid.ker B) :
    determinedBy B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem prob_mono13 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho

private theorem prob_or_le (A B : SampleDomain → Prop) : prob (fun o => A o ∨ B o) ≤ prob A + prob B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem prob_exists_le {ι : Type} [Fintype ι] (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i, A i o) ≤ ∑ i, prob (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold prob
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem repr_integerLift_apply2 (b : Module.Basis D ℤ O) {n : ℕ} (x : ResidueVector D n) (j : D) :
    b.repr (lift2 b x) j = ((x j).val : ℤ) := by
  unfold lift2
  rw [map_sum, Finsupp.finset_sum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

private theorem maxCoordAbs_integerLift_le2 (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n] (x : ResidueVector D n) :
    maxCoordAbs b (lift2 b x) ≤ n := by
  unfold maxCoordAbs
  refine Finset.sup_le fun j _ => ?_
  rw [repr_integerLift_apply2, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem exists_indep_local_pair (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : SampleDomain → (α : σ) → ResidueVector D (q α)) (X' : SampleDomain → (α : σ) → ResidueVector D (q' α)) (I I' : Finset CoordSlot),
      Disjoint I I' ∧ Uniform2 (pair2 Z X') ∧ determinedBy Z (restrictTo I) ∧ determinedBy (restrictTo I) Z ∧ determinedBy X' (restrictTo I') ∧
        determinedBy (restrictTo I') X' := by
  obtain ⟨Z, I, -, hNondeg33, hZDependsOnI⟩ := exists_disjoint_uniform_copy ((α : σ) → ResidueVector D (q α)) ∅
  obtain ⟨X', I', hd, hXPrimeNondeg, hXPrimeDependsOnIPrime⟩ := exists_disjoint_uniform_copy ((α : σ) → ResidueVector D (q' α)) I
  have hKerZEq : Setoid.ker Z = Setoid.ker (restrictTo I) := by rw [ker_restrict]; exact Locality.copySupport_is_iff_ker_eq_agreeOn.1 hZDependsOnI
  have kX : Setoid.ker X' = Setoid.ker (restrictTo I') := by rw [ker_restrict]; exact Locality.copySupport_is_iff_ker_eq_agreeOn.1 hXPrimeDependsOnIPrime
  exact ⟨Z, X', I, I', hd, nondegenerate_pair_iff.2 ⟨hNondeg33, hXPrimeNondeg, indep_of_disjoint_supports (Locality.dependsOn_of_copySupport_is hZDependsOnI)
    (Locality.dependsOn_of_copySupport_is hXPrimeDependsOnIPrime) hd⟩, determinedBy_of_ker_eq2 hKerZEq.symm, determinedBy_of_ker_eq2 hKerZEq,
    determinedBy_of_ker_eq2 kX.symm, determinedBy_of_ker_eq2 kX⟩

theorem nondegenerate_pairFamily {Z : SampleDomain → (α : σ) → ResidueVector D (q α)} {X' : SampleDomain → (α : σ) → ResidueVector D (q' α)}
    (h : Uniform2 (pair2 Z X')) : Uniform2 fun o β => pairFamily Z X' β o := by
  convert Locality.nondegenerate_comp_equiv h (Equiv.sumPiEquivProdPi fun β => ResidueVector D (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem nondegenerate_shiftByElement (b : Module.Basis D ℤ O) {Z : SampleDomain → (α : σ) → ResidueVector D (q α)}
    {X' : SampleDomain → (α : σ) → ResidueVector D (q' α)} (h : Uniform2 (pair2 Z X')) :
    Uniform2 fun o α => shiftByElement b (Z o α) (lift2 b (X' o α)) := by
  obtain ⟨hDataZ, -, hI⟩ := nondegenerate_pair_iff.1 h
  convert (Indep.shearMatrix hDataZ hI fun x : (α : σ) → ResidueVector D (q' α) =>
    Equiv.addRight fun α => coordReduce b (q α) (lift2 b (x α))).1 using 1
  funext o α
  rfl

private def sumIndexEquiv (m : ℕ) (Θ : σ ⊕ σ → Type) :
    ((β : σ ⊕ σ) → ZMod m × Θ β) ≃
      ((σ → ZMod m) × ((α : σ) → Θ (Sum.inl α))) × ((σ → ZMod m) × ((α : σ) → Θ (Sum.inr α))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem exists_residue_decomposition2 (b : Module.Basis D ℤ O) {m : ℕ} [NeZero m] (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {Z : SampleDomain → (α : σ) → ResidueVector D (q α)} {X' : SampleDomain → (α : σ) → ResidueVector D (q' α)}
    (hU : Uniform2 (pair2 Z X')) (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ AltLabels : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (AltLabels α)) (_ : ∀ α, DecidableEq (AltLabels α)) (_ : ∀ α, Nonempty (AltLabels α))
      (dec : (α : σ) → ZMod m × Θ α → ResidueVector D (q α)) (decAlt : (α : σ) → ZMod m × AltLabels α → ResidueVector D (q' α))
      (F F' : SampleDomain → σ → ZMod m) (Q : SampleDomain → (α : σ) → Θ α) (Q' : SampleDomain → (α : σ) → AltLabels α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (decAlt α)) ∧
        (∀ α e θ, ρ (lift2 b (dec α (e, θ))) = e) ∧ (∀ α e θ, ρ (lift2 b (decAlt α (e, θ))) = e) ∧
        Uniform2 (pair2 (pair2 F Q) (pair2 F' Q')) ∧
        (∀ α, prob (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) ∧
        ∀ α, prob (fun o => X' o α ≠ decAlt α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α := by
  have hUSpec := nondegenerate_pairFamily hU
  obtain ⟨I, hI⟩ := hUSpec.1
  have hind : Indep (fun o β => pairFamily Z X' β o) (fun _ : SampleDomain => ()) :=
    indep_of_disjoint_supports (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨fiberType, _, _, _, E, Q, dec, hinj, hDecodeLeft, hDecoderSpec, -, hb⟩ := exists_residue_digit_decomposition b ρ hρ (q := Sum.elim q q')
    (X := fun β => pairFamily Z X' β) hUSpec (Z := fun _ : SampleDomain => ()) ⟨∅, fun _ _ _ => rfl⟩ hind
    (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun α => fiberType (Sum.inl α), fun α => fiberType (Sum.inr α), fun α => inferInstance, fun α => inferInstance,
    fun α => inferInstance, fun α => inferInstance, fun α => inferInstance, fun α => inferInstance,
    fun α => dec (Sum.inl α), fun α => dec (Sum.inr α), fun o α => E (Sum.inl α) o, fun o α => E (Sum.inr α) o,
    fun o α => Q (Sum.inl α) o, fun o α => Q (Sum.inr α) o, fun α => hinj _, fun α => hinj _,
    fun α => hDecodeLeft _, fun α => hDecodeLeft _, Locality.nondegenerate_comp_equiv hDecoderSpec (sumIndexEquiv m fiberType),
    fun α => hb (Sum.inl α), fun α => hb (Sum.inr α)⟩

private theorem prob_residue_ne_le (b : Module.Basis D ℤ O) {m : ℕ} (ρ : O →+* ZMod m) {n : σ → ℕ} {Θ : σ → Type}
    {dec : (α : σ) → ZMod m × Θ α → ResidueVector D (n α)} (hDecodeLeft : ∀ α e θ, ρ (lift2 b (dec α (e, θ))) = e)
    {Z : SampleDomain → (α : σ) → ResidueVector D (n α)} {F : SampleDomain → σ → ZMod m} {Q : SampleDomain → (α : σ) → Θ α}
    (hDataZ : ∀ α, prob (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / n α) (α : σ) :
    prob (fun o => F o α ≠ ρ (lift2 b (Z o α))) ≤ (m : ℝ) / n α := by
  refine (prob_mono13 ?_).trans (hDataZ α)
  intro o ho he
  apply ho
  rw [he, hDecodeLeft]

section Basics2

variable {m : ℕ} [NeZero m] {Θ AltLabels : σ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
  [∀ α, Fintype (AltLabels α)] [∀ α, DecidableEq (AltLabels α)]

theorem isResidueApprox_pairFamily (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → ResidueVector D (q α)}
    {decAlt : (α : σ) → ZMod m × AltLabels α → ResidueVector D (q' α)} (hDecodeLeft : ∀ α e θ, ρ (lift2 b (dec α (e, θ))) = e)
    (hDecodeAltLeft : ∀ α e θ, ρ (lift2 b (decAlt α (e, θ))) = e) {Z : SampleDomain → (α : σ) → ResidueVector D (q α)}
    {X' : SampleDomain → (α : σ) → ResidueVector D (q' α)} {F F' : SampleDomain → σ → ZMod m} {Q : SampleDomain → (α : σ) → Θ α}
    {Q' : SampleDomain → (α : σ) → AltLabels α} (hU : Uniform2 (pair2 (pair2 F Q) (pair2 F' Q')))
    (hDataZ : ∀ α, prob (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, prob (fun o => X' o α ≠ decAlt α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    isResidueApprox ρ t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β)
      (fun β o => lift2 b (pairFamily Z X' β o)) := by
  obtain ⟨hPairFQ, hSecondNondeg3, hI⟩ := nondegenerate_pair_iff.1 hU
  have hP : Uniform2 (pair2 F F') := nondegenerate_pair_iff.2 ⟨Locality.nondegenerate_fst_of_pair hPairFQ, Locality.nondegenerate_fst_of_pair hSecondNondeg3,
    hI.mono (Locality.fst_factors_through_pair F Q) (Locality.fst_factors_through_pair F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert Locality.nondegenerate_comp_equiv hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · exact (prob_residue_ne_le b ρ hDecodeLeft hDataZ α).trans (ht α)
    · exact (prob_residue_ne_le b ρ hDecodeAltLeft hX α).trans (ht' α)

theorem prob_component_ne_residue_le (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    {dec : (α : σ) → ZMod m × Θ α → ResidueVector D (q α)} (hDecodeLeft : ∀ α e θ, ρ (lift2 b (dec α (e, θ))) = e)
    {Z : SampleDomain → (α : σ) → ResidueVector D (q α)} {F : SampleDomain → σ → ZMod m} {Q : SampleDomain → (α : σ) → Θ α}
    (hDataZ : ∀ α, prob (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (α : σ) :
    prob (fun o => F o α ≠ ρ (lift2 b (Z o α))) ≤ (m : ℝ) / q α :=
  prob_residue_ne_le b ρ hDecodeLeft hDataZ α

theorem dist_partitionElement_le2 {K : Type} [Field K] (W : EquivariantModel K) {Z : SampleDomain → (α : σ) → ResidueVector D (q α)}
    (hNondeg33 : Uniform2 Z) {dec : (α : σ) → ZMod m × Θ α → ResidueVector D (q α)} (hinj : ∀ α, Function.Injective (dec α))
    {F : SampleDomain → σ → ZMod m} {Q : SampleDomain → (α : σ) → Θ α} (hPairFQ : Uniform2 (pair2 F Q))
    (hDataZ : ∀ α, prob (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (partitionValue W Z) (partitionValue W (pair2 F Q)) ≤
      2 * hKBound6 (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → ResidueVector D (q α)))) := by
  set G : SampleDomain → (α : σ) → ResidueVector D (q α) := fun o α => dec α (F o α, Q o α) with hG
  have hKerPairEqKerG : Setoid.ker (pair2 F Q) = Setoid.ker G := by
    ext a c
    show (F a, Q a) = (F c, Q c) ↔ G a = G c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' : ∀ α, (F a α, Q a α) = (F c α, Q c α) := fun α => hinj α (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (Prod.mk.inj (e' α)).1, funext fun α => (Prod.mk.inj (e' α)).2⟩
  have hPartitionEq : partitionValue W (pair2 F Q) = partitionValue W G := by unfold partitionValue; rw [hKerPairEqKerG]
  rw [hPartitionEq]
  have hLocG : Loc G := hPairFQ.1.comp fun x : (σ → ZMod m) × ((α : σ) → Θ α) => fun α => dec α (x.1 α, x.2 α)
  have hr : ∀ Y : SampleDomain → (α : σ) → ResidueVector D (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → ResidueVector D (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine dist_partitionElement_le_of_prob_ne W hNondeg33.1 hLocG (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (prob_mono13 (B := fun o => ∃ α, Z o α ≠ dec α (F o α, Q o α)) fun o ho => ?_)
    ((prob_exists_le _).trans (Finset.sum_le_sum fun α _ => hDataZ α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => hc α)

theorem nondegenerate_sum_prob_bound (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) {dec : (α : σ) → ZMod m × Θ α → ResidueVector D (q α)}
    {decAlt : (α : σ) → ZMod m × AltLabels α → ResidueVector D (q' α)} (hDecodeLeft : ∀ α e θ, ρ (lift2 b (dec α (e, θ))) = e)
    (hDecodeAltLeft : ∀ α e θ, ρ (lift2 b (decAlt α (e, θ))) = e) {Z : SampleDomain → (α : σ) → ResidueVector D (q α)}
    {X' : SampleDomain → (α : σ) → ResidueVector D (q' α)} (hNondegPair16 : Uniform2 (pair2 Z X')) {F F' : SampleDomain → σ → ZMod m}
    {Q : SampleDomain → (α : σ) → Θ α} {Q' : SampleDomain → (α : σ) → AltLabels α} (hU : Uniform2 (pair2 (pair2 F Q) (pair2 F' Q')))
    (hDataZ : ∀ α, prob (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ (m : ℝ) / q α)
    (hX : ∀ α, prob (fun o => X' o α ≠ decAlt α (F' o α, Q' o α)) ≤ (m : ℝ) / q' α) :
    (Uniform2 fun o α => F o α + F' o α) ∧
      ∀ α, prob (fun o => F o α + F' o α ≠ ρ (lift2 b (shiftByElement b (Z o α) (lift2 b (X' o α))))) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (Fintype.card D : ℝ) * q' α / q α := by
  obtain ⟨hPairFQ, hSecondNondeg3, hI⟩ := nondegenerate_pair_iff.1 hU
  have hIndepF : Indep F' F :=
    (hI.mono (Locality.fst_factors_through_pair F Q) (Locality.fst_factors_through_pair F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.shearMatrix (Locality.nondegenerate_fst_of_pair hSecondNondeg3) hIndepF fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨hZNondeg2, -, hPairIndep⟩ := nondegenerate_pair_iff.1 hNondegPair16
  have hZCoordNondeg : Uniform2 fun o => Z o α := ((nondegenerate_family_iff (E := fun α o => Z o α)).1 hZNondeg2).1 α
  have hZIndepMappedXPrime : Indep (fun o => Z o α) (fun o => lift2 b (X' o α)) :=
    hPairIndep.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := prob_integerLift_shift_ne_le b hZCoordNondeg hZIndepMappedXPrime (B := q' α) fun o => maxCoordAbs_integerLift_le2 b (X' o α)
  have key : ∀ o, Z o α = dec α (F o α, Q o α) → X' o α = decAlt α (F' o α, Q' o α) →
      lift2 b (shiftByElement b (Z o α) (lift2 b (X' o α))) = lift2 b (Z o α) + lift2 b (X' o α) →
      F o α + F' o α = ρ (lift2 b (shiftByElement b (Z o α) (lift2 b (X' o α)))) := by
    intro o h1 h2 h3
    rw [h3, map_add, h1, h2, hDecodeLeft, hDecodeAltLeft]
  calc prob (fun o => F o α + F' o α ≠ ρ (lift2 b (shiftByElement b (Z o α) (lift2 b (X' o α)))))
      ≤ prob (fun o => (Z o α ≠ dec α (F o α, Q o α) ∨ X' o α ≠ decAlt α (F' o α, Q' o α)) ∨
          lift2 b (shiftByElement b (Z o α) (lift2 b (X' o α))) ≠ lift2 b (Z o α) + lift2 b (X' o α)) :=
        prob_mono13 fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := prob_or_le _ _
    _ ≤ _ := add_le_add (prob_or_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (hDataZ α) (hX α)) hw

end Basics2

theorem entropy_and_log_card_le {Z : SampleDomain → (α : σ) → ResidueVector D (q α)} (hDataZ : Uniform2 Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, (Fintype.card D : ℝ) * Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → ResidueVector D (q α))) ≤ S ^ 2 := by
  have hLogCardLeSSq : Real.log (Fintype.card ((α : σ) → ResidueVector D (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => Nat.cast_ne_zero.2 Fintype.card_ne_zero]
    calc ∑ α, Real.log ((Fintype.card (ResidueVector D (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by
            rw [show Fintype.card (ResidueVector D (q α)) = q α ^ Fintype.card D by
              simp [ResidueVector, Fintype.card_fun, ZMod.card], Nat.cast_pow, Real.log_pow]
            exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨hDataZ.H ▸ hLogCardLeSSq, hLogCardLeSSq⟩

end Split2
end ZeroEstimates.Field
