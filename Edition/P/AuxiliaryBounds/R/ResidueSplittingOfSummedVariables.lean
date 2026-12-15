/- Reading edition
Splits independent modular variables into residues modulo m and quotient digits, bounds
mismatch probabilities by m/q, controls the induced partition distance, and bounds entropy
and cardinality logarithms.
-/

module
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
public import P.AuxiliaryBounds.N.NeZeroForSumElim
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
public import P.AuxiliaryBounds.D.DigitSplittingIndependentLift

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace Split2

def sumPairFamily {q q' : σ → ℕ} (Z : SampleDomain → (α : σ) → ZMod (q α)) (X' : SampleDomain → (α : σ) → ZMod (q' α)) :
    (β : σ ⊕ σ) → SampleDomain → ZMod (Sum.elim q q' β)
  | Sum.inl α => fun o => Z o α
  | Sum.inr α => fun o => X' o α

variable {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem determinedBy_of_ker_eq {Γ Δ : Type} {A : SampleDomain → Γ} {B : SampleDomain → Δ} (h : Setoid.ker A = Setoid.ker B) :
    determinedBy B A := fun ω ω' e => by
  have e' : (Setoid.ker A) ω ω' := e
  rw [h] at e'
  exact e'

private theorem prob_mono {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho

private theorem prob_or_le_add (A B : SampleDomain → Prop) : prob (fun o => A o ∨ B o) ≤ prob A + prob B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

private theorem prob_exists_le_sum {ι : Type} [Fintype ι] (A : ι → SampleDomain → Prop) :
    prob (fun o => ∃ i, A i o) ≤ ∑ i, prob (A i) := by
  have e : {o | ∃ i, A i o} = ⋃ i ∈ (Finset.univ : Finset ι), {o | A i o} := by ext; simp
  unfold prob
  rw [e]
  exact measureReal_biUnion_finset_le _ _

private theorem residue_eq_of_val_eq {n m : ℕ} [NeZero m] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : f = ((z.val : ℕ) : ZMod m) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [h']
  push_cast
  simp

private theorem eq_cast_of_val_eq {n m : ℕ} [NeZero n] {z : ZMod n} {f : ZMod m} {k : ℕ}
    (h : ((z.val : ℕ) : ℤ) = ((f.val : ℕ) : ℤ) + (m : ℤ) * (k : ℤ)) : z = ((f.val + m * k : ℕ) : ZMod n) := by
  have h' : z.val = f.val + m * k := by exact_mod_cast h
  rw [← h', ZMod.natCast_zmod_val]

private theorem val_add_mul_lt {n m : ℕ} [NeZero m] (f : ZMod m) (k : Fin (n / m)) : f.val + m * (k : ℕ) < n := by
  have h1 := ZMod.val_lt f
  have h2 : (k : ℕ) + 1 ≤ n / m := k.isLt
  calc f.val + m * (k : ℕ) < m * ((k : ℕ) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (n / m) := Nat.mul_le_mul_left _ h2
    _ ≤ n := Nat.mul_div_le n m

private theorem digit_cast_injective {n m : ℕ} [NeZero m] {f f' : ZMod m} {k k' : Fin (n / m)}
    (h : ((f.val + m * (k : ℕ) : ℕ) : ZMod n) = ((f'.val + m * (k' : ℕ) : ℕ) : ZMod n)) : f = f' ∧ k = k' := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (val_add_mul_lt f k),
    Nat.mod_eq_of_lt (val_add_mul_lt f' k')] at h
  have hm : 0 < m := Nat.pos_of_neZero m
  have e1 : f.val = f'.val := by
    have := congrArg (· % m) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt f), Nat.mod_eq_of_lt (ZMod.val_lt f')] using this
  refine ⟨ZMod.val_injective _ e1, Fin.ext ?_⟩
  rw [e1] at h
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)

private def sumDigitEquiv (q q' : σ → ℕ) (m : ℕ) :
    ((β : σ ⊕ σ) → ZMod m × Fin (Sum.elim q q' β / m)) ≃
      ((σ → ZMod m) × ((α : σ) → Fin (q α / m))) × ((σ → ZMod m) × ((α : σ) → Fin (q' α / m))) where
  toFun g := ((fun α => (g (Sum.inl α)).1, fun α => (g (Sum.inl α)).2),
    (fun α => (g (Sum.inr α)).1, fun α => (g (Sum.inr α)).2))
  invFun p
    | Sum.inl α => (p.1.1 α, p.1.2 α)
    | Sum.inr α => (p.2.1 α, p.2.2 α)
  left_inv g := by funext β; cases β <;> rfl
  right_inv p := rfl

theorem exists_injective_variable_code (q q' : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] :
    ∃ (Z : SampleDomain → (α : σ) → ZMod (q α)) (X' : SampleDomain → (α : σ) → ZMod (q' α)) (I I' : Finset CoordSlot),
      Disjoint I I' ∧ Uniform2 (pair2 Z X') ∧ determinedBy Z (restrictTo I) ∧ determinedBy (restrictTo I) Z ∧ determinedBy X' (restrictTo I') ∧ determinedBy (restrictTo I') X' := by
  obtain ⟨Z, I, -, hNondeg33, hZUniform⟩ := exists_disjoint_uniform_copy ((α : σ) → ZMod (q α)) ∅
  obtain ⟨X', I', hd, hXLocal, hXUniform⟩ := exists_disjoint_uniform_copy ((α : σ) → ZMod (q' α)) I
  have hKerZEq : Setoid.ker Z = Setoid.ker (restrictTo I) := by rw [ker_restrict]; exact Locality.copySupport_is_iff_ker_eq_agreeOn.1 hZUniform
  have kX : Setoid.ker X' = Setoid.ker (restrictTo I') := by rw [ker_restrict]; exact Locality.copySupport_is_iff_ker_eq_agreeOn.1 hXUniform
  exact ⟨Z, X', I, I', hd, nondegenerate_pair_iff.2 ⟨hNondeg33, hXLocal, indep_of_disjoint_supports (Locality.dependsOn_of_copySupport_is hZUniform)
    (Locality.dependsOn_of_copySupport_is hXUniform) hd⟩, determinedBy_of_ker_eq hKerZEq.symm, determinedBy_of_ker_eq hKerZEq, determinedBy_of_ker_eq kX.symm,
    determinedBy_of_ker_eq kX⟩

theorem nondegenerate_sumPairFamily {Z : SampleDomain → (α : σ) → ZMod (q α)} {X' : SampleDomain → (α : σ) → ZMod (q' α)} (h : Uniform2 (pair2 Z X')) :
    Uniform2 fun o β => sumPairFamily Z X' β o := by
  convert Locality.nondegenerate_comp_equiv h (Equiv.sumPiEquivProdPi fun β => ZMod (Sum.elim q q' β)).symm using 1
  funext o β
  cases β <;> rfl

theorem nondegenerate_update_unimodular {Z : SampleDomain → (α : σ) → ZMod (q α)} {X' : SampleDomain → (α : σ) → ZMod (q' α)} (h : Uniform2 (pair2 Z X')) :
    Uniform2 fun o α => shift2 (fun o => Z o α) (lift2 fun o => X' o α) o := by
  obtain ⟨hDataZ, -, hI⟩ := nondegenerate_pair_iff.1 h
  convert (Indep.shearMatrix hDataZ hI fun x : (α : σ) → ZMod (q' α) =>
    Equiv.addRight fun α => (((x α).val : ℤ) : ZMod (q α))).1 using 1
  funext o α
  rfl

theorem exists_digit_split {Z : SampleDomain → (α : σ) → ZMod (q α)} {X' : SampleDomain → (α : σ) → ZMod (q' α)}
    (hU : Uniform2 (pair2 Z X')) {m : ℕ} [NeZero m] (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (F F' : SampleDomain → σ → ZMod m) (Q : SampleDomain → (α : σ) → Fin (q α / m)) (Q' : SampleDomain → (α : σ) → Fin (q' α / m)),
      Uniform2 (pair2 (pair2 F Q) (pair2 F' Q')) ∧
        (∀ α, prob (fun o => lift2 (fun o => Z o α) o ≠ lift2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q α) ∧
        ∀ α, prob (fun o => lift2 (fun o => X' o α) o ≠ lift2 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
          (m : ℝ) / q' α := by
  have hUSpec := nondegenerate_sumPairFamily hU
  obtain ⟨I, hI⟩ := hUSpec.1
  have hind : Indep (fun o β => sumPairFamily Z X' β o) (fun _ : SampleDomain => ()) :=
    indep_of_disjoint_supports (I := I) (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I)
  obtain ⟨E, Q, hEQSpec, -, hb⟩ := exists_independent_residue_decoder (q := Sum.elim q q') (X := fun β => sumPairFamily Z X' β) hUSpec
    (Z := fun _ : SampleDomain => ()) ⟨∅, fun _ _ _ => rfl⟩ hind (m := m) (fun β => by cases β <;> simp [hm, hm'])
  exact ⟨fun o α => (E (Sum.inl α) o), fun o α => (E (Sum.inr α) o), fun o α => Q (Sum.inl α) o,
    fun o α => Q (Sum.inr α) o, Locality.nondegenerate_comp_equiv hEQSpec (sumDigitEquiv q q' m), fun α => hb (Sum.inl α),
    fun α => hb (Sum.inr α)⟩

theorem digit_split_approx {Z : SampleDomain → (α : σ) → ZMod (q α)} {X' : SampleDomain → (α : σ) → ZMod (q' α)} {m : ℕ} [NeZero m]
    {F F' : SampleDomain → σ → ZMod m} {Q : SampleDomain → (α : σ) → Fin (q α / m)} {Q' : SampleDomain → (α : σ) → Fin (q' α / m)}
    (hU : Uniform2 (pair2 (pair2 F Q) (pair2 F' Q')))
    (hDataZ : ∀ α, prob (fun o => lift2 (fun o => Z o α) o ≠ lift2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, prob (fun o => lift2 (fun o => X' o α) o ≠ lift2 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α)
    {t : ℝ} (ht : ∀ α, (m : ℝ) / q α ≤ t) (ht' : ∀ α, (m : ℝ) / q' α ≤ t) :
    Bounds5 t (fun β => Sum.elim (fun α o => F o α) (fun α o => F' o α) β) (fun β => lift2 (sumPairFamily Z X' β)) := by
  obtain ⟨hPairFQ, hSecondNondeg3, hI⟩ := nondegenerate_pair_iff.1 hU
  have hP : Uniform2 (pair2 F F') := nondegenerate_pair_iff.2 ⟨Locality.nondegenerate_fst_of_pair hPairFQ, Locality.nondegenerate_fst_of_pair hSecondNondeg3,
    hI.mono (Locality.fst_factors_through_pair F Q) (Locality.fst_factors_through_pair F' Q')⟩
  refine ⟨?_, ?_⟩
  · convert Locality.nondegenerate_comp_equiv hP (Equiv.sumArrowEquivProdArrow σ σ (ZMod m)).symm using 1
    funext o β
    cases β <;> rfl
  · rintro (α | α)
    · refine (prob_mono ?_).trans ((hDataZ α).trans (ht α))
      intro o ho he
      apply ho
      show F o α = ((((Z o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact residue_eq_of_val_eq he
    · refine (prob_mono ?_).trans ((hX α).trans (ht' α))
      intro o ho he
      apply ho
      show F' o α = ((((X' o α).val : ℕ) : ℤ) : ZMod m)
      rw [Int.cast_natCast]
      exact residue_eq_of_val_eq he

theorem residue_mismatch_le {Z : SampleDomain → (α : σ) → ZMod (q α)} {m : ℕ} [NeZero m] {F : SampleDomain → σ → ZMod m}
    {Q : SampleDomain → (α : σ) → Fin (q α / m)}
    (hDataZ : ∀ α, prob (fun o => lift2 (fun o => Z o α) o ≠ lift2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (α : σ) :
    prob (fun o => F o α ≠ (fun (β : σ) (z : (α : σ) → ZMod (q α)) => (((z β).val : ℕ) : ZMod m)) α (Z o)) ≤
      (m : ℝ) / q α := by
  refine (prob_mono ?_).trans (hDataZ α)
  intro o ho he
  exact ho (residue_eq_of_val_eq he)

theorem dist_partition_digit_le {K : Type} [Field K] (W : EquivariantModel K) {Z : SampleDomain → (α : σ) → ZMod (q α)} (hNondeg33 : Uniform2 Z)
    {m : ℕ} [NeZero m] {F : SampleDomain → σ → ZMod m} {Q : SampleDomain → (α : σ) → Fin (q α / m)} (hPairFQ : Uniform2 (pair2 F Q))
    (hDataZ : ∀ α, prob (fun o => lift2 (fun o => Z o α) o ≠ lift2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (h₁ : ∑ α, (m : ℝ) / q α ≤ 1) :
    dist (partitionValue W Z) (partitionValue W (pair2 F Q)) ≤
      2 * hKBound6 (∑ α, (m : ℝ) / q α) (Real.log (Fintype.card ((α : σ) → ZMod (q α)))) := by
  set G : SampleDomain → (α : σ) → ZMod (q α) := fun o α => (((F o α).val + m * (Q o α : ℕ) : ℕ) : ZMod (q α)) with hG
  have hKerPairEq : Setoid.ker (pair2 F Q) = Setoid.ker G := by
    ext a b
    show (F a, Q a) = (F b, Q b) ↔ G a = G b
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      simp only [G, e.1, e.2]
    · intro e
      have e' := fun α => digit_cast_injective (congrFun e α)
      rw [Prod.mk.injEq]
      exact ⟨funext fun α => (e' α).1, funext fun α => (e' α).2⟩
  have hPartitionEq : partitionValue W (pair2 F Q) = partitionValue W G := by unfold partitionValue; rw [hKerPairEq]
  rw [hPartitionEq]
  have hLocG : Loc G := hPairFQ.1.comp fun x : (σ → ZMod m) × ((α : σ) → Fin (q α / m)) =>
    fun α => (((x.1 α).val + m * (x.2 α : ℕ) : ℕ) : ZMod (q α))
  have hr : ∀ Y : SampleDomain → (α : σ) → ZMod (q α), (Set.range Y).ncard ≤ Fintype.card ((α : σ) → ZMod (q α)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hs0 : 0 ≤ ∑ α, (m : ℝ) / q α := Finset.sum_nonneg fun _ _ => by positivity
  refine dist_partitionElement_le_of_prob_ne W hNondeg33.1 hLocG (hr Z) (hr G) hs0 h₁ ?_
  refine le_trans (prob_mono (B := fun o => ∃ α, lift2 (fun o => Z o α) o ≠
    lift2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) fun o ho => ?_)
    ((prob_exists_le_sum _).trans (Finset.sum_le_sum fun α _ => hDataZ α))
  by_contra hc
  push Not at hc
  exact ho (funext fun α => eq_cast_of_val_eq (hc α))

theorem sum_residues_nondegenerate_approx {Z : SampleDomain → (α : σ) → ZMod (q α)} {X' : SampleDomain → (α : σ) → ZMod (q' α)} (hNondegPair16 : Uniform2 (pair2 Z X'))
    {m : ℕ} [NeZero m] {F F' : SampleDomain → σ → ZMod m} {Q : SampleDomain → (α : σ) → Fin (q α / m)}
    {Q' : SampleDomain → (α : σ) → Fin (q' α / m)} (hU : Uniform2 (pair2 (pair2 F Q) (pair2 F' Q')))
    (hDataZ : ∀ α, prob (fun o => lift2 (fun o => Z o α) o ≠ lift2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α)
    (hX : ∀ α, prob (fun o => lift2 (fun o => X' o α) o ≠ lift2 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q' α) :
    (Uniform2 fun o α => F o α + F' o α) ∧
      ∀ α, prob (fun o => F o α + F' o α ≠ project2 m (lift2 (shift2 (fun o => Z o α) (lift2 fun o => X' o α))) o) ≤
        (m : ℝ) / q α + (m : ℝ) / q' α + (q' α : ℝ) / q α := by
  obtain ⟨hPairFQ, hSecondNondeg3, hI⟩ := nondegenerate_pair_iff.1 hU
  have hIndepF : Indep F' F :=
    (hI.mono (Locality.fst_factors_through_pair F Q) (Locality.fst_factors_through_pair F' Q')).symm
  refine ⟨?_, fun α => ?_⟩
  · convert (Indep.shearMatrix (Locality.nondegenerate_fst_of_pair hSecondNondeg3) hIndepF fun x => Equiv.addLeft x).1 using 1
    funext o
    rfl
  obtain ⟨hZNondeg2, -, hPairIndep⟩ := nondegenerate_pair_iff.1 hNondegPair16
  have hZCoordNondeg : Uniform2 fun o => Z o α := ((nondegenerate_family_iff (E := fun α o => Z o α)).1 hZNondeg2).1 α
  have hIndepZLift : Indep (fun o => Z o α) (lift2 fun o => X' o α) :=
    hPairIndep.mono (fun o o' e => congrFun e α) fun o o' e => by
      show (((X' o α).val : ℕ) : ℤ) = (((X' o' α).val : ℕ) : ℤ)
      rw [e]
  have hw := shift_wraparound_prob_le hZCoordNondeg hIndepZLift (m := (q' α : ℝ)) fun o => by
    show |(((((X' o α).val : ℕ) : ℤ) : ℝ))| ≤ (q' α : ℝ)
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt (X' o α)).le
  have key : ∀ o, lift2 (fun o => Z o α) o = lift2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) →
      lift2 (fun o => X' o α) o = lift2 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ) →
      lift2 (shift2 (fun o => Z o α) (lift2 fun o => X' o α)) o = lift2 (fun o => Z o α) o + lift2 (fun o => X' o α) o →
      F o α + F' o α = project2 m (lift2 (shift2 (fun o => Z o α) (lift2 fun o => X' o α))) o := by
    intro o h1 h2 h3
    simp only [project2]
    rw [h3, h1, h2]
    simp only [lift2]
    push_cast
    simp
  calc prob (fun o => F o α + F' o α ≠ project2 m (lift2 (shift2 (fun o => Z o α) (lift2 fun o => X' o α))) o)
      ≤ prob (fun o => (lift2 (fun o => Z o α) o ≠ lift2 (fun o => F o α) o + (m : ℤ) * ((Q o α : ℕ) : ℤ) ∨
          lift2 (fun o => X' o α) o ≠ lift2 (fun o => F' o α) o + (m : ℤ) * ((Q' o α : ℕ) : ℤ)) ∨
          lift2 (shift2 (fun o => Z o α) (lift2 fun o => X' o α)) o ≠ lift2 (fun o => Z o α) o + lift2 (fun o => X' o α) o) :=
        prob_mono fun o ho => by
          by_contra hc
          push Not at hc
          exact ho (key o hc.1.1 hc.1.2 hc.2)
    _ ≤ _ := prob_or_le_add _ _
    _ ≤ _ := add_le_add (prob_or_le_add _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (hDataZ α) (hX α)) hw

theorem mismatch_triangle {Γ : Type} (A B C : SampleDomain → Γ) :
    prob (fun o => A o ≠ C o) ≤ prob (fun o => A o ≠ B o) + prob (fun o => C o ≠ B o) := by
  refine le_trans (prob_mono (B := fun o => A o ≠ B o ∨ C o ≠ B o) fun o ho => ?_) (prob_or_le_add _ _)
  by_contra hc
  push Not at hc
  exact ho (hc.1.trans hc.2.symm)

theorem entropy_card_log_le {Z : SampleDomain → (α : σ) → ZMod (q α)} (hDataZ : Uniform2 Z) {S : ℝ} (hS : 0 ≤ S)
    (hq : ∀ α, Real.log (q α) ≤ S) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    H Z ≤ S ^ 2 ∧ Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
  have hLogCardLeSq : Real.log (Fintype.card ((α : σ) → ZMod (q α))) ≤ S ^ 2 := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun α _ => by simp [ZMod.card, NeZero.ne]]
    calc ∑ α, Real.log ((Fintype.card (ZMod (q α)) : ℕ) : ℝ) ≤ ∑ _α : σ, S :=
          Finset.sum_le_sum fun α _ => by rw [ZMod.card]; exact hq α
      _ = Fintype.card σ * S := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * S := mul_le_mul_of_nonneg_right hσ hS
      _ = S ^ 2 := (sq S).symm
  exact ⟨hDataZ.H ▸ hLogCardLeSq, hLogCardLeSq⟩

end Split2
end ZeroEstimates
