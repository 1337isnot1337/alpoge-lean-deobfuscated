/- Reading edition
Constructs infinitely many disjoint copies of a finite coordinate set and derives
independence of each output from the base variable and remaining finitely many outputs.
-/

module
public import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2
@[expose] public section
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
open Locality
variable {Γ Δ Θ : Type}
theorem exists_pairwise_disjoint_swaps (I₁ A : Finset CoordSlot) : ∃ (σ : ℕ → RenamingGroup) (J : ℕ → Finset CoordSlot),
    (∀ i, isInvolutiveSwap (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose g J hIndexJ using exists_involutive_swap_disjoint I₁
  let R : ℕ → Finset CoordSlot := fun n => n.rec A fun _ S => S ∪ J S
  have mono : Monotone R := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  exact ⟨_, _, fun n => (hIndexJ (R n)).2, fun n => (hIndexJ _).1.mono_right (Finset.union_subset_union le_rfl
    (mono n.zero_le)), (pairwise_disjoint_on _).2 fun i j hij => ((hIndexJ _).1.mono_right
    Finset.subset_union_right).symm.mono_left (Finset.subset_union_right.trans (mono hij))⟩
theorem condIndep_pair_of_indep_determinedBy {V : SampleDomain → Θ} {Z : SampleDomain → Γ} {W : SampleDomain → Δ} (h : Indep W V) (hDataZ : determinedBy Z V) :
    condIndep V (pair2 Z W) Z := by
  have hA := prob_and_eq_mul_of_indep (Indep.mono h.symm (fun ω ω' e => Prod.ext e (hDataZ ω ω' e))
    (factors_through_self W) : Indep (pair2 V Z) W)
  refine ⟨h.2.1, Loc.pair2 (Loc.of_determined h.2.1 hDataZ) h.1, Loc.of_determined h.2.1 hDataZ, fun c ⟨z, w⟩ e => ?_⟩
  rcases eq_or_ne z e with rfl | hZEq12
  · have e1 : (prob fun ω => V ω = c ∧ pair2 Z W ω = (z, w) ∧ Z ω = z) = _ := (prob_congr fun ω => by
      simp only [pair2, Prod.mk.injEq]; tauto).trans (hA (fun p => p.1 = c ∧ p.2 = z) (· = w))
    have e2 : (prob fun ω => pair2 Z W ω = (z, w) ∧ Z ω = z) = _ := (prob_congr fun ω => by
      simp only [pair2, Prod.mk.injEq]; tauto).trans
      (prob_and_eq_mul_of_indep (Indep.mono h.symm hDataZ (factors_through_self W)) (· = z) (· = w))
    rw [e1, e2]; ring
  · have h0 : ∀ {p : SampleDomain → Prop}, (∀ ω, p ω → pair2 Z W ω = (z, w) ∧ Z ω = e) → prob p = 0 := fun hp =>
      prob_eq_zero fun ω h => hZEq12 ((Prod.ext_iff.1 (hp ω h).1).1.symm.trans (hp ω h).2)
    rw [h0 fun _ h => h.2, h0 fun _ h => h, zero_mul, mul_zero]
theorem condIndep_unit_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') :
    condIndep Z Z' fun _ => () := by
  refine ⟨h.1, h.2.1, Loc.comp h.1 fun _ => (), fun c z e => ?_⟩
  simp only [and_true]; rw [prob_eq_one fun _ => trivial, mul_one]; exact h.2.2 c z
def outsideOutputs (Z : SampleDomain → Γ) (W : ℕ → SampleDomain → Δ) (i N : ℕ) : SampleDomain → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  pair2 Z fun ω l => W l ω
theorem pair_determinedBy_outsideOutputs {Z : SampleDomain → Γ} {W : ℕ → SampleDomain → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    determinedBy (pair2 Z (W j)) (outsideOutputs Z W i N) := by
  exact fun ω ω' e => Prod.ext (Prod.ext_iff.1 e).1 (congrFun (Prod.ext_iff.1 e).2 ⟨j, hj, hi⟩)
theorem indep_outsideOutputs {Z : SampleDomain → Γ} {W : ℕ → SampleDomain → Δ}
    (h : ∀ i, Indep (W i) (pair2 Z fun ω (l : Fin i) => W l ω)) (i N : ℕ) :
    Indep (W i) (outsideOutputs Z W i N) := by
  have base : ∀ {N}, N ≤ i + 1 → Indep (W i) (outsideOutputs Z W i N) := fun _ =>
    Indep.mono (h i) (factors_through_self _) fun _ _ e => Prod.ext (Prod.ext_iff.1 e).1 (funext fun l =>
      congrFun (Prod.ext_iff.1 e).2 ⟨l, by omega⟩)
  induction N with | zero => exact base (Nat.zero_le _) | succ N ih => ?_
  by_cases hN : N + 1 ≤ i + 1; · exact base hN
  have hf : Indep (W N) (pair2 (W i) (outsideOutputs Z W i N)) := Indep.mono (h N) (factors_through_self _)
    fun _ _ e => Prod.ext (congrFun (Prod.ext_iff.1 e).2 ⟨i, by omega⟩)
      (Prod.ext (Prod.ext_iff.1 e).1
      (funext fun l => congrFun (Prod.ext_iff.1 e).2 ⟨l.1, by omega⟩))
  refine Indep.mono (Indep.box_assoc2 hf ih).2 (factors_through_self _) fun ω ω' e =>
    Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1 (funext fun l => ?_)
  by_cases hl : l.1 = N
  · exact show W l.1 ω = W l.1 ω' by rw [hl]; exact (Prod.ext_iff.1 e).1
  · exact congrFun (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2 ⟨l.1, by omega, l.2.2⟩
end AuxiliaryTheory.PrimeCoordinates.RenamingInvariance
