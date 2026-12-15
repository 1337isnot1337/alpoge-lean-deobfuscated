/- Reading edition
Defines bounded coordinate dependence and exponential cardinality bounds and proves
composition rules for functions, products, and disjoint sums.
-/

module
public import Q.AdditionalResults.T.TensorRestrictionFunctionals

@[expose] public section

namespace FiniteConstructions
open Finset TensorRestrictions
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
scoped instance (priority := 100000) piFintype {ι : Type} {α : ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)] : Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b => propDecidable (a = b)) _ _

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α : Type} {A A' S S' : ℕ}

def DependsOnAtMost (A : ℕ) (φ : (Λ → W) → α) : Prop :=
  ∃ s : Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y

lemma DependsOnAtMost.mono {φ : (Λ → W) → α} (h : DependsOnAtMost A φ) (hA : A ≤ A') : DependsOnAtMost A' φ :=
  h.imp fun _ h => ⟨h.1.trans hA, h.2⟩
lemma DependsOnAtMost.of_dist_le2 [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    DependsOnAtMost A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y H => congrArg ψ <| funext fun i =>
    H _ (mem_image_of_mem _ (mem_univ _))⟩
lemma DependsOnAtMost.one2 (i : Λ) (ψ : W → α) : DependsOnAtMost 1 fun x => ψ (x i) :=
  DependsOnAtMost.of_dist_le2 (fun _ : Unit => i) (fun w => ψ (w ())) (by simp)
lemma DependsOnAtMost.eq_zero_of_zsmul_eq_zero {β γ} {φ : (Λ → W) → α} {ψ : (Λ → W) → β} (h : DependsOnAtMost A φ) (h' : DependsOnAtMost A' ψ)
    (g : α → β → γ) : DependsOnAtMost (A + A') fun x => g (φ x) (ψ x) := by
  obtain ⟨s, h1, h2⟩ := h; obtain ⟨t, hTBound, hTRelation⟩ := h'
  exact ⟨s ∪ t, (card_union_le ..).trans (by omega), fun x y H => by
    simp only [h2 x y fun i hi => H i (mem_union_left _ hi),
      hTRelation x y fun i hi => H i (mem_union_right _ hi)]⟩
lemma DependsOnAtMost.const (a : α) : DependsOnAtMost A fun _ : Λ → W => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
lemma DependsOnAtMost.coord3 (i : Λ) : DependsOnAtMost 1 fun x : Λ → W => x i := DependsOnAtMost.one2 i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma pow_mono_exponent (h : c ≤ c') : z ^ c ≤ z ^ c' := Nat.pow_le_pow_right (by have := hz.out; omega) h
lemma add_le_pow_add_succ {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := pow_mono_exponent (z := z) (c.le_add_right c'); have := pow_mono_exponent (z := z) (c'.le_add_left c)
  have := hz.out
  rw [pow_succ]; nlinarith
lemma mul_le_pow_add {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
lemma self_le_pow_self (a : ℕ) : a ≤ z ^ a := (Nat.lt_pow_self hz.out).le

def Condition (z c : ℕ) (ι : Type) [Fintype ι] : Prop := Fintype.card ι ≤ z ^ c
lemma Condition.constantLift (ι : Type) [Fintype ι] : Condition z (Fintype.card ι) ι := self_le_pow_self _
lemma Condition.fin : Condition z 1 (Fin z) := by simp [Condition]
lemma Condition.abelianProd [Fintype ι] [Fintype α] (h : Condition z c ι) (h' : Condition z c' α) : Condition z (c + c') (ι × α) := by
  simpa [Condition] using mul_le_pow_add h h'
lemma Condition.sum2 [Fintype ι] [Fintype α] (h : Condition z c ι) (h' : Condition z c' α) :
    Condition z (c + c' + 1) (ι ⊕ α) := by simpa [Condition] using add_le_pow_add_succ h h'
lemma Condition.mono [Fintype ι] (h : Condition z c ι) (h' : c ≤ c') : Condition z c' ι := le_trans h (pow_mono_exponent h')

end
end FiniteConstructions
