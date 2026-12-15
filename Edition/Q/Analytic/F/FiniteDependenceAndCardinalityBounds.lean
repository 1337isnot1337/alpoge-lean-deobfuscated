/- Reading edition
Defines finite coordinate dependence for functions on product spaces and exponential
cardinality bounds on finite types, establishing monotonicity and closure under constants,
compositions, sums, and products.
-/

module
public import Q.Analytic.T.TensorRestrictionsAndAsymptoticSpectrum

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
  let ⟨s, hs, h⟩ := h; ⟨s, hs.trans hA, h⟩
lemma DependsOnAtMost.of_dist_le2 [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    DependsOnAtMost A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y h => congrArg ψ (funext fun i => h _ (by simp))⟩
lemma DependsOnAtMost.one2 (i : Λ) (ψ : W → α) : DependsOnAtMost 1 fun x => ψ (x i) :=
  DependsOnAtMost.of_dist_le2 (fun _ : Unit => i) (fun y => ψ (y ())) le_rfl
lemma DependsOnAtMost.eq_zero_of_zsmul_eq_zero {β γ} {φ : (Λ → W) → α} {ψ : (Λ → W) → β} (h : DependsOnAtMost A φ) (h' : DependsOnAtMost A' ψ)
    (g : α → β → γ) : DependsOnAtMost (A + A') fun x => g (φ x) (ψ x) :=
  let ⟨s, hs, h⟩ := h; let ⟨t, ht, h'⟩ := h'
  ⟨s ∪ t, (card_union_le s t).trans (by omega), fun x y e => congrArg₂ g
    (h x y fun i m => e i (mem_union_left t m)) (h' x y fun i m => e i (mem_union_right s m))⟩
lemma DependsOnAtMost.const (a : α) : DependsOnAtMost A fun _ : Λ → W => a :=
  ⟨∅, by simp, fun _ _ _ => rfl⟩
lemma DependsOnAtMost.coord3 (i : Λ) : DependsOnAtMost 1 fun x : Λ → W => x i :=
  DependsOnAtMost.one2 i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma pow_mono_exponent (h : c ≤ c') : z ^ c ≤ z ^ c' :=
  Nat.pow_le_pow_right (by linarith [hz.out]) h
lemma add_le_pow_add_succ {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := h.trans (pow_mono_exponent (Nat.le_add_right c c'))
  have := h'.trans (pow_mono_exponent (Nat.le_add_left c' c))
  rw [pow_succ]
  nlinarith [hz.out]
lemma mul_le_pow_add {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') :=
  pow_add z c c' ▸ Nat.mul_le_mul h h'
lemma self_le_pow_self (a : ℕ) : a ≤ z ^ a :=
  (Nat.lt_pow_self (by linarith [hz.out])).le

def Condition (z c : ℕ) (ι : Type) [Fintype ι] : Prop := Fintype.card ι ≤ z ^ c
lemma Condition.constantLift (ι : Type) [Fintype ι] : Condition z (Fintype.card ι) ι :=
  self_le_pow_self _
lemma Condition.fin : Condition z 1 (Fin z) := by
  simp [Condition]
lemma Condition.abelianProd [Fintype ι] [Fintype α] (h : Condition z c ι) (h' : Condition z c' α) :
    Condition z (c + c') (ι × α) := by
  simpa [Condition] using mul_le_pow_add h h'
lemma Condition.sum2 [Fintype ι] [Fintype α] (h : Condition z c ι) (h' : Condition z c' α) :
    Condition z (c + c' + 1) (ι ⊕ α) := by
  simpa [Condition] using add_le_pow_add_succ h h'
lemma Condition.mono [Fintype ι] (h : Condition z c ι) (h' : c ≤ c') : Condition z c' ι :=
  h.trans (pow_mono_exponent h')

end
end FiniteConstructions
