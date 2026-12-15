/- Reading edition
Aligns pole orders by shifting coefficients and proves that holomorphic functions with
q-expansion coefficients in an additive subgroup are closed under addition, negation,
subtraction and finite sums.
-/

module
public import P.Consequences.Q.QSeriesSectionsAndFrickeScalingPart2

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane

variable {N : ℕ} {I J : AddSubgroup ℂ} {f g : ℍ → ℂ}

private theorem HasShiftedQExpansion.shift_coeffs2 {A : ℕ} {β : ℕ → ℂ} (h : HasShiftedQExpansion N A f β) (k : ℕ) :
    HasShiftedQExpansion N (A + k) f fun n => if k ≤ n then β (n - k) else 0 := by
  refine ⟨h.1, fun τ => ?_⟩
  rw [← hasSum_nat_add_iff' k]
  have hz : ∑ i ∈ Finset.range k,
      (if k ≤ i then β (i - k) else 0) * Function.Periodic.qParam N τ ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [Nat.not_le.mpr (Finset.mem_range.mp hi)]
  rw [hz, sub_zero]
  have := (h.2 τ).mul_left (Function.Periodic.qParam N τ ^ k)
  convert this using 1
  · funext n
    simp only [le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel]
    ring
  · ring

private theorem HasQExpansionIn.exists_q_expansion_of_shift_ge {A' : ℕ} (hf : HasQExpansionIn N I f) :
    ∃ (A : ℕ) (β : ℕ → ℂ), A' ≤ A ∧ (∀ n, β n ∈ I) ∧ HasShiftedQExpansion N A f β := by
  obtain ⟨A, β, hβ, h⟩ := hf
  refine ⟨A + A', _, Nat.le_add_left _ _, fun n => ?_, h.shift_coeffs2 A'⟩
  split_ifs
  · exact hβ _
  · exact I.zero_mem


theorem HasQExpansionIn.const {c : ℂ} (hc : c ∈ I) : HasQExpansionIn N I fun _ => c := by
  refine ⟨0, fun n => if n = 0 then c else 0, fun n => ?_, mdifferentiable_const, fun τ => ?_⟩
  · dsimp only
    split_ifs
    · exact hc
    · exact I.zero_mem
  · convert hasSum_ite_eq 0 c using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · simp

theorem HasQExpansionIn.add (hf : HasQExpansionIn N I f) (hg : HasQExpansionIn N I g) :
    HasQExpansionIn N I fun τ => f τ + g τ := by
  obtain ⟨A, β, hβ, h⟩ := hf
  obtain ⟨B, γ, hAB, hγ, h'⟩ := hg.exists_q_expansion_of_shift_ge (A' := A)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hAB
  have h₁ := h.shift_coeffs2 k
  refine ⟨A + k, fun n => (if k ≤ n then β (n - k) else 0) + γ n, fun n => I.add_mem ?_ (hγ n),
    h₁.1.add h'.1, fun τ => ?_⟩
  · split_ifs
    · exact hβ _
    · exact I.zero_mem
  · convert (h₁.2 τ).add (h'.2 τ) using 1
    · funext n
      ring
    · ring

theorem HasQExpansionIn.neg2 (hf : HasQExpansionIn N I f) : HasQExpansionIn N I fun τ => -f τ := by
  obtain ⟨A, β, hβ, h⟩ := hf
  refine ⟨A, fun n => -β n, fun n => I.neg_mem (hβ n), h.1.neg, fun τ => ?_⟩
  convert (h.2 τ).neg using 1
  · funext n
    ring
  · ring

theorem HasQExpansionIn.sub2 (hf : HasQExpansionIn N I f) (hg : HasQExpansionIn N I g) :
    HasQExpansionIn N I fun τ => f τ - g τ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg2

theorem HasQExpansionIn.sum2 {ι : Type*} (s : Finset ι) {f : ι → ℍ → ℂ}
    (hf : ∀ i ∈ s, HasQExpansionIn N I (f i)) : HasQExpansionIn N I fun τ => ∑ i ∈ s, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasQExpansionIn.const (N := N) I.zero_mem : HasQExpansionIn N I fun _ => (0 : ℂ))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem qParam_integral (S : Subring ℂ) :
    HasQExpansionIn N S.toAddSubgroup fun τ => Function.Periodic.qParam N τ := by
  refine ⟨0, fun n => if n = 1 then 1 else 0, fun n => ?_, ?_, fun τ => ?_⟩
  · dsimp only
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  · exact Function.Periodic.differentiable_qParam.comp_mdifferentiable mdifferentiable_coe
  · convert hasSum_ite_eq 1 (Function.Periodic.qParam N τ) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · simp

end ArithmeticResults
