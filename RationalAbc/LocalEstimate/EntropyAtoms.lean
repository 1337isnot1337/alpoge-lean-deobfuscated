import RationalAbc.ResidueEntropy

/-!
# Entropy of a finite variable with one large atom

Project 11, P.M67268:66–77 and P.M14974:98–112. The archive
compares a finite variable with a constant prediction. Here we
separate the mass at zero and bound the remaining entropy directly
by a tangent to −x log x. This gives the same binary entropy term
plus the probability of a mistake times log of the alphabet size.

We use the whole alphabet in this upper bound, padding the part
away from zero with one zero entry. The proof includes the case
of a perfect prediction without taking a logarithm of a ratio 0/0.
-/

noncomputable section
namespace RationalAbcReading.Preliminary.Selection

variable {Γ : Type} [Fintype Γ] [Zero Γ]

private theorem entropy_tangent {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    Real.negMulLog x ≤ c - x - x * Real.log c := by
  rcases hx.eq_or_lt with rfl | pos
  · simpa using hc.le
  have bound := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hc pos)) pos.le
  rw [Real.log_div hc.ne' pos.ne', mul_sub, mul_sub, mul_div_cancel₀ _ pos.ne'] at bound
  unfold Real.negMulLog
  linarith only [bound]

/-- For m nonnegative numbers of total mass p the entropy sum is at
most its value when all m entries equal p/m. -/
theorem entropy_mass (w : Γ → ℝ) (nonneg : ∀ i, 0 ≤ w i) {p : ℝ}
    (mass : ∑ i, w i = p) :
    ∑ i, Real.negMulLog (w i) ≤ Real.negMulLog p + p * Real.log (Fintype.card Γ) := by
  have h : 0 ≤ p := by rw [← mass]; exact Finset.sum_nonneg fun i _ => nonneg i
  rcases h.eq_or_lt with rfl | hp
  · have zero : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nonneg j).1 mass i (Finset.mem_univ _)
    simp [zero]
  have hm : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  let c := p / (Fintype.card Γ : ℝ)
  have positive : 0 < c := div_pos hp hm
  have sum : ∑ i, Real.negMulLog (w i) ≤ ∑ i, (c - w i - w i * Real.log c) :=
    Finset.sum_le_sum fun i _ => entropy_tangent (nonneg i) positive
  refine sum.trans_eq ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, mass,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold c Real.negMulLog
  rw [mul_div_cancel₀ _ hm.ne', Real.log_div hp.ne' hm.ne']
  ring

theorem entropy_from_zero (w : Γ → ℝ) (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    {p τ : ℝ} (atom : w 0 + p = 1) (hp : 0 ≤ p) (miss : p ≤ τ) (small : τ ≤ 1 / 2) :
    ∑ i, Real.negMulLog (w i) ≤ Real.binEntropy τ + τ * Real.log (Fintype.card Γ) := by
  classical
  let rest := fun i => if i = 0 then (0 : ℝ) else w i
  have split (f : ℝ → ℝ) (hf : f 0 = 0) :
      ∑ i, f (w i) = (∑ i, f (rest i)) + f (w 0) := by
    rw [← Finset.sum_erase_add _ (fun i => f (w i)) (Finset.mem_univ (0 : Γ)),
      ← Finset.sum_erase_add _ (fun i => f (rest i)) (Finset.mem_univ (0 : Γ))]
    rw [show rest 0 = 0 by simp [rest], hf, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [show rest i = w i from if_neg (Finset.mem_erase.mp hi).1]
  have mass : ∑ i, rest i = p := by
    have eq := split id rfl
    simp only [id_eq] at eq
    linarith only [total, atom, eq]
  have nn (i : Γ) : 0 ≤ rest i := by unfold rest; split <;> simp [nonneg]
  have mono : Real.binEntropy p ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp, by linarith⟩ ⟨hp.trans miss, by linarith⟩ miss
  rw [split Real.negMulLog Real.negMulLog_zero, show w 0 = 1 - p by linarith only [atom]]
  have err := mul_le_mul_of_nonneg_right miss (Real.log_natCast_nonneg (Fintype.card Γ))
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p] at mono
  linarith only [entropy_mass rest nn mass, mono, err]

end RationalAbcReading.Preliminary.Selection
