/- Reading edition
Defines an integer weight that combines tail slot weights with subtracted base exponents
and computes its values. It then shows the matrix action evaluated at a twisted Witt tuple
lies deep in a pole filtration, assuming the stated hypotheses.
-/

module
public import Q.SpecialSubvarieties.W.WittPowerTruncationAndChartApproximation
public import Q.SpecialSubvarieties.T.TruncatedSupportFiltrationAndChartBounds

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace Saturation
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

def torusReflectionPair (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (copyTailWeight p i0 v : ℤ) - ∑ i, (e i : ℤ) * (w0 i v : ℤ)

theorem weight_torusReflection (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (torusReflectionPair p e i0) a =
      (Finsupp.weight (copyTailWeight p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (w0 i) a : ℤ) := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, torusReflectionPair, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, Nat.cast_sum, Finset.mul_sum, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem torusReflection_base (e : Fin n → ℕ) (i0 i : Fin n) : torusReflectionPair p e i0 (i, 0) = -(e i : ℤ) := by
  simp [torusReflectionPair, copyTailWeight, w0, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
theorem torusReflection_of_ne_zero (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (hWitness : v.2 ≠ 0) :
    torusReflectionPair p e i0 v = (copyTailWeight p i0 v : ℤ) := by
  have h : ∀ i : Fin n, w0 i v = 0 := fun i => if_neg fun h => hWitness (by rw [h])
  simp [torusReflectionPair, h]
theorem change_support_weight_bound {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : Filtration2 K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : AuxVar B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hDataZ : HasWittDegreeBound Φ 0 m Z) (hZCoeffZero : Z.coeff 0 = τ) (hS : ∀ i, HasWittDegreeBound Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, HasWittDegreeBound Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (act2 (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, hySpec, hChartRelation⟩ := exists_chart_of_filtered_perturbation hΦ he hE hDataZ hZCoeffZero hS hS0 hη
  have hsupp := arithmeticAction_eval_supported (fun i => chart_coeff_supported m e i0 i) (B' b) hP.supp
  rw [ev_eq_of_truncate_eq hP.supp (fun i => truncate_arithmeticAction_congr (B' b) hChartRelation i)]
  have hy : aeval y (ev k (act2 (B' b) (chart2 p e i0 (X : V n → MvPolynomial (V n) k))) P) =
      ev k (act2 (B' b) (chart2 p e i0 y)) P := by
    rw [ev_map_eq]
    refine congrArg (fun z => ev k z P) (funext fun i => ?_)
    rw [map_arithmeticAction]
    refine congrArg (fun z => act2 (B' b) z i) (funext fun i' => ?_)
    rw [map_chart]
    simp
  rw [← hy]
  refine Filtration2.aeval_mem_of_weight_le Φ hΦ.mono hk (torusReflectionPair p e i0) y _ _ ?_ ?_
  · intro v hWitness
    have hv2Le : v.2 ≤ m := (mem_supported.1 hsupp) hWitness
    rcases v with ⟨i, j⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [torusReflection_base]; exact hy0 i
    · rw [torusReflection_of_ne_zero e i0 (i, j) hj.ne']; exact hySpec i j hj hv2Le
  · intro a ha
    have hlo := fun i => hP.lo b e i0 i a ha
    have hpo : (Finsupp.weight (copyTailWeight p i0) a : ℤ) ≤ μ₂ + 2 * T * ∑ i, (e i : ℤ) := by
      exact_mod_cast hP.pole b e i0 a ha
    have hsum : (μ₁ : ℤ) * ∑ i, (e i : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (w0 i) a : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo i) (by positivity)
    rw [weight_torusReflection]
    push_cast [Nat.cast_sub hM]
    linarith
end Saturation

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end WittAuxiliary
