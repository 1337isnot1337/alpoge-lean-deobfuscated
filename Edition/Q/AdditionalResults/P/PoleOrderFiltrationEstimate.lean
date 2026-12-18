/- Reading edition
With copyTailWeight p i0 - ∑ e i * w0 i and chart2, if Loc Φ τ, k ⊆ Φ.F 0,
IsAuxiliaryPolynomial P, ¬ p ∣ e i0, e i + m < E, Witt bounds on Z, S, η, Z.coeff 0 = τ, Φ.U (S
i).coeff 0, and μ₂ + 2T∑e ≤ μ₁∑e, then ev k (act2 (B' b) (Z^e*S+η)) P ∈ Φ.F (μ₂ + 2T∑e - μ₁∑e).
-/

module
public import Q.AdditionalResults.T.TruncatedWittChartRepresentation
public import Q.AdditionalResults.W.WittChartFiltrationBounds

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace PoleOrderEstimate
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

def poleOrderWeight (p : ℕ) {n : ℕ} (e : Fin n → ℕ) (i0 : Fin n) (v : V n) : ℤ :=
  (copyTailWeight p i0 v : ℤ) - ∑ i, (e i : ℤ) * (w0 i v : ℤ)

theorem weight_poleOrderWeight (e : Fin n → ℕ) (i0 : Fin n) (a : V n →₀ ℕ) :
    Finsupp.weight (poleOrderWeight p e i0) a =
      (Finsupp.weight (copyTailWeight p i0) a : ℤ) - ∑ i, (e i : ℤ) * (Finsupp.weight (w0 i) a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, poleOrderWeight, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, Nat.cast_mul]; ring

theorem poleOrderWeight_base (e : Fin n → ℕ) (i0 i : Fin n) : poleOrderWeight p e i0 (i, 0) = -(e i : ℤ) := by
  simp [poleOrderWeight, copyTailWeight, w0]

theorem poleOrderWeight_of_ne_zero (e : Fin n → ℕ) (i0 : Fin n) (v : V n) (hv2NeZero : v.2 ≠ 0) :
    poleOrderWeight p e i0 v = (copyTailWeight p i0 v : ℤ) := by
  have : ∀ i : Fin n, w0 i v = 0 := fun i => by
    simp only [w0]; rw [if_neg]; rintro rfl; exact hv2NeZero rfl
  simp [poleOrderWeight, this]

theorem eval_perturbed_mem_filtration {K : Type*} [Field K] [CharP K p] [Algebra k K] {Φ : Filtration2 K} {τ : K} (hΦ : Loc Φ τ)
    (hk : ∀ c : k, algebraMap k K c ∈ Φ.F 0) (hP : IsAuxiliaryPolynomial B' m μ₁ μ₂ T P) (b : β)
    {e : Fin n → ℕ} {i0 : Fin n} (he : ¬ p ∣ e i0) {E : ℕ} (hE : ∀ i, e i + m + 1 ≤ E)
    {Z : WittVector p K} {S η : Fin n → WittVector p K}
    (hZDegBound : HasWittDegreeBound Φ 0 m Z) (hZ0 : Z.coeff 0 = τ) (hS : ∀ i, HasWittDegreeBound Φ 0 m (S i))
    (hS0 : ∀ i, Φ.U ((S i).coeff 0)) (hη : ∀ i, HasWittDegreeBound Φ (-(E : ℤ)) m (η i))
    (hM : μ₂ + 2 * T * ∑ i, e i ≤ μ₁ * ∑ i, e i) :
    ev k (act2 (B' b) (fun i => Z ^ e i * S i + η i)) P ∈
      Φ.F (-((μ₁ * ∑ i, e i - (μ₂ + 2 * T * ∑ i, e i) : ℕ) : ℤ)) := by
  classical
  obtain ⟨y, hy0, hChartBound, hChartRelation⟩ := exists_chart_of_filtered_perturbation hΦ he hE hZDegBound hZ0 hS hS0 hη
  rw [ev_eq_of_truncate_eq hP.supp (z' := act2 (B' b) (chart2 p e i0 y))
    (fun i => truncate_arithmeticAction_congr (B' b) (z := fun i => Z ^ e i * S i + η i) hChartRelation i)]
  set Q := ev k (act2 (B' b) (chart2 p e i0 (X : V n → MvPolynomial (V n) k))) P with hQDef
  have h1 : ev k (act2 (B' b) (chart2 p e i0 y)) P = aeval y Q := by
    rw [hQDef, ev_map_eq]
    congr 2
    funext i
    rw [map_arithmeticAction]
    congr 2
    funext i'
    rw [map_chart]
    simp
  rw [h1]
  have hQs : Q ∈ supported k {v : V n | v.2 ≤ m} :=
    arithmeticAction_eval_supported (fun i => chart_coeff_supported m e i0 i) (B' b) hP.supp
  refine Filtration2.aeval_mem_of_weight_le Φ hΦ.mono hk (poleOrderWeight p e i0) y _ Q ?_ ?_
  · intro v hvVars
    have hvm : v.2 ≤ m := (mem_supported.1 hQs) hvVars
    obtain ⟨i, j⟩ := v
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [poleOrderWeight_base]; exact hy0 i
    · rw [poleOrderWeight_of_ne_zero e i0 (i, j) (Nat.pos_iff_ne_zero.1 hj)]
      exact hChartBound i j hj hvm
  · intro a ha
    rw [weight_poleOrderWeight]
    have hPole := hP.pole b e i0 a ha
    have hlo : μ₁ * ∑ i, e i ≤ ∑ i, e i * Finsupp.weight (w0 i) a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (hP.lo b e i0 i a ha)
    have hWeightedSumLower : ((μ₁ * ∑ i, e i : ℕ) : ℤ) ≤ ∑ i, (e i : ℤ) * (Finsupp.weight (w0 i) a : ℤ) := by
      exact_mod_cast hlo
    have hWeightUpper : (Finsupp.weight (copyTailWeight p i0) a : ℤ) ≤ ((μ₂ + 2 * T * ∑ i, e i : ℕ) : ℤ) := by
      exact_mod_cast hPole
    rw [Nat.cast_sub hM]
    linarith

end PoleOrderEstimate

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k] [CharP k p] {β : Type*}
  {B' : β → Matrix (Fin n) (Fin n) (WittVector p k)} {m μ₁ μ₂ T : ℕ} {P : MvPolynomial (V n) k}

end WittAuxiliary
