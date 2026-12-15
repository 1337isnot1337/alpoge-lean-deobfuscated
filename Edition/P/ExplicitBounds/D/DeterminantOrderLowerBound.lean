/- Reading edition
Proves a lower bound on the normalized valuation order of a determinant from entrywise
order bounds, using multiplicativity of order over products and invariance under integer
unit scaling.
-/

import P.ExplicitBounds.L.LocalDeterminantFramework

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelPolynomials
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem valuation_natCast_pos {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : Construction6.LiesAbovePrime w q)
    :
    0 < Construction6.negLogValuation w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (q : 𝓞 L)).2 hw.2
    simpa using this
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  have h2 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp h0]; simpa using h1
  simp only [Construction6.negLogValuation]
  omega

private theorem order_antitone_of_valuation_le {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : w.valuation L y ≤ w.valuation L z) : Construction6.negLogValuation w z ≤
        Construction6.negLogValuation w y := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [Construction6.negLogValuation, neg_le_neg_iff]
  exact (WithZero.log_le_log hy' hz').2 h

private theorem valuation_mul2 {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    Construction6.negLogValuation w (y * z) = Construction6.negLogValuation w y + Construction6.negLogValuation w z := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [Construction6.negLogValuation, map_mul, WithZero.log_mul hy' hz']
  ring

private theorem order_prod_eq_sum {w : HeightOneSpectrum (𝓞 L)} {ι : Type} (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ≠ 0) : Construction6.negLogValuation w (∏ i ∈ t, f i) = ∑ i ∈ t, Construction6.negLogValuation
        w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Construction6.negLogValuation]
  | insert a t ha ih =>
    have hNonzeroOnT : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      valuation_mul2 (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.2 hNonzeroOnT), ih hNonzeroOnT]

private theorem order_unit_smul {w : HeightOneSpectrum (𝓞 L)} (u : ℤˣ) (y : L) :
    Construction6.negLogValuation w (u • y) = Construction6.negLogValuation w y := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, Construction6.negLogValuation, Units.smul_def]

theorem det_order_lower_bound : DetOrderBound := by
  intro L _ _ w q s N β ℓ hw hℓ hN hBeta
  classical
  have hc : (0 : ℝ) < (Construction6.negLogValuation w (q : L) : ℝ) := by exact_mod_cast valuation_natCast_pos hw
  set t : Equiv.Perm (Fin s) → L := fun σ => Equiv.Perm.sign σ • ∏ i, N (σ i) i with htDef
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun σ => w.valuation L (t σ))
    Finset.univ_nonempty
  have hle : w.valuation L N.det ≤ w.valuation L (t σ) := by
    rw [Matrix.det_apply]
    exact Valuation.map_sum_le _ fun τ _ => hσ τ (Finset.mem_univ τ)
  have ht : t σ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hle
    exact hBeta ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  have hentry : ∀ i, N (σ i) i ≠ 0 := by
    have hPermProdNeZero : ∏ i, N (σ i) i ≠ 0 := fun h => ht (by simp [htDef, h])
    exact fun i => Finset.prod_ne_zero_iff.1 hPermProdNeZero i (Finset.mem_univ i)
  have hPermTermSum : Construction6.negLogValuation w (t σ) = ∑ i, Construction6.negLogValuation w (N (σ i) i) := by
    rw [htDef, order_unit_smul, order_prod_eq_sum _ _ fun i _ => hentry i]
  have h1 : Construction6.normalizedOrder w q (t σ) ≤ Construction6.normalizedOrder w q N.det := by
    have := order_antitone_of_valuation_le hBeta ht hle
    unfold Construction6.normalizedOrder
    gcongr
  have h2 : Construction6.normalizedOrder w q (t σ) = ∑ i, Construction6.normalizedOrder w q (N (σ i) i) :=
      by
    simp only [Construction6.normalizedOrder, hPermTermSum, Int.cast_sum, Finset.sum_div]
  have h3 : ∑ i, (β i - ℓ (σ i) i) ≤ ∑ i, Construction6.normalizedOrder w q (N (σ i) i) :=
    Finset.sum_le_sum fun i _ => hN _ _ (hentry i)
  have h4 : ∑ i, ℓ (σ i) i ≤ ∑ a, ∑ a', ℓ a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun a => ℓ a i) (fun a _ => hℓ a i) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib] at h3
  linarith

end ArithBounds.ProjectiveEstimates.LevelPolynomials
