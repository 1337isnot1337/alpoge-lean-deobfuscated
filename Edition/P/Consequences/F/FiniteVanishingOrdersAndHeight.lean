/- Reading edition
Bounds the sum of positive vanishing orders weighted by logarithmic ideal norms over
finitely many places by the logarithmic height of a nonzero field element.
-/

module
public import P.Consequences.A.AuxiliaryPolynomialHeightCriteria
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.ProductFormula

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module Height

private lemma order_mul_log_norm_eq_log_pos_inv {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {x : L} (hx : x ≠ 0) (h : 0 ≤ projectiveVanishingOrder w x) :
    (projectiveVanishingOrder w x : ℝ) * log (Ideal.absNorm w.asIdeal) = log⁺ (FinitePlace.mk w x⁻¹) := by
  have hWitness : w.valuation L x⁻¹ ≠ 0 := by simp [hx]
  have hN : (1 : ℝ) < Ideal.absNorm w.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  have key : (FinitePlace.mk w x⁻¹ : ℝ) = (Ideal.absNorm w.asIdeal : ℝ) ^ projectiveVanishingOrder w x := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ hWitness]
    have : (WithZero.unzero hWitness).toAdd = projectiveVanishingOrder w x := by
      have h1 : w.valuation L x⁻¹ = WithZero.exp (projectiveVanishingOrder w x) := by
        have hx' : w.valuation L x ≠ 0 := by simpa using hx
        rw [projectiveVanishingOrder, map_inv₀, WithZero.exp_neg, WithZero.exp_log hx']
      have e : ((WithZero.unzero hWitness : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
          ((Multiplicative.ofAdd (projectiveVanishingOrder w x) : Multiplicative ℤ) :
            WithZero (Multiplicative ℤ)) := by
        rw [WithZero.coe_unzero, h1]
        rfl
      rw [WithZero.coe_inj] at e
      rw [e]
      rfl
    rw [this]
    exact NNReal.coe_zpow _ _
  rw [key, Real.posLog, Real.log_zpow]
  have : 0 ≤ (projectiveVanishingOrder w x : ℝ) * log (Ideal.absNorm w.asIdeal) :=
    mul_nonneg (by exact_mod_cast h) (log_nonneg hN.le)
  rw [max_eq_right this]

private lemma sum_pos_orders_le_log_height {L : Type} [Field L] [NumberField L] {x : L} (hx : x ≠ 0)
    (S : Finset (HeightOneSpectrum (𝓞 L))) :
    ∑ w ∈ S, (max (projectiveVanishingOrder w x) 0 : ℝ) * log (Ideal.absNorm w.asIdeal) ≤ logHeight₁ x := by
  have hLocalLogLe : ∀ w ∈ S, (max (projectiveVanishingOrder w x) 0 : ℝ) * log (Ideal.absNorm w.asIdeal) ≤
      log⁺ (FinitePlace.mk w x⁻¹) := by
    intro w _
    rcases le_total 0 (projectiveVanishingOrder w x) with h | h
    · rw [max_eq_left (by exact_mod_cast h), order_mul_log_norm_eq_log_pos_inv w hx h]
    · rw [max_eq_right (by exact_mod_cast h), zero_mul]
      exact Real.posLog_nonneg
  refine (Finset.sum_le_sum hLocalLogLe).trans ?_
  rw [← logHeight₁_inv, NumberField.logHeight₁_eq]
  have hinf : 0 ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v x⁻¹) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg
  refine le_add_of_nonneg_of_le hinf ?_
  have hfin : (Function.support fun v : FinitePlace L => log⁺ (v x⁻¹)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport (inv_ne_zero hx)).subset ?_
    intro v hWitness
    simp only [Function.mem_support, Function.mem_mulSupport] at hWitness ⊢
    intro h1
    exact hWitness (by rw [h1]; simp)
  classical
  let T : Finset (FinitePlace L) := S.image FinitePlace.mk ∪ hfin.toFinset
  rw [finsum_eq_sum_of_support_subset _ (s := T)
    (by intro v hWitness; exact Finset.mem_union_right _ (hfin.mem_toFinset.mpr hWitness))]
  have hinj : Set.InjOn (FinitePlace.mk (K := L)) S := fun a _ b _ h => FinitePlace.mk_eq_iff.mp h
  calc ∑ w ∈ S, log⁺ (FinitePlace.mk w x⁻¹)
      = ∑ v ∈ S.image FinitePlace.mk, log⁺ (v x⁻¹) :=
        (Finset.sum_image (f := fun v : FinitePlace L => log⁺ (v x⁻¹)) hinj).symm
    _ ≤ ∑ v ∈ T, log⁺ (v x⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ => Real.posLog_nonneg

@[expose] public section

theorem finite_vanishing_order_height_bound : PositiveOrderSumHeightBound :=
  fun _ _ _ _ S hx => sum_pos_orders_le_log_height hx S

end

end ArithmeticResults
