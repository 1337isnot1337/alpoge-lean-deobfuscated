import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# From a signed sum of orders to an entire product

A negative exponent may cause a pole even though its factor is entire.
The relevant order is that of the whole meromorphic germ, not the value of
the raw pointwise formula at a zero of a factor. Work in meromorphic normal
form to assign the correct value at a removable singularity.

Source · project-zeros · P.M30959 · lines 15–58. The public theorem keeps
the original type. Three private lemmas isolate the identity principle,
the order of one integer power, and the analytic upgrade in normal form.
-/

namespace ArtinHolomorphyTeaching

open Complex

-- Project zeros · P.M30959 · lines 20–26 · adapted
/-- A nonzero value rules out infinite analytic order anywhere on the plane. -/
private theorem finiteOrderOfEntireWithNonzeroValue {factor : ℂ → ℂ}
    (entire : Differentiable ℂ factor) {anchor : ℂ} (nonzeroAtAnchor : factor anchor ≠ 0)
    (point : ℂ) : analyticOrderAt factor point ≠ ⊤ := by
  intro infiniteOrder
  have analyticOnPlane : AnalyticOnNhd ℂ factor Set.univ :=
    fun z _ => entire.analyticAt z
  have zeroOnPlane : Set.EqOn factor 0 Set.univ :=
    analyticOnPlane.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ point) (analyticOrderAt_eq_top.mp infiniteOrder)
  exact nonzeroAtAnchor (zeroOnPlane (Set.mem_univ anchor))

-- Project zeros · P.M30959 · lines 36–42 · adapted
/-- For a finite-order analytic factor the order of its integer power is
the exponent times the analytic order, computed as a signed integer. -/
private theorem orderOfIntegerPower {factor : ℂ → ℂ} {point : ℂ}
    (analytic : AnalyticAt ℂ factor point) (finiteOrder : analyticOrderAt factor point ≠ ⊤)
    (exponent : ℤ) :
    meromorphicOrderAt (fun z => factor z ^ exponent) point =
      ((exponent * (analyticOrderNatAt factor point : ℤ) : ℤ) : WithTop ℤ) := by
  change meromorphicOrderAt (factor ^ exponent) point = _
  rw [meromorphicOrderAt_zpow analytic.meromorphicAt, analytic.meromorphicOrderAt_eq,
    ← Nat.cast_analyticOrderNatAt finiteOrder]
  simp

-- Project zeros · P.M30959 · lines 31–35 and 48–49 · adapted
/-- Normalization preserves order because it does not change the punctured
germ. Nonnegative order then gives analyticity of the normalized function. -/
private theorem analyticNormalFormOfNonnegativeOrder {raw : ℂ → ℂ} {region : Set ℂ} {point : ℂ}
    (meromorphic : MeromorphicOn raw region) (inRegion : point ∈ region)
    (nonnegativeOrder : 0 ≤ meromorphicOrderAt raw point) :
    AnalyticAt ℂ (toMeromorphicNFOn raw region) point := by
  have normalAtPoint := meromorphicNFOn_toMeromorphicNFOn raw region inRegion
  have orderPreserved :
      meromorphicOrderAt (toMeromorphicNFOn raw region) point = meromorphicOrderAt raw point :=
    meromorphicOrderAt_congr (meromorphic.toMeromorphicNFOn_eq_self_on_nhdsNE inRegion)
  exact normalAtPoint.meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (orderPreserved.symm ▸ nonnegativeOrder)

-- Project zeros · P.M30959 · lines 15–58 · adapted
/-- Fill removable singularities without claiming agreement with the raw
pointwise product at a zero of a factor. -/
theorem entireExtensionOfIntegerPowerProduct {ι : Type} [Fintype ι]
    (factors : ι → ℂ → ℂ) (exponents : ι → ℤ)
    (entire : ∀ i, Differentiable ℂ (factors i))
    (nonvanishingOnRight : ∀ i, ∀ s : ℂ, 1 < s.re → factors i s ≠ 0)
    (orderSumNonnegative : ∀ z : ℂ, 0 ≤ ∑ i, exponents i * (analyticOrderNatAt (factors i) z : ℤ)) :
    ∃ extension : ℂ → ℂ, Differentiable ℂ extension ∧
      ∀ s : ℂ, (∀ i, factors i s ≠ 0) → extension s = ∏ i, factors i s ^ exponents i := by
  classical
  have factorAnalytic (i : ι) (point : ℂ) : AnalyticAt ℂ (factors i) point :=
    (entire i).analyticAt point
  -- The only use of the right half-plane here is to choose a nonzero value.
  have factorFiniteOrder (i : ι) (point : ℂ) : analyticOrderAt (factors i) point ≠ ⊤ :=
    finiteOrderOfEntireWithNonzeroValue (entire i) (nonvanishingOnRight i 2 (by norm_num)) point
  have powerMeromorphic (i : ι) (point : ℂ) :
      MeromorphicAt (fun z => factors i z ^ exponents i) point :=
    (factorAnalytic i point).meromorphicAt.zpow (exponents i)
  let rawProduct (z : ℂ) : ℂ := ∏ i, factors i z ^ exponents i
  have productMeromorphic : MeromorphicOn rawProduct Set.univ := by
    intro point _
    change MeromorphicAt (fun z => ∏ i, factors i z ^ exponents i) point
    exact MeromorphicAt.fun_prod (fun i _ => powerMeromorphic i point)

  -- Add the signed orders in ℤ. Finite analytic orders allow us to identify
  -- that integer sum with the product order in WithTop ℤ.
  have productOrder (point : ℂ) :
      meromorphicOrderAt rawProduct point =
        ((∑ i, exponents i * (analyticOrderNatAt (factors i) point : ℤ) : ℤ) : WithTop ℤ) := by
    have orderAtEachPower (i : ι) :
        meromorphicOrderAt (fun z => factors i z ^ exponents i) point =
          ((exponents i * (analyticOrderNatAt (factors i) point : ℤ) : ℤ) : WithTop ℤ) :=
      orderOfIntegerPower (factorAnalytic i point) (factorFiniteOrder i point) (exponents i)
    change meromorphicOrderAt (fun z => ∏ i, factors i z ^ exponents i) point = _
    rw [meromorphicOrderAt_fun_prod (fun i _ => powerMeromorphic i point)]
    simp_rw [orderAtEachPower]
    rw [← WithTop.coe_sum]

  refine ⟨toMeromorphicNFOn rawProduct Set.univ, ?_, ?_⟩
  · intro point
    have productOrderNonnegative : 0 ≤ meromorphicOrderAt rawProduct point := by
      rw [productOrder point]
      exact_mod_cast orderSumNonnegative point
    exact (analyticNormalFormOfNonnegativeOrder productMeromorphic (Set.mem_univ point)
      productOrderNonnegative).differentiableAt
  · intro point allFactorsNonzero
    -- At this point even the negative powers are analytic, so normalization
    -- keeps the value of the raw product there.
    have productAsFunction : rawProduct = ∏ i, factors i ^ exponents i := by
      funext z
      simp [rawProduct, Finset.prod_apply]
    have rawAnalytic : AnalyticAt ℂ rawProduct point := by
      rw [productAsFunction]
      exact Finset.analyticAt_prod _ (fun i _ => (factorAnalytic i point).zpow (allFactorsNonzero i))
    change toMeromorphicNFOn rawProduct Set.univ point = rawProduct point
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt productMeromorphic (Set.mem_univ point),
      toMeromorphicNFAt_eq_self.mpr rawAnalytic.meromorphicNFAt]

end ArtinHolomorphyTeaching
