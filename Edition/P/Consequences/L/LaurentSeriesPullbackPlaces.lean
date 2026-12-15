/- Reading edition
Pulls back the Laurent series valuation along a k-algebra map, showing constants and
integral elements have valuation at most one and that algebraic elements are constants,
producing a place with residues.
-/

module
public import P.Consequences.H.HyperellipticSquareProductReduction

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open ArithmeticResults.Curves2

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private lemma valuation_sub_constantCoeff_lt_one (s : PowerSeries k) :
    Valued.v ((s : LaurentSeries k) - HahnSeries.C (PowerSeries.constantCoeff s)) < 1 := by
  have h : Valued.v ((s - PowerSeries.C (PowerSeries.constantCoeff s) : PowerSeries k) :
      LaurentSeries k) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by
    rw [LaurentSeries.intValuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    obtain rfl : n = 0 := by omega
    simp
  rw [PowerSeries.coe_sub, PowerSeries.coe_C] at h
  exact h.trans_lt (by simp)

private def pulledBackValuation (ψ : E →ₐ[k] LaurentSeries k) :
    Valuation E (WithZero (Multiplicative ℤ)) :=
  Valued.v.comap (ψ : E →+* LaurentSeries k)

private lemma pulled_back_valuation_apply (ψ : E →ₐ[k] LaurentSeries k) (x : E) :
    pulledBackValuation ψ x = Valued.v (ψ x) :=
  rfl

private lemma pulled_back_valuation_const_le_one (ψ : E →ₐ[k] LaurentSeries k) (c : k) :
    pulledBackValuation ψ (algebraMap k E c) ≤ 1 := by
  rw [pulled_back_valuation_apply, ψ.commutes, LaurentSeries.algebraMap_apply, ← PowerSeries.coe_C]
  exact (LaurentSeries.val_le_one_iff_eq_coe k _).2 ⟨_, rfl⟩

private lemma pulled_back_valuation_sub_lt_one (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    {s : PowerSeries k} (hs : ψ x = s) :
    pulledBackValuation ψ (x - algebraMap k E (PowerSeries.constantCoeff s)) < 1 := by
  rw [pulled_back_valuation_apply, map_sub, ψ.commutes, hs, LaurentSeries.algebraMap_apply]
  exact valuation_sub_constantCoeff_lt_one s

private lemma pulled_back_valuation_integral_le_one (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsIntegral k x) : pulledBackValuation ψ x ≤ 1 := by
  set w := pulledBackValuation ψ
  let f : k →+* w.integer :=
    (algebraMap k E).codRestrict w.integer (pulled_back_valuation_const_le_one ψ)
  obtain ⟨p, hp, hpx⟩ := hx
  refine (Valuation.integer.integers w).isIntegral_iff_v_le_one.1 ⟨p.map f, hp.map f, ?_⟩
  rwa [Polynomial.eval₂_map]

private lemma exists_const_of_algebraic (ψ : E →ₐ[k] LaurentSeries k) {x : E}
    (hx : IsAlgebraic k x) : ∃ c : k, algebraMap k E c = x := by
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ x)).1
    (pulled_back_valuation_integral_le_one ψ hx.isIntegral)
  set z := x - algebraMap k E (PowerSeries.constantCoeff s)
  have hz : pulledBackValuation ψ z < 1 := pulled_back_valuation_sub_lt_one ψ hs.symm
  refine ⟨PowerSeries.constantCoeff s, ?_⟩
  by_contra hNonzero
  have hZero : z ≠ 0 := sub_ne_zero.2 (Ne.symm hNonzero)
  have hinv : pulledBackValuation ψ z⁻¹ ≤ 1 :=
    pulled_back_valuation_integral_le_one ψ
      (hx.sub (isAlgebraic_algebraMap (PowerSeries.constantCoeff s))).inv.isIntegral
  exact (((pulledBackValuation ψ).val_lt_one_iff hZero).1 hz).not_ge hinv

theorem laurent_place_properties : LaurentEmbeddingPlace := by
  intro k E _ _ _ ψ
  have hO := Valuation.isEquiv_valuation_valuationSubring (pulledBackValuation ψ)
  refine ⟨fun x hx => exists_const_of_algebraic ψ hx,
    (pulledBackValuation ψ).valuationSubring,
    ⟨pulled_back_valuation_const_le_one ψ, fun y hy => ?_⟩,
    fun x s hs => hO.lt_one_iff_lt_one.1 (pulled_back_valuation_sub_lt_one ψ hs)⟩
  obtain ⟨s, hs⟩ := (LaurentSeries.val_le_one_iff_eq_coe k (ψ y)).1 hy
  exact ⟨_, hO.lt_one_iff_lt_one.1 (pulled_back_valuation_sub_lt_one ψ hs.symm)⟩

end ArithmeticResults.HyperellipticHeights
