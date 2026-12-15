/- Reading edition
Proves that a sequence in the v-adic completion whose consecutive differences have
valuation at most exp(−r) has a limit within exp(−r) of each term, using closed valuation
balls.
-/

import Mathlib
import P.Analytic.L.LocalHigherUnitGroups

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K : Type} [Field K] [NumberField K]

private theorem valuation_threshold_antitone (r k : ℕ) (hrk : r ≤ k) :
    ((Multiplicative.ofAdd (-(k : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) ≤
      ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  omega

private theorem valuation_sub_le_of_succ_sub_le {R : Type*} [Field R] (w : Valuation R (WithZero (Multiplicative ℤ)))
    (c : ℕ → R)
    (hc : ∀ r : ℕ, w (c (r + 1) - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    (r k : ℕ) :
    w (c (r + k) - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : c (r + (k + 1)) - c r = (c (r + k + 1) - c (r + k)) + (c (r + k) - c r) := by
      rw [← add_assoc]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le ((hc (r + k)).trans ?_) ih)
    exact valuation_threshold_antitone r (r + k) (by omega)

private theorem isClosed_valuation_ball (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (a : v.adicCompletion K)
    (g : WithZero (Multiplicative ℤ)) :
    IsClosed {x : v.adicCompletion K | Valued.v (x - a) ≤ g} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
  have hValSubNeZero : Valued.v (x - a) ≠ 0 := (lt_of_le_of_lt (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ g) hx).ne'
  have hn := Valued.locally_const hValSubNeZero
  have hpre : (fun y => y - a) ⁻¹' {y | Valued.v y = Valued.v (x - a)} ∈ nhds x :=
    (continuous_sub_right a).continuousAt.preimage_mem_nhds hn
  refine Filter.mem_of_superset hpre ?_
  intro y hy
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  rw [hy]; exact hx

theorem exists_limit_with_valuation_bound (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : ℕ → v.adicCompletion K)
    (hc : ∀ r : ℕ, Valued.v (c (r + 1) - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    ∃ s : v.adicCompletion K, ∀ r : ℕ, Valued.v (s - c r) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  have hValuationAux := valuation_sub_le_of_succ_sub_le (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))) c hc
  have hcs : CauchySeq c := by
    rw [(Valued.hasBasis_uniformity (v.adicCompletion K) (WithZero (Multiplicative ℤ))).cauchySeq_iff]
    intro γ _
    have hγ : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
      intro h
      apply γ.ne_zero
      apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
      rw [h, map_zero]
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp hγ
    refine ⟨(-(Multiplicative.toAdd a)).toNat + 1, fun m hm n hn => ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [Valuation.restrict_lt_iff_lt_embedding, ← ha]
    set r := (-(Multiplicative.toAdd a)).toNat + 1 with hr
    have h1 : Valued.v (c n - c m) ≤ ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      have e : c n - c m = (c n - c r) - (c m - c r) := by ring
      rw [e]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact hValuationAux r k
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; exact hValuationAux r k
    refine lt_of_le_of_lt h1 ?_
    rw [WithZero.coe_lt_coe, ← ofAdd_toAdd a, Multiplicative.ofAdd_lt]
    omega
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨s, fun r => ?_⟩
  have hAdicApprox := isClosed_valuation_ball v (c r) ((Multiplicative.ofAdd (-(r : ℤ)) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
  refine hAdicApprox.mem_of_tendsto hs ?_
  rw [Filter.eventually_atTop]
  refine ⟨r, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact hValuationAux r k

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
