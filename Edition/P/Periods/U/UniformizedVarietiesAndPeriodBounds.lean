/- Reading edition
Defines and proves existence of uniformized abelian varieties of each dimension with good
reduction outside a finite set, and derives computable fixed period height bounds from
effective tangent bounds.
-/

import P.Periods.M.MainStatementFromThuePipeline
import P.Periods.G.GoodReductionOutsideFinitelyManyPlaces
import P.Periods.A.AlgebraicPeriodLatticeRealization

namespace PeriodLatticeRealization

open AbelianVarietyGalois HeightFunctions NumberField Height Matrix Module Transcendence.K

def UniformizedGoodReductionExists : Prop := ∀ g, ∃ (n : ℕ) (K : ComplexSubfield) (_ : NumberField K) (X : AbelianVariety3 K) (S : Finset (FinitePlace6 K))
  (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _) (u : _ →+ CoordinateFamily X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ),
  dim X = g ∧ (∀ w ∉ S, GoodReduction3 X w) ∧ (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), n < E.p → GoodReduction3 X w) ∧ IsNormalizedExponential (U := U) t u ∧ CellAssignment Ω ∧
    N.det ≠ 0 ∧ ∀ v, u (N *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)

theorem exists_uniformized_good_reduction : UniformizedGoodReductionExists := fun g => by
  obtain ⟨K, _, X, σ, U, t, u, Ω, N, a, b⟩ := exists_period_lattice_realization g
  obtain ⟨⟨n, hn⟩, S, hS⟩ := goodReduction_almost_everywhere K X
  exact ⟨n, K, inferInstance, X, S, σ, U, t, u, Ω, N, a, hS, hn, b⟩

def ComputableFixedPeriodBounds : Prop := ∃ (M : ℕ → ℕ) (D A : ℕ × ℕ × ℕ → ℕ), Computable M ∧ Computable D ∧ Computable A ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d k, k ≠ 0 → FixedPeriodHeightBound g (M g) d k (D (g, d, k)) (A (g, d, k))

theorem computable_fixed_period_bounds_of_tangent (h : IsEffective) : ComputableFixedPeriodBounds := by
  obtain ⟨e, C, he, hC, hEC⟩ := h
  obtain ⟨M, C, hM, hC, h⟩ := (integral_thue_of_pipeline e C hEC).2 he hC
  obtain ⟨D, hD, p⟩ := effective_fixed_period_transfer
  have add := Primrec.nat_add.to_comp
  have n : Computable fun x : ℕ × ℕ × ℕ => D (x.1 + M x.1 + x.2.1 + x.2.2) :=
    hD.comp (add.comp (add.comp (add.comp .fst (hM.comp .fst)) (Computable.fst.comp .snd)) (Computable.snd.comp .snd))
  let s (g k : ℕ) : ℕ := k.rec 0 fun i r => r + C g i
  have le (g k) : ∀ i < k, C g i ≤ s g k := by
    induction k with
    | zero => exact nofun
    | succ k r =>
      exact fun i l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (fun l => (r i l).trans le_self_add) fun q => q ▸ le_add_self
  refine ⟨M, _, fun x => D (x.1 + M x.1 + x.2.1 + x.2.2) * s x.1 (D (x.1 + M x.1 + x.2.1 + x.2.2) + 1), hM, n,
    Primrec.nat_mul.to_comp.comp n (Computable.nat_rec (Computable.succ.comp n) (.const 0)
      (add.comp (Computable.snd.comp .snd) (hC.comp (Computable.fst.comp .fst)
        (Computable.fst.comp .snd))).to₂), fun g => ?_⟩
  obtain ⟨a, b, c⟩ := h g
  exact ⟨a, b, fun d k z => p g _ d k _ _ a b z c fun i l => le g _ i (Nat.lt_succ_of_le l)⟩

end PeriodLatticeRealization
