/- Reading edition
Bounds the number of independently interpolated coefficients by the reduced polynomial
span dimension and proves closure of simultaneous approximation under finite sums.
-/

import Mathlib
import P.AdditionalResults.R.ReducedMonomialsAndWeightedIndexBoxes

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.WeightedInterpolation

open MvPowerSeries CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z CyclicIsogenyBounds.PeriodMethod.LatticeCounting CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry

noncomputable section

theorem extended_state_factor_count_le {l : ℂ} (Λ : UnitSubobject l) (J : Finset (Fin 4)) (N w : ℕ) {m : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (Φ : ι → ArithmeticCompatibleForms →+* MvPowerSeries (Fin m) ℂ)
    (hΦ : ∀ x (c : ℂ) q, Φ x (c • q) = c • Φ x q)
    (hReduction : ∀ x, ∀ i ∈ J, Φ x (conicParam i ^ 2 - Polynomial.aeval (outsidePoint i) (Λ.toPoint2 i)) = 0)
    (μ : κ → Fin m →₀ ℕ) (hμ : Function.Injective μ) (wtPrime : Fin m → ℕ)
    (hMu : ∀ ν, Finsupp.weight wtPrime (μ ν) < w)
    (hGood : ∀ t : ι → MvPowerSeries (Fin m) ℂ, ∃ q ∈ SampleDomain J N, ∀ x, t x - Φ x q ∈ HasRankAtMost wtPrime w) :
    Fintype.card ι * Fintype.card κ ≤ (N + 1) ^ J.card := by
  classical
  let Ψ : ArithmeticCompatibleForms →ₗ[ℂ] (ι × κ → ℂ) :=
    { toFun := fun q p => coeff (μ p.2) (Φ p.1 q)
      map_add' := fun a b => by
        funext p
        simp [map_add]
      map_smul' := fun c q => by
        funext p
        simp [hΦ] }
  have hΨ : ∀ q, ∀ i ∈ J, Ψ (q * (conicParam i ^ 2 - Polynomial.aeval (outsidePoint i) (Λ.toPoint2 i))) = 0 := by
    intro q i hi
    funext p
    show coeff (μ p.2) (Φ p.1 _) = 0
    rw [map_mul, hReduction p.1 i hi, mul_zero, map_zero]
  have hSpanMem : ∀ q ∈ SampleDomain J N, Ψ q ∈ Submodule.span ℂ (Set.range fun n => Ψ (reduce2 J N n)) := by
    intro q hq
    have hle : Submodule.map Ψ (SampleDomain J N) ≤ Submodule.span ℂ (Set.range fun n => Ψ (reduce2 J N n)) := by
      rw [SampleDomain, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, b, h, rfl⟩, rfl⟩
      exact reduce Λ J N Ψ hΨ a b h
    exact hle (Submodule.mem_map_of_mem hq)
  have htop : Submodule.span ℂ (Set.range fun n => Ψ (reduce2 J N n)) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    obtain ⟨q, hq, hqt⟩ := hGood fun x => ∑ ν, v (x, ν) • monomial (μ ν) (1 : ℂ)
    have hPsiEq : Ψ q = v := by
      funext p
      obtain ⟨x, hxMem⟩ := p
      have h1 := hqt x (μ hxMem) (hMu hxMem)
      rw [map_sub, sub_eq_zero] at h1
      show coeff (μ hxMem) (Φ x q) = v (x, hxMem)
      rw [← h1, map_sum, Finset.sum_eq_single hxMem]
      · rw [coeff_smul, coeff_monomial_same, mul_one]
      · intro ν _ hν
        rw [coeff_smul, coeff_monomial, if_neg (fun h => hν (hμ h).symm), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [← hPsiEq]
    exact hSpanMem q hq
  have := finrank_reduced_span_le J N Ψ
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at this
  exact this

variable {l : ℂ} (Λ : UnitSubobject l) {m : ℕ}

def curve_point_gives_solution (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
    (N : ℕ) (wtPrime : Fin m → ℕ) (W : ℕ) (t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) : Prop :=
  ∃ q ∈ SampleDomain J N, ∀ γ ∈ Γ, t γ - constrainedValue Λ u (p1 + γ) q ∈ HasRankAtMost wtPrime W

section Good

variable (u : Fin m → Fin 4 → ℂ) (p1 : Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (J : Finset (Fin 4))
  (N : ℕ) (wtPrime : Fin m → ℕ) (W : ℕ)

theorem add_mem3 (t1 t2 : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h1 : curve_point_gives_solution Λ u p1 Γ J N wtPrime W t1) (h2 : curve_point_gives_solution Λ u p1 Γ J N wtPrime W t2) :
    curve_point_gives_solution Λ u p1 Γ J N wtPrime W (t1 + t2) := by
  obtain ⟨firstVec, hFirstMem, e1⟩ := h1
  obtain ⟨secondVec, hSecondMem, e2⟩ := h2
  refine ⟨firstVec + secondVec, Submodule.add_mem _ hFirstMem hSecondMem, fun γ hγ => ?_⟩
  rw [Pi.add_apply, map_add, show ∀ a b c d : MvPowerSeries (Fin m) ℂ,
    a + b - (c + d) = (a - c) + (b - d) from fun a b c d => by ring]
  exact Ideal.add_mem _ (e1 γ hγ) (e2 γ hγ)

theorem zero_is_growth_function : curve_point_gives_solution Λ u p1 Γ J N wtPrime W 0 :=
  ⟨0, Submodule.zero_mem _, fun γ _ => by rw [map_zero, sub_zero]; exact Submodule.zero_mem _⟩

theorem sum_mem4 {α : Type} (s : Finset α) (t : α → (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : ∀ a ∈ s, curve_point_gives_solution Λ u p1 Γ J N wtPrime W (t a)) : curve_point_gives_solution Λ u p1 Γ J N wtPrime W (∑ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_is_growth_function Λ u p1 Γ J N wtPrime W
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact add_mem3 Λ u p1 Γ J N wtPrime W _ _ (h x (Finset.mem_insert_self x s))
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

theorem congr_on (t t' : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ)
    (h : curve_point_gives_solution Λ u p1 Γ J N wtPrime W t') (he : ∀ γ ∈ Γ, t γ = t' γ) : curve_point_gives_solution Λ u p1 Γ J N wtPrime W t := by
  obtain ⟨q, hq, e⟩ := h
  exact ⟨q, hq, fun γ hγ => by rw [he γ hγ]; exact e γ hγ⟩

end Good

end

end CyclicIsogenyBounds.PeriodMethod.WeightedInterpolation
