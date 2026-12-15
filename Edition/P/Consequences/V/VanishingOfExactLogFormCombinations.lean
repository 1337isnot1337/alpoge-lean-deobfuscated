/- Reading edition
Uses valuation bounds on polynomial evaluations to show that an exact constant linear
combination of logarithmic forms vanishes on every derivation.
-/

module
public import P.Consequences.D.DifferentialImagesAndDenseSpecialisations
public import P.Consequences.D.DerivationsAndTranscendenceBases
public import P.Consequences.D.DiscreteValuationAtATranscendentalPole
public import P.Consequences.P.PolePreservingLogarithmicDerivation

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial
open scoped WithZero

namespace ExactFormCombinationVanishes

theorem valuation_aeval_le_one2 {k K σ : Type} [Field k] [Field K] [Algebra k K] (v : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, v (algebraMap k K c) ≤ 1) (x : σ → K) (hx : ∀ j, v (x j) ≤ 1) (p : MvPolynomial σ k) :
    v (aeval x p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact (v.map_add _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X]; exact mul_le_one' hp (hx j)

end ExactFormCombinationVanishes

theorem exact_log_form_combination_vanishes : ExactFormCombinationVanishes := by
  intro k _ _ r ι ρ hρ ω E K _ _ _ _ _ _ o ξ ho hξ s μ hs v
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact FieldDerivations.derivation_eq_zero_of_isAlgebraic (C := K) v halg
  exfalso
  obtain ⟨E', w, π, D, c, hπ, hValLeOne2, hws, hres, hD, hc, hDAux⟩ :=
    ExactFormCombinationVanishes.exists_pole_valuation_and_derivation hξ halg
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, hDerivBound, hDeltaSpec6, hDerivSpec⟩ := ExactFormCombinationVanishes.exists_pole_preserving_derivation w hπ hValLeOne2 hres hD hc hDAux
  have hValLeOne3 : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => hValLeOne2 (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact hValLeOne3 _
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have hXiNeZero : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : Interior2 ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using hXiNeZero)).mpr (hb l)
  let restrictDeriv : Derivation k K K := (δ.restrictScalars E).restrictScalars k
  have hValLeOne : ∀ a, w (ω.value2 a o ξ restrictDeriv) ≤ 1 := fun a => by
    rw [importedLogForms.value_eq_sum_chart_derivatives hρ ho hXiNeZero a restrictDeriv]
    refine w.map_sum_le fun l _ => ?_
    rw [map_mul]
    refine mul_le_one' (ExactFormCombinationVanishes.valuation_aeval_le_one2 w hk _ hx _) ?_
    split_ifs with hl
    · exact hDeltaSpec6 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b hXiNeZero l hl) hXiNeZero)
    · exact hDerivBound _ (hx l)
  have hle : w (δ s) ≤ 1 := by
    change w ((δ.restrictScalars E) s) ≤ 1
    rw [hs (δ.restrictScalars E)]
    refine w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (hValLeOne3 _) (hValLeOne a)
  exact (hDerivSpec s hws).not_ge hle

end ArithmeticResults.LogCotangent2
