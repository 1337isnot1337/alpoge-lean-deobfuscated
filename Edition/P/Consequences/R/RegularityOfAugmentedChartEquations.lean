/- Reading edition
Constructs a bounded polynomial vanishing at the number field generator that makes the
augmented chart equations regular with the unnormalized coordinates free.
-/

module
public import P.Consequences.A.AuxiliaryChartVariablesAndEquations
import P.Vojta.P.PolynomialCoefficientNormEstimates
import P.Consequences.C.ControlledPolynomialDifferentiation

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial

namespace Vojta
open ArithmeticCore.V.Vojta PolynomialDifferentiation

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section GaussianRayAgreement

private lemma theta_not_mem_freeCoordinates (o : Fin (r + 1)) :
    (ChartVariable.doubleLowerThreshold : ChartVariable r B) ∉ freeCoordinateVariables o := by
  simp [freeCoordinateVariables, ChartVariable.doubleLowerThreshold, ChartVariable.coord2]

private lemma coord_mem_freeCoordinates_iff (o l : Fin (r + 1)) :
    (ChartVariable.coord2 l : ChartVariable r B) ∈ freeCoordinateVariables o ↔ l ≠ o := by
  simp [freeCoordinateVariables, ChartVariable.coord2]

private lemma differenceQuotient_not_mem_freeCoords (o l : Fin (r + 1)) (b : B) :
    ChartVariable.differenceQuotient l b ∉ freeCoordinateVariables o := by
  simp [freeCoordinateVariables, ChartVariable.differenceQuotient, ChartVariable.coord2]

private lemma shift_not_mem_freeCoordinates (o l : Fin (r + 1)) (b : B) :
    ChartVariable.shift l b ∉ freeCoordinateVariables o := by
  simp [freeCoordinateVariables, ChartVariable.shift, ChartVariable.coord2]

private lemma auxiliary_not_mem_freeCoordinates (o : Fin (r + 1)) (b : B) :
    ChartVariable.sectionRatio b ∉ freeCoordinateVariables o := by
  simp [freeCoordinateVariables, ChartVariable.sectionRatio, ChartVariable.coord2]

end GaussianRayAgreement

theorem exists_bounded_regular_chart_system {G : ℕ → ℕ} (hG : Good G) {k : Type} [Field k] [NumberField k]
    {θ : k} {g : ℕ} (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded2 g μ ∧ aeval (fun _ => θ) μ = 0)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : Bounded2 g qs) {e : ℕ} (he : e ≤ g)
    (hr : r + 1 ≤ g) {F : Type} [Field F] [NumberField F] [Algebra k F] (ζ : Fin (r + 1) → F)
    (o : Fin (r + 1)) (ho : ζ o = 1) (hB : ∀ b ∈ B, ζ b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, Bounded2 (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      IsRegularSystemAt (freeCoordinateVariables o) (augmentedEquations (B := B) μ' qs e o)
        (augmentedCoordinates2 (algebraMap k F θ) ζ e (aeval ζ (specialise2 θ qs))) ∧
      (∀ i ∉ freeCoordinateVariables o, Bounded2 (G g) (augmentedEquations (B := B) μ' qs e o i)) ∧
      Fintype.card (ChartVariable r B) ≤ G g := by
  obtain ⟨μ, hμ0, hMuSpec, hMuBound⟩ := hμ
  obtain ⟨μ', ⟨⟩, hMuPrimeSpec, h0, h1⟩ := hMuSpec.exists_bounded_simple_relation hμ0 hMuBound (g' := G g)
    ((by nlinarith : g * (g + 1) ≤ (g + 2) ^ 2).trans
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)))
  have hg : 1 ≤ g := by omega
  have hgAddTwoLe : g + 2 ≤ G g := (Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g)
  set x : ChartVariable r B → F := augmentedCoordinates2 (algebraMap k F θ) ζ e (aeval ζ (specialise2 θ qs))
    with hx
  have hAevalMuPrime : aeval x (rename (fun _ : Unit => (ChartVariable.doubleLowerThreshold : ChartVariable r B)) μ') = 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) μ' = 0
    rw [aeval_algebraMap_apply, h0, map_zero]
  have hAevalRename : aeval x (rename (fun _ : Unit => (ChartVariable.doubleLowerThreshold : ChartVariable r B))
      (pderiv () μ')) ≠ 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) (pderiv () μ') ≠ 0
    rw [aeval_algebraMap_apply]
    exact (map_ne_zero _).mpr h1
  have hb : ∀ b : B, ζ b ≠ 0 := fun b => hB b b.2
  refine ⟨μ', hMuPrimeSpec, h0, ⟨fun i _ => ?_, fun v hv hvCond => ?_⟩, fun i _ => ?_, ?_⟩
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact hAevalMuPrime
    · change aeval x (if l = o then X (ChartVariable.coord2 l) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change ζ l - 1 = 0
        rw [hl, ho, sub_self]
      · exact map_zero _
    · change aeval x (X (ChartVariable.differenceQuotient l b) * X (ChartVariable.coord2 b.1) - X (ChartVariable.coord2 l)) = 0
      simp only [map_sub, map_mul, aeval_X]
      change ζ l / ζ b * ζ b - ζ l = 0
      rw [div_mul_cancel₀ _ (hb b), sub_self]
    · change aeval x (X (ChartVariable.shift l b) - 1 - X (ChartVariable.differenceQuotient l b)) = 0
      simp only [map_sub, map_one, aeval_X]
      change 1 + ζ l / ζ b - 1 - ζ l / ζ b = 0
      ring
    · change aeval x (X (ChartVariable.sectionRatio b) * X (ChartVariable.coord2 b.1) ^ e - renameToChartVariables qs) = 0
      have hs : aeval x (renameToChartVariables (B := B) qs) = aeval ζ (specialise2 θ qs) := by
        rw [aeval_rename_to_chart_variables, aeval_specialise_option]
        rfl
      rw [map_sub, map_mul, map_pow, aeval_X, aeval_X, hs]
      change aeval ζ (specialise2 θ qs) / ζ b ^ e * ζ b ^ e - aeval ζ (specialise2 θ qs) = 0
      rw [div_mul_cancel₀ _ (pow_ne_zero e (hb b)), sub_self]
  · have key : ∀ i ∉ freeCoordinateVariables o, directionalDerivative2 x v (augmentedEquations (B := B) μ' qs e o i) = 0 := hvCond
    have hc : ∀ l, v (ChartVariable.coord2 l) = 0 := by
      intro l
      by_cases hl : l = o
      · have h := key (ChartVariable.coord2 o) fun h => (coord_mem_freeCoordinates_iff o o).mp h rfl
        have hrel : augmentedEquations (B := B) μ' qs e o (ChartVariable.coord2 o) = X (ChartVariable.coord2 o) - 1 := by
          simp [augmentedEquations, ChartVariable.coord2]
        rw [hrel, directional_derivative_sub, directional_derivative_X2, directional_derivative_one, sub_zero] at h
        rw [hl]
        exact h
      · exact hv _ ((coord_mem_freeCoordinates_iff o l).mpr hl)
    have hθ : v ChartVariable.doubleLowerThreshold = 0 := by
      have h := key _ (theta_not_mem_freeCoordinates o)
      have hrel : augmentedEquations (B := B) μ' qs e o ChartVariable.doubleLowerThreshold =
          rename (fun _ : Unit => (ChartVariable.doubleLowerThreshold : ChartVariable r B)) μ' := rfl
      rw [hrel, directional_derivative_rename_unit] at h
      exact (mul_eq_zero.mp h).resolve_right hAevalRename
    have hVanishQs : directionalDerivative2 x v (renameToChartVariables qs) = 0 := directional_derivative_eq_zero x v fun l hl => by
      obtain ⟨i, -, rfl⟩ :=
        mem_vars_rename (fun o : Option (Fin (r + 1)) => o.elim ChartVariable.doubleLowerThreshold ChartVariable.coord2) qs hl
      cases i with
      | none => exact hθ
      | some l => exact hc l
    have hq : ∀ l (b : B), v (ChartVariable.differenceQuotient l b) = 0 := by
      intro l b
      have h := key _ (differenceQuotient_not_mem_freeCoords o l b)
      have hrel : augmentedEquations (B := B) μ' qs e o (ChartVariable.differenceQuotient l b) =
          X (ChartVariable.differenceQuotient l b) * X (ChartVariable.coord2 b.1) - X (ChartVariable.coord2 l) := rfl
      simp only [hrel, directional_derivative_sub, directional_derivative_mul2, directional_derivative_X2, hc, mul_zero, add_zero,
        sub_zero, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (hb b)
    have hs : ∀ l (b : B), v (ChartVariable.shift l b) = 0 := by
      intro l b
      have h := key _ (shift_not_mem_freeCoordinates o l b)
      have hrel : augmentedEquations (B := B) μ' qs e o (ChartVariable.shift l b) =
          X (ChartVariable.shift l b) - 1 - X (ChartVariable.differenceQuotient l b) := rfl
      simpa only [hrel, directional_derivative_sub, directional_derivative_X2, directional_derivative_one, hq, sub_zero] using h
    have hd : ∀ b : B, v (ChartVariable.sectionRatio b) = 0 := by
      intro b
      have h := key _ (auxiliary_not_mem_freeCoordinates o b)
      have hrel : augmentedEquations (B := B) μ' qs e o (ChartVariable.sectionRatio b) =
          X (ChartVariable.sectionRatio b) * X (ChartVariable.coord2 b.1) ^ e - renameToChartVariables qs := rfl
      have hVanishXPow : directionalDerivative2 x v (X (ChartVariable.coord2 (B := B) b.1) ^ e) = 0 :=
        directional_derivative_eq_zero x v fun l hl => by
          have h' := vars_pow (X (ChartVariable.coord2 (B := B) b.1) : MvPolynomial (ChartVariable r B) ℤ) e hl
          rw [vars_X, Finset.mem_singleton] at h'
          rw [h']
          exact hc _
      simp only [hrel, directional_derivative_sub, directional_derivative_mul2, directional_derivative_X2, hVanishXPow, hVanishQs, mul_zero,
        add_zero, sub_zero, map_pow, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero e (hb b))
    funext w
    rcases w with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact hθ
    · exact hc l
    · exact hq l b
    · exact hs l b
    · exact hd b
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact Bounded2.rename _ hMuPrimeSpec
    · change Bounded2 (G g) (if l = o then X (ChartVariable.coord2 l) - 1 else 0)
      split_ifs
      · exact Bounded2.mono (by omega) (Bounded2.sub2 (bounded_X _) (bounded_one 1))
      · exact bounded_zero _
    · change Bounded2 (G g) (X (ChartVariable.differenceQuotient l b) * X (ChartVariable.coord2 b.1) - X (ChartVariable.coord2 l))
      exact Bounded2.mono (by omega) (Bounded2.sub2 (Bounded2.mul (bounded_X _) (bounded_X _))
        (Bounded2.mono (by norm_num) (bounded_X _)))
    · change Bounded2 (G g) (X (ChartVariable.shift l b) - 1 - X (ChartVariable.differenceQuotient l b))
      exact Bounded2.mono (by omega) (Bounded2.sub2 (Bounded2.sub2 (bounded_X _)
        (bounded_one 1)) (Bounded2.mono (by norm_num) (bounded_X _)))
    · change Bounded2 (G g) (X (ChartVariable.sectionRatio b) * X (ChartVariable.coord2 b.1) ^ e - renameToChartVariables qs)
      have h1 := Bounded2.mul (bounded_X (ChartVariable.sectionRatio b))
        (bounded_X_pow (ChartVariable.coord2 (B := B) b.1) e)
      have h2 : Bounded2 g (renameToChartVariables (B := B) qs) := Bounded2.rename _ hq
      exact Bounded2.mono (by omega)
        (Bounded2.sub2 (Bounded2.mono (by omega) h1) (Bounded2.mono (Nat.le_succ g) h2))
  · exact card_chart_variable_le_growth hG hr

end Vojta

end ArithmeticResults.GeneratedCotangent2
