import RationalAbc.LocalEstimate.PrimeScaling
import RationalAbc.LocalEstimate.JetMultiples
import RationalAbc.LocalEstimate.HomogeneousJets

/-!
# Testing indicator data with a linear form

For indicator inputs the two-column test has a single restriction at
each node. At level one the first coefficient in local coordinates
must lie in the prescribed subspace. The second is unrestricted.
The first coefficient is evaluation at the node, up to a sign at
infinity. Multiplying by the common denominator inserts this test
into the coefficient space used by interpolation.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial RationalAbcReading.Lifts
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel LatticeFiltration

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M69405 · lines 25–29
theorem integral_indicator (U : M.Sub Unit) :
    IntegralLevels (indicatorFiltration U) 1 := by
  refine ⟨fun a => ?_, step_indicator_of_nonpos U (by norm_num), step_indicator_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [step_indicator, h₀, h₁]

-- Project 11 · P.M69405 · lines 31–49
private theorem local_pair {v : OnePoint K} {U : M.Sub Unit} {x : Fin 2 → M.W}
    (hx : matrixAction M.W (evaluation (representative v) 2) x ∈ U.1) :
    x ∈ ((productSpace (M := M) fun j : Fin 2 =>
      (indicatorFiltration U).step ((1 : ℝ) - j)).map (changeMatrix (nodeMatrix v) 2)).1 := by
  have pack (u : Fin 2 → M.W) (h : (fun _ : Unit => u 0) ∈ U.1) :
      u ∈ (productSpace (M := M) fun j : Fin 2 =>
        (indicatorFiltration U).step ((1 : ℝ) - j)).1 := by
    apply GapFrame.product_test.2
    intro j
    fin_cases j
    · norm_num [step_indicator]
      exact h
    · norm_num [step_indicator]
      exact trivial
  cases v with
  | infty =>
    refine ⟨![-x 1, x 0], pack _ ?_, ?_⟩
    · have e : matrixAction M.W (evaluation (representative (.infty : OnePoint K)) 2) x =
          fun _ => x 1 := by
        funext j
        simp [matrixAction_apply, Fin.sum_univ_two, evaluation, representative]
      rw [e] at hx
      exact U.1.neg_mem hx
    · funext i
      fin_cases i <;> simp [matrixAction_apply, Fin.sum_univ_two, changeMatrix, nodeMatrix,
        linearForm, coeff_X, coeff_one]
  | coe a =>
    refine ⟨![x 0 + a • x 1, x 1], pack _ ?_, ?_⟩
    · have e : matrixAction M.W (evaluation (representative (a : OnePoint K)) 2) x =
          fun _ => x 0 + a • x 1 := by
        funext j
        simp [matrixAction_apply, Fin.sum_univ_two, evaluation, representative]
      rwa [e] at hx
    · funext i
      fin_cases i <;> simp [matrixAction_apply, Fin.sum_univ_two, changeMatrix, nodeMatrix,
        linearForm, coeff_X, coeff_one, coeff_C]

-- Project 11 · P.M69405 · lines 52–63. The degree bound lets us
-- insert the denominator by the monomial-span argument directly.
theorem linear_test {Y : Type} [MetricSpace Y] [MetricCone Y]
    {J : ProjectiveInterpolation K M.UnitFiltration Y} (integral : J.IntegralJetSteps)
    (N : Finset (OnePoint K)) (hne : N.Nonempty)
    (Λ : OnePoint K → M.Sub Unit) (s : OnePoint K) (x : Fin 2 → M.W)
    (hx : ∀ v ∈ N, matrixAction M.W (evaluation (representative v) 2) x ∈ (Λ v).1) :
    matrixAction M.W (evaluation (representative s) 2) x ∈
      ((J.interpolate N (fun v => indicatorFiltration (Λ v)) s).step (N.card - 1)).1 := by
  let z := fun v => indicatorFiltration (Λ v)
  have deg : (denominator N id 1).natDegree ≤ 2 * (N.card * 1) := by
    classical
    clear hx hne
    induction N using Finset.induction_on with
    | empty => simp [denominator]
    | @insert v N hv ih =>
      have prod : denominator (insert v N) id 1 =
          linearForm (nodeMatrix (id v)) 0 ^ (2 * 1) * denominator N id 1 := Finset.prod_insert hv
      rw [prod, Finset.card_insert_of_notMem hv]
      exact natDegree_mul_le.trans ((Nat.add_le_add
        (degree_linearForm_pow (nodeMatrix (id v)) 0 (2 * 1)) ih).trans (by omega))
  have coeff : constraints N id 1 (M := M) ⊥ (fun v => (z v).step) 2 ≤
      coefficients N id 1 (M := M) ⊥ (fun v => (z v).step) 2 := by
    have hc := Finset.card_pos.mpr hne
    unfold coefficients
    dsimp only
    rw [min_eq_left (by omega), ← Sub.map_le_iff_le_comap3]
    exact GapFrame.polynomial_of_monomials (GapFrame.shift_mem (N := N) (R := 1) (z := z))
      (Nat.add_le_add_left deg _)
  have idx : (((N.card * 1 : ℕ) : ℤ) - ⌈(N.card : ℝ) - 1⌉ + 1).toNat = 2 := by
    rw [Int.ceil_sub_one, Int.ceil_natCast]
    omega
  change _ ∈ ((J.interpolate N z s).step (N.card - 1)).1
  rw [integral N z s 1 (fun _ _ => integral_indicator _), output]
  dsimp only [id_eq]
  rw [idx, sup_bot_eq]
  refine ⟨x, coeff ?_, rfl⟩
  rw [constraints, ← Finset.inf_univ_eq_iInf, Sub.mem_finset_inf]
  intro v _
  rw [Sub.pow_bot, sup_bot_eq]
  simpa only [z, Nat.cast_one, id_eq] using local_pair (M := M) (hx v v.2)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
