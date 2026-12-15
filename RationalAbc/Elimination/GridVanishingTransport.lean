import RationalAbc.Elimination.NegativeDigitFiltration

/-!
# Strict vanishing under the grid substitution

Original mathematics: Alpöge–Anonymous–Claude, project 11, P.M04901.
Pull the negative digit filtration back along translation (P.M28137).
Bound differences in this filtration before applying Frobenius. The
resulting strict weight bound gives vanishing at the substituted point.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint RationalAbcReading.Certificates
open RationalAbcReading.Membership

open RationalAbcReading.LocalEstimate (weightAbove translateWitt translatedWeightAbove
  mem_weightAbove_iff mul_mem_weightAbove mem_translatedWeightAbove_iff_vanish
  translate_zero translate_add support_translate eval_translate)

noncomputable section
namespace RationalAbcReading.Elimination

section Vanishing
variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {K : Type} [CommRing K] [CharP K p]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {Ξ : ι → MvPolynomial (Fin d) ℤ}

-- Project 11 · P.M04901 · lines 151–186
-- Keep the original pullback filtration and difference before Frobenius.
set_option maxHeartbeats 4000000 in
theorem grid_substitution_vanishing (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ)
    {θ : ℝ} {R : WittCoordinatePolynomial K dep}
    (hR : R ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) 1 θ) :
    evalWitt K dep (gridSubstitution p n K dep Ξ) R ∈
      translatedWeightAbove _ K (integerWittPoint p K z) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let A := WittCoordinatePolynomial K (constantDepth d n)
  let Φ := translatedNegativeDigitFiltration (dep := constantDepth d n) (K := K) n Finset.univ
    (integerWittPoint p K z)
  have hm : Monotone Φ.F := fun x y hxy Q hQ =>
    weightFiltration_mono _ hxy hQ
  have hK : ∀ c : K, algebraMap K A c ∈ Φ.F 0 := fun c => by
    change translateWitt (constantDepth d n) K (integerWittPoint p K z)
      (algebraMap K A c) ∈ (weightFiltration K fun v : WittCoordIdx (constantDepth d n) =>
        -(digitWeight p n Finset.univ v : ℤ)).F 0
    rw [AlgHom.commutes]
    exact constant_mem _ c
  let η : WittFamily p ι A := frobeniusFamily (fun l => n - dep l)
    ((fun l => aeval (wittVariables p (constantDepth d n) K) (Ξ l)) -
      integerWittPoint p A fun l => eval z (Ξ l))
  have e : gridSubstitution p n K dep Ξ =
      mapFamily (algebraMap K A) (integerWittPoint p K fun l => eval z (Ξ l)) + η := by
    have hc : mapFamily (algebraMap K A) (integerWittPoint p K fun l => eval z (Ξ l)) =
        integerWittPoint p A (fun l => eval z (Ξ l)) := by
      funext l
      exact map_intCast _ _
    dsimp only [η]
    rw [frobeniusFamily_sub, frobeniusFamily_integer, hc, gridSubstitution, add_sub_cancel]
  have h : evalWitt K dep η (translateWitt dep K
      (integerWittPoint p K fun l => eval z (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine evalWitt_mem_filtration Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · have hj' : j < n := hj.trans_le (hn l)
      have hdiff : DegreeBound Φ (-1) j
          (aeval (wittVariables p (constantDepth d n) K) (Ξ l) -
            aeval (integerWittPoint p A z) (Ξ l)) := by
        refine weight_of_aeval_difference hm (by norm_num) (fun i => intCast_degreeBound _) (fun i => ?_) _
        have hv := translated_variable_weight (p := p) (K := K)
          (dep := constantDepth d n) (n := n) Finset.univ (integerWittPoint p K z) i
          (show j < constantDepth d n i from hj')
        have hc : mapFamily (C : K →+* A) (integerWittPoint p K z) i =
            integerWittPoint p A z i := map_intCast _ _
        rw [hc] at hv
        change DegreeBound Φ (-1) j
          (wittVariables p (constantDepth d n) K i - integerWittPoint p A z i)
        simpa only [Finset.mem_univ, if_true, constantDepth, Nat.sub_self, pow_zero, neg_one_mul] using hv
      have hdiff' : DegreeBound Φ (-1) j
          (((fun l => aeval (wittVariables p (constantDepth d n) K) (Ξ l)) -
            integerWittPoint p A fun l => eval z (Ξ l)) l) := by
        rw [Pi.sub_apply]
        change DegreeBound Φ (-1) j
          (aeval (wittVariables p (constantDepth d n) K) (Ξ l) -
            ((eval z (Ξ l) : ℤ) : WittVector p A))
        rw [← integer_witt_aeval (p := p) (S := A) z (Ξ l)]
        exact hdiff
      exact frobeniusFamily_weight (fun l => n - dep l) _ l hdiff' (le_refl j)
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, grid_scaled_slot_sum hn]
      exact mul_lt_mul_of_pos_right (mem_weightAbove_iff.1
        (show translateWitt dep K (integerWittPoint p K fun l => eval z (Ξ l)) R ∈
          weightAbove p dep K 1 θ from hR) a ha) (by positivity)
  rw [eval_translate, ← e] at h
  change translateWitt (constantDepth d n) K (integerWittPoint p K z)
    (evalWitt K dep (gridSubstitution p n K dep Ξ) R) ∈ weightAbove p _ K 1 θ
  refine mem_weightAbove_iff.2 fun a ha => ?_
  have h1 := mem_weightFiltration.1
    (show translateWitt (constantDepth d n) K (integerWittPoint p K z)
        (evalWitt K dep (gridSubstitution p n K dep Ξ) R) ∈
        (weightFiltration K fun v : WittCoordIdx (constantDepth d n) =>
          -(digitWeight p n Finset.univ v : ℤ)).F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) from h) a ha
  have h2 : Finsupp.weight (fun v : WittCoordIdx (constantDepth d n) =>
      -(digitWeight p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (digitWeight p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_cast]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp,
    Int.cast_natCast, grid_digit_weight_sum] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end Vanishing

end RationalAbcReading.Elimination
