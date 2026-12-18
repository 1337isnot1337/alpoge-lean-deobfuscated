/- Reading edition
Derives a bound for indexed entries under the stated domain, prime and matrix hypotheses
using the growth assumptions on the bounding function.
-/

import P.SpecialPoints.E.EffectiveModelAndReductionSpecs
import P.SpecialPoints.K.KillingFormAndCongruenceReduction
import P.SpecialPoints.S.ScaleBoundsForLieDomainOperations
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.M.OrbitVanishing
open PureShimura2 PureShimura2.L Matrix Filter PureShimuraBounds2.K

theorem prime_parameter_entry_bound {F : ℕ → ℕ} (G : MonotoneWithAckermannLowerBound F) : PrimeSimilitudeHeightBound (hxPolar F) := by
  intro D c 𝔱 R r w m h δ ⟨sd, exists_model_with_given_periods, al, _⟩ hr rR ⟨model, hm, β, _, _, e, hModelSpec⟩ t i j
  have b := sd.1
  have := equivalenceExtension.hcLe3 everyAtom.real_equivalence_extension b
  have : DomainSizeBound (hcLe3 b) D 0 := ⟨sd⟩
  have : smallCols ℝ (hcLe3 b) c 0 := ⟨al⟩
  have : smallCols ℝ (hcLe3 b) (D.twistedKillingForm c) 12 := ⟨degreeBlock (hcLe3 b) 12⟩
  have : levelPowerOperator (hcLe3 b) r 0 := ⟨rR⟩
  have fx : realMatrix δ *ᵥ c = c := (realSpan_le_iff (W := LinearMap.eqLocus (realMatrix δ).mulVecLin .id)).2
    (fun a k => (realMatrix_mulVec_cast δ a).trans (congrArg countable_algebraicClosure_rat (t.2.1 a k))) exists_model_with_given_periods.1.2.2
  have q := Z.GenericValueBounds.period_quadratic_form_invariant (L := D.L) (realMatrix_mul_ad_eq_ad_mul hm) ((ratMatrixToReal_mul δ β).symm.trans ((congrArg realMatrix e).trans realMatrix_one)) c (Pi.single j 1)
  rw [fx] at q
  obtain ⟨v, hKillingMulVec⟩ : ∃ v, killingMatrix2 D.L ℝ *ᵥ v = Pi.single i 1 :=
    ⟨(killingMatrix2 D.L ℝ)⁻¹ *ᵥ Pi.single i 1, by rw [mulVec_mulVec, mul_nonsing_inv _ (killing_det_ne_zero D.mem).isUnit, one_mulVec]⟩
  have k := (everyAtom.upperRay _ ((hcLe3 b).exists_model_with_given_periods 40)).1 (fun s => ∀ u : Vec2 D.n ℝ, u ⬝ᵥ D.twistedKillingForm c *ᵥ u = D.twistedKillingForm c j j → |u i| ≤ s) (predicate_bound_of_prod_unit (hcLe3 b) 40)
    ((eventually_ge_atTop (D.twistedKillingForm c j j * (v ⬝ᵥ extendModuli D.L c *ᵥ v) + 1)).mono fun s l u e => by
      have := Z.GenericValueBounds.killing_pairing_sq_le (connectedComponentIn_subset _ _ exists_model_with_given_periods.1.1) u v
      rw [hKillingMulVec, dotProduct_single_one, show u ⬝ᵥ extendModuli D.L c *ᵥ u = _ from e, ← sq_abs] at this
      nlinarith [sq_nonneg (|u i| - 1), abs_nonneg (u i)]).frequently _ le_rfl _ (q.trans (by rw [mulVec_single_one, single_one_dotProduct]; rfl))
  rw [mulVec_single_one] at k
  replace k : |((δ i j : ℚ) : ℝ)| ≤ ((hcLe3 b).affineLineGrading 41 : ℕ) := k.trans_eq (congrArg _ ((hcLe3 b).succ_of_scale_by_q 40).symm)
  replace k : |δ i j| ≤ ((hcLe3 b).affineLineGrading 41 : ℕ) := by exact_mod_cast k
  have n := Rat.coe_int_num_of_den_eq_one (hModelSpec i j).1
  have l : (hcLe3 b).affineLineGrading 42 ≤ hxPolar F R := aLeM G (j := 42) (n := 99) (by decide) R
  refine Z.GenericValueBounds.bounded_root_of_linear_relation (u := r) (v := (r * δ i j).num) (Nat.cast_pos.2 model) (Nat.cast_le.2 ((le_affineLineGrading_of_le (hcLe3 b) r 42).trans l))
    (le_trans ?_ (Nat.cast_le.2 ((le_affineLineGrading_of_le (hcLe3 b) (r * (hcLe3 b).affineLineGrading 41) 42).trans l))) (by rw [n, Int.cast_natCast])
  have : |((r * δ i j).num : ℚ)| ≤ r * ((hcLe3 b).affineLineGrading 41 : ℕ) := by rw [n, abs_mul, Nat.abs_cast]; gcongr
  exact_mod_cast this

end PureShimuraBounds2.M.OrbitVanishing
