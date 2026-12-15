/- Reading edition
Proves the automorphism action on places is a bijective group action with finite periods,
the pullback on differentials is multiplicative, and fixed places carry multiplicative
rotation characters on valuations.
-/

import P.Arithmetic.D.DependencyStatementsForAutomorphismBounds
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace ActionLemmas

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem mem_action_iff (φ : K ≃ₐ[L] K) (P : Place5 L K) (x : K) : x ∈ (act2 φ P).R ↔ φ.symm x ∈ P.R := Iff.rfl

theorem placeAction_mul (φ ψ : K ≃ₐ[L] K) (P : Place5 L K) : act2 (φ * ψ) P = act2 φ (act2 ψ P) := by
  apply Place5.ext_of_valuation_subring_eq
  ext x
  rw [mem_action_iff, mem_action_iff, mem_action_iff]
  have : (φ * ψ).symm x = ψ.symm (φ.symm x) := by
    apply (φ * ψ).injective
    simp [AlgEquiv.mul_apply]
  rw [this]

theorem placeAction_one (P : Place5 L K) : act2 1 P = P := by
  apply Place5.ext_of_valuation_subring_eq
  ext x
  rw [mem_action_iff]
  have : (1 : K ≃ₐ[L] K).symm x = x := by
    apply (1 : K ≃ₐ[L] K).injective
    simp
  rw [this]

theorem placeAction_pow (φ : K ≃ₐ[L] K) (n : ℕ) : act2 (φ ^ n) = (act2 φ)^[n] := by
  induction n with
  | zero => funext P; simp only [pow_zero, Function.iterate_zero, id_eq]; exact placeAction_one P
  | succ n ih => funext P; rw [pow_succ, placeAction_mul, ih, Function.iterate_succ_apply]

theorem placeAction_bijective (φ : K ≃ₐ[L] K) : Function.Bijective (act2 φ) :=
  Function.bijective_iff_has_inverse.2 ⟨act2 φ⁻¹, fun P => by rw [← placeAction_mul, inv_mul_cancel, placeAction_one],
    fun P => by rw [← placeAction_mul, mul_inv_cancel, placeAction_one]⟩

theorem period_pos_and_dvd_order (φ : K ≃ₐ[L] K) (hφ : IsOfFinOrder φ) (P : Place5 L K) :
    0 < orbitLength φ P ∧ orbitLength φ P ∣ orderOf φ := by
  have hp : Function.IsPeriodicPt (act2 φ) (orderOf φ) P := by
    show (act2 φ)^[orderOf φ] P = P
    rw [← placeAction_pow, pow_orderOf_eq_one, placeAction_one]
  exact ⟨hp.minimalPeriod_pos hφ.orderOf_pos, hp.minimalPeriod_dvd⟩

theorem pull_apply2 (X : Frame L K) (φ : K ≃ₐ[L] K) (q : K) : pull X φ q = φ q * X.D (φ X.x) ^ 2 := rfl

theorem pull_one (X : Frame L K) : pull X 1 = 1 := by
  apply LinearMap.ext; intro f
  rw [pull_apply2, AlgEquiv.one_apply, AlgEquiv.one_apply, X.hD, one_pow, mul_one, Module.End.one_apply]

theorem pull_mul (integerSteps : DifferentialTransportCompat) (X : Frame L K) (φ ψ : K ≃ₐ[L] K) :
    pull X (φ * ψ) = pull X φ * pull X ψ := by
  apply LinearMap.ext; intro f
  rw [Module.End.mul_apply, pull_apply2, pull_apply2, pull_apply2, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    map_mul, map_pow, (integerSteps L K K X X φ).2.1 (ψ X.x)]
  ring

theorem pull_pow (integerSteps : DifferentialTransportCompat) (X : Frame L K) (φ : K ≃ₐ[L] K) (n : ℕ) : pull X (φ ^ n) = pull X φ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact pull_one X
  | succ n ih => rw [pow_succ, pow_succ, pull_mul integerSteps, ih]

theorem translateWitt (hC : FunctionFieldInputs) (φ : K ≃ₐ[L] K) (P : Place5 L K) (f : K) :
    (act2 φ P).order3 (φ f) = P.order3 f ∧ (act2 φ P).val (φ f) = P.val f :=
  hC.inertiaBase L K K ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem order_val_apply_of_fixed (hC : FunctionFieldInputs) (φ : K ≃ₐ[L] K) (P : Place5 L K) (h : act2 φ P = P) (f : K) :
    P.order3 (φ f) = P.order3 f ∧ P.val (φ f) = P.val f := by
  have := translateWitt hC φ P f
  rw [h] at this
  exact this

theorem lift_argument_one (hC : FunctionFieldInputs) (P : Place5 L K) : localMultiplier 1 P = 1 := by
  unfold localMultiplier
  rw [AlgEquiv.one_apply, div_self (P.uniformizer_ne_zero4 hC.valNeZero), P.val_one2 hC]

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem apply_div_order_val (hC : FunctionFieldInputs) (φ : K ≃ₐ[L] K) (P : Place5 L K) (h : act2 φ P = P) (f : K) (hf : f ≠ 0) :
    P.order3 (φ f / f) = 0 ∧ P.val (φ f / f) = localMultiplier φ P ^ P.order3 f := by
  have hM := hC.existence3
  refine ⟨by rw [P.order_div9 hM (inj φ f hf) hf, (order_val_apply_of_fixed hC φ P h f).1, sub_self], ?_⟩
  have hz := P.order_uniformizer hC.valNeZero
  have hCoordNe8 := P.uniformizer_ne_zero4 hC.valNeZero
  obtain ⟨m, hm⟩ : ∃ m, m = P.order3 f := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨u, hu⟩ : ∃ u, u = f * P.uniformizer5 ^ (-m) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero hf (zpow_ne_zero _ hCoordNe8)
  have hValZero : P.order3 u = 0 := by
    rw [hu, hM L K P _ _ hf (zpow_ne_zero _ hCoordNe8), P.order_zpow2 hM hCoordNe8, hz, hm]; ring
  have hfu : f = u * P.uniformizer5 ^ m := by
    rw [hu, mul_assoc, ← zpow_add₀ hCoordNe8, neg_add_cancel, zpow_zero, mul_one]
  have hPhiNe := inj φ _ hCoordNe8
  have hs0 : φ P.uniformizer5 / P.uniformizer5 ≠ 0 := div_ne_zero hPhiNe hCoordNe8
  have ha : P.order3 (φ P.uniformizer5 / P.uniformizer5) = 0 := by
    rw [P.order_div9 hM hPhiNe hCoordNe8, (order_val_apply_of_fixed hC φ P h _).1, sub_self]
  have hb : P.order3 (φ u / u) = 0 := by rw [P.order_div9 hM (inj φ _ hu0) hu0, (order_val_apply_of_fixed hC φ P h _).1, sub_self]
  have hRatio21 : φ f / f = φ u / u * (φ P.uniformizer5 / P.uniformizer5) ^ m := by
    rw [hfu, map_mul, map_zpow₀, div_zpow]
    have := inj φ _ hu0
    field_simp
  have hvb : P.val (φ u / u) = 1 := by
    rw [P.val_div5 hC (Or.inr ((order_val_apply_of_fixed hC φ P h u).1.trans hValZero).ge) hu0 hValZero, (order_val_apply_of_fixed hC φ P h u).2]
    exact div_self ((P.val_ne_zero_iff2 hC hu0 (Or.inr hValZero.ge)).2 hValZero)
  have hPowValZero : P.order3 ((φ P.uniformizer5 / P.uniformizer5) ^ m) = 0 := by rw [P.order_zpow2 hM hs0, ha, mul_zero]
  rw [hRatio21, P.val_mul50 hM hC.dualSpan hC.valZero hC.valMul (Or.inr hb.ge) (Or.inr hPowValZero.ge), hvb, one_mul,
    P.val_zpow hC hs0 ha]
  rfl

theorem pull_div_order_val (hC : FunctionFieldInputs) (integerSteps : DifferentialTransportCompat) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : Place5 L K)
    (h : act2 φ P = P) (q : K) (hq : q ≠ 0) :
    P.order3 (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = localMultiplier φ P ^ (P.order3 q + 2 * X.K P + 2) := by
  have hM := hC.existence3
  have hz := P.order_uniformizer hC.valNeZero
  have hCoordNe8 := P.uniformizer_ne_zero4 hC.valNeZero
  obtain ⟨hDz, hK⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hz
  have hu : P.order3 (φ P.uniformizer5) = 1 := (order_val_apply_of_fixed hC φ P h _).1.trans hz
  have hu0 := inj φ _ hCoordNe8
  obtain ⟨hKVal, hK'⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hu
  have hc := (integerSteps L K K X X φ).1
  have hDerivEq := (integerSteps L K K X X φ).2.1 P.uniformizer5
  have hDPhiNe := inj φ _ hDz
  obtain ⟨s, hs⟩ : ∃ s, s = X.D (φ P.uniformizer5) / φ P.uniformizer5 * P.uniformizer5 / X.D P.uniformizer5 := ⟨_, rfl⟩
  have ha0 : X.D (φ P.uniformizer5) / φ P.uniformizer5 ≠ 0 := div_ne_zero hKVal hu0
  have hs0 : s ≠ 0 := by rw [hs]; exact div_ne_zero (mul_ne_zero ha0 hCoordNe8) hDz
  have hsValZero : P.order3 s = 0 := by
    rw [hs, P.order_div9 hM (mul_ne_zero ha0 hCoordNe8) hDz, hM L K P _ _ ha0 hCoordNe8, P.order_div9 hM hKVal hu0, hz, hu]
    linarith [hK, hK']
  have hValDeriv := hC.dualCount L K X P (φ P.uniformizer5) hu0
  rw [hu, Int.cast_one] at hValDeriv
  have hLogDerivTail : P.OrderAtLeast3 (-(X.K P) - 1) (X.D (φ P.uniformizer5) / φ P.uniformizer5) := by
    rw [P.upperTail_iff_of_ne_zero ha0, P.order_div9 hM hKVal hu0, hu, hK']
    linarith
  have hsVal := hC.basisBound L K X P P.uniformizer5 _ hz hLogDerivTail
  have hvs : P.val s = 1 := by rw [hs, ← hsVal, hValDeriv]
  have hw0 : (P.uniformizer5 / X.D P.uniformizer5) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero hCoordNe8 hDz)
  have hqNe : q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2 ≠ 0 := mul_ne_zero hq hw0
  obtain ⟨ho, hOrd⟩ := apply_div_order_val hC φ P h _ hqNe
  have hValProd : P.order3 (q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2) = P.order3 q + 2 * X.K P + 2 := by
    rw [hM L K P _ _ hq hw0, P.order_pow18 hM (div_ne_zero hCoordNe8 hDz), P.order_div9 hM hCoordNe8 hDz, hz, hK]
    push_cast; ring
  have hRatio21 : pull X φ q / q =
      φ (q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2) / (q * (P.uniformizer5 / X.D P.uniformizer5) ^ 2) * s ^ 2 := by
    rw [pull_apply2, hs, map_mul, map_pow, map_div₀, hDerivEq]
    field_simp
    try ring
  have hSqValZero : P.order3 (s ^ 2) = 0 := by rw [P.order_pow18 hM hs0, hsValZero, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [hRatio21, hM L K P _ _ (div_ne_zero (inj φ _ hqNe) hqNe) (pow_ne_zero _ hs0), ho, hSqValZero, add_zero]
  · rw [hRatio21, P.val_mul50 hM hC.dualSpan hC.valZero hC.valMul (Or.inr ho.ge) (Or.inr hSqValZero.ge), hOrd,
      P.val_pow2 hC (Or.inr hsValZero.ge), hvs, one_pow, mul_one, hValProd]

theorem multiplier_mul (hC : FunctionFieldInputs) (φ ψ : K ≃ₐ[L] K) (P : Place5 L K) (h : act2 φ P = P) (h' : act2 ψ P = P) :
    localMultiplier (φ * ψ) P = localMultiplier φ P * localMultiplier ψ P := by
  have hCoordNe8 := P.uniformizer_ne_zero4 hC.valNeZero
  have hu0 := inj φ _ hCoordNe8
  have ho := (apply_div_order_val hC ψ P h' P.uniformizer5 hCoordNe8).1
  have hComp := order_val_apply_of_fixed hC φ P h (ψ P.uniformizer5 / P.uniformizer5)
  have hRatio21 : (φ * ψ) P.uniformizer5 / P.uniformizer5 = φ (ψ P.uniformizer5 / P.uniformizer5) * (φ P.uniformizer5 / P.uniformizer5) := by
    rw [AlgEquiv.mul_apply, map_div₀]
    field_simp
  have hb : P.order3 (φ P.uniformizer5 / P.uniformizer5) = 0 := (apply_div_order_val hC φ P h _ hCoordNe8).1
  unfold localMultiplier
  rw [hRatio21, P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (Or.inr (hComp.1.trans ho).ge) (Or.inr hb.ge),
    hComp.2, mul_comm]

end ActionLemmas

theorem group_action_holds : GroupActionGoal := by
  intro hC integerSteps L K _ _ _ _ X
  exact ⟨fun P => ⟨ActionLemmas.placeAction_one P, ActionLemmas.lift_argument_one hC P⟩, ActionLemmas.pull_one X, fun φ ψ =>
    ⟨ActionLemmas.placeAction_mul φ ψ, ActionLemmas.pull_mul integerSteps X φ ψ, fun n => ⟨ActionLemmas.placeAction_pow φ n, ActionLemmas.pull_pow integerSteps X φ n⟩,
      ActionLemmas.placeAction_bijective φ, ActionLemmas.translateWitt hC φ, fun hφ P => ActionLemmas.period_pos_and_dvd_order φ hφ P,
      fun P h => ⟨ActionLemmas.apply_div_order_val hC φ P h, ActionLemmas.pull_div_order_val hC integerSteps X φ P h, ActionLemmas.multiplier_mul hC φ ψ P h⟩⟩⟩

end ArithmeticCore.ValuedFunctionFields.CurveAutomorphisms
