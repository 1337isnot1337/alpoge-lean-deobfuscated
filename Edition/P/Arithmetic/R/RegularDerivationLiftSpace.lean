/- Reading edition
Builds the unique lift of a constant derivation with a prescribed value on the frame
coordinate, and the submodule of derivations regular at every place. For coprime plane
presentations it bounds the dimension by m + n + 3 − 2g.
-/

import P.Arithmetic.D.DerivationPoleOrderBounds
import P.Arithmetic.P.PlaneCurveMonomialIndependence
import P.Arithmetic.D.DerivationDimensionCounts

namespace ArithmeticCore.ValuedFunctionFields.curve2.RegularDerivationLifts

open ArithmeticCore.ValuedFunctionFields

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

noncomputable def lift (hP : DerivationLiftProperty) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    Derivation ℤ F F :=
  ((hP Ω F X).1 p.1 p.2).exists.choose

theorem lift_spec2 (hP : DerivationLiftProperty) (X : Frame Ω F) (p : Derivation ℤ Ω Ω × F) :
    ExtendsDerivation p.1 (lift hP X p) ∧ lift hP X p X.x = p.2 :=
  ((hP Ω F X).1 p.1 p.2).exists.choose_spec

theorem eq_lift_of_extends (hP : DerivationLiftProperty) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (h : ExtendsDerivation d a) : a = lift hP X (d, a X.x) :=
  ((hP Ω F X).1 d (a X.x)).unique ⟨h, rfl⟩ (lift_spec2 hP X (d, a X.x))

noncomputable def liftLinearMap2 (hP : DerivationLiftProperty) (X : Frame Ω F) :
    (Derivation ℤ Ω Ω × F) →ₗ[Ω] Derivation ℤ F F where
  toFun := lift hP X
  map_add' p q := by
    refine ((hP Ω F X).1 (p.1 + q.1) (p.2 + q.2)).unique (lift_spec2 hP X (p + q))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.add_apply, (lift_spec2 hP X p).1 z, (lift_spec2 hP X q).1 z,
        Derivation.add_apply, map_add]
    · rw [Derivation.add_apply, (lift_spec2 hP X p).2, (lift_spec2 hP X q).2]
  map_smul' c p := by
    show lift hP X (c • p) = c • lift hP X p
    refine ((hP Ω F X).1 (c • p.1) (c • p.2)).unique (lift_spec2 hP X (c • p))
      ⟨fun z => ?_, ?_⟩
    · rw [Derivation.smul_apply, (lift_spec2 hP X p).1 z, Derivation.smul_apply, Algebra.smul_def,
        smul_eq_mul, map_mul]
    · rw [Derivation.smul_apply, (lift_spec2 hP X p).2]

def regularDerivations (hL : FunctionFieldInputs) : Submodule Ω (Derivation ℤ F F) where
  carrier := {a | ∀ Q : Place5 Ω F, Q.OrderAtLeast3 0 (a Q.uniformizer5)}
  add_mem' {a b} ha hb Q := by
    rw [Derivation.add_apply]
    exact hL.dualSpan Ω F Q 0 _ _ (ha Q) (hb Q)
  zero_mem' Q := by
    rw [Derivation.zero_apply]
    exact Q.upperTail_zero2 0
  smul_mem' c a ha Q := by
    rw [Derivation.smul_apply, Algebra.smul_def]
    simpa using Q.bounded_mul67 hL.existence3 (Q.ordGe_zero_algebraMap hL.valZero c) (ha Q)

variable [Algebra ℂ Ω]

noncomputable def regularLiftPairs (hL : FunctionFieldInputs) (hP : DerivationLiftProperty) (X : Frame Ω F) :
    Submodule Ω (complexDerivations Ω × F) :=
  (regularDerivations hL).comap ((liftLinearMap2 hP X).comp ((complexDerivations Ω).subtype.prodMap LinearMap.id))

theorem mem_regular_lift_pairs_iff (hL : FunctionFieldInputs) (hP : DerivationLiftProperty) (X : Frame Ω F) (p : complexDerivations Ω × F) :
    p ∈ regularLiftPairs hL hP X ↔ lift hP X ((p.1 : Derivation ℤ Ω Ω), p.2) ∈ regularDerivations (Ω := Ω) (F := F) hL :=
  Iff.rfl

omit [Algebra ℂ Ω] in
theorem lift_zero_mem_regular (hL : FunctionFieldInputs) (hP : DerivationLiftProperty) (X : Frame Ω F) {f : F}
    (hf : f ∈ X.R (-1) 0) : lift hP X (0, f) ∈ regularDerivations (Ω := Ω) (F := F) hL := by
  set e : Derivation ℤ F F := f • X.D.restrictScalars ℤ with heDef2
  have he : ExtendsDerivation (0 : Derivation ℤ Ω Ω) e := fun c => by simp [e]
  have hex : e X.x = f := by simp [e, X.hD]
  have h := eq_lift_of_extends hP X he
  rw [hex] at h
  rw [← h]
  intro Q
  have hz := Q.order_uniformizer hL.valNeZero
  obtain ⟨-, hK⟩ := X.canonical_order_eq_neg_order_deriv hL.valZero hL.valMul2 hL.valInv hL.valSub2 Q hz
  have hSpace := (hL.spaceMono Ω F _ f).mp hf Q
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul, neg_one_mul, neg_neg, hK] at hSpace
  have h2 := Q.bounded_mul67 hL.existence3 hSpace (Or.inr le_rfl : Q.OrderAtLeast3 (Q.order3 (X.D Q.uniformizer5)) (X.D Q.uniformizer5))
  simpa [e] using h2

theorem finrank_ker_add_finrank_le_regular_lifts (hL : FunctionFieldInputs) (hP : DerivationLiftProperty) (X : Frame Ω F)
    [Module.Finite Ω (complexDerivations Ω)] [Module.Finite Ω (regularLiftPairs hL hP X)]
    (θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω)
    (hθ : ∀ d, θ d = 0 ↔ ∃ a, ExtendsDerivation d a ∧ ∀ P : Place5 Ω F, P.OrderAtLeast3 0 (a P.uniformizer5)) :
    Module.finrank Ω (LinearMap.ker (θ.domRestrict (complexDerivations Ω))) +
      Module.finrank Ω (X.R (-1) 0) ≤ Module.finrank Ω (regularLiftPairs hL hP X) := by
  set fs : regularLiftPairs hL hP X →ₗ[Ω] complexDerivations Ω :=
    (LinearMap.fst Ω (complexDerivations Ω) F).comp (regularLiftPairs hL hP X).subtype with hFrameEstimate
  have hrn := LinearMap.finrank_range_add_finrank_ker fs
  have h1 : LinearMap.ker (θ.domRestrict (complexDerivations Ω)) ≤ LinearMap.range fs := by
    intro d hd
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hd
    obtain ⟨a, ha, hreg⟩ := (hθ d).mp hd
    refine ⟨⟨(d, a X.x), ?_⟩, rfl⟩
    rw [mem_regular_lift_pairs_iff, ← eq_lift_of_extends hP X ha]
    exact hreg
  set j : X.R (-1) 0 →ₗ[Ω] regularLiftPairs hL hP X :=
    ((LinearMap.inr Ω (complexDerivations Ω) F).comp (X.R (-1) 0).subtype).codRestrict (regularLiftPairs hL hP X)
      (fun f => lift_zero_mem_regular hL hP X f.2) with hj
  have hInj : Function.Injective j := by
    intro f f' h
    have := congrArg (fun p : regularLiftPairs hL hP X => p.1.2) h
    exact Subtype.ext this
  have h2 : LinearMap.range j ≤ LinearMap.ker fs := by
    rintro _ ⟨f, rfl⟩
    rfl
  have h3 := Submodule.finrank_mono h1
  have h4 := Submodule.finrank_mono h2
  rw [LinearMap.finrank_range_of_inj hInj] at h4
  omega

theorem regular_space_finrank_bound (hL : FunctionFieldInputs) (hP : DerivationLiftProperty) (hD : ChartDerivationReduction) (X : Frame Ω F)
    {m n : ℕ} {c : ℕ × ℕ → Ω} {x y : F} {P : Place5 Ω F} (hX : X.x = x)
    (hCurveData4 : OnePlacePlaneModel F m n c x y P) (hmn : m.Coprime n) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hgm : 2 * genus2 Ω F ≤ m) (hgn : 2 * genus2 Ω F ≤ n)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ (c '' le_ack_five_factorial_add m n)) Ω) :
    Module.Finite Ω (regularLiftPairs hL hP X) ∧
      Module.finrank Ω (regularLiftPairs hL hP X) + 2 * genus2 Ω F ≤ m + n + 3 := by
  have hxm := hCurveData4.pole.1
  have hPole := hCurveData4.pole.2
  have hx0 : x ≠ 0 := fun h => by rw [h, P.valuation_order_zero] at hxm; omega
  have hy0 : y ≠ 0 := fun h => by rw [h, P.valuation_order_zero] at hPole; omega
  have hUpperTail : ∀ (Q : Place5 Ω F) (k : ℕ), Q.OrderAtLeast3 0 (k : F) := fun Q k => by
    simpa using Q.ordGe_zero_algebraMap hL.valZero (k : Ω)
  set L1 := riemannRochSpace2 Ω (Finsupp.single P ((m + 1 : ℕ) : ℤ)) with hLBound2
  set L2 := riemannRochSpace2 Ω (Finsupp.single P ((n + 1 : ℕ) : ℤ)) with hL2
  set stageValue := riemannRochSpace2 Ω (Finsupp.single P ((m + n : ℕ) : ℤ)) with hCubeLower
  have hmem : ∀ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), ExtendsDerivation d a → a ∈ regularDerivations (Ω := Ω) (F := F) hL →
      a x ∈ L1 ∧ a y ∈ L2 ∧ (n : F) * y * a x - (m : F) * x * a y ∈ stageValue := by
    intro d a hl hreg
    refine ⟨(hL.spaceMono Ω F _ _).mpr fun Q => ?_, (hL.spaceMono Ω F _ _).mpr fun Q => ?_,
      (hL.spaceMono Ω F _ _).mpr fun Q => ?_⟩ <;> by_cases hQ : Q = P
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.bounded_mono232 (by push_cast; omega) (order_deriv_ge_neg_pole_order_sub_one hL hl Q (hreg Q) hx0 hxm)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact regular_of_regular_param hL hl Q (hreg Q) (hCurveData4.reg Q hQ).1
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.bounded_mono232 (by push_cast; omega) (order_deriv_ge_neg_pole_order_sub_one hL hl Q (hreg Q) hy0 hPole)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      exact regular_of_regular_param hL hl Q (hreg Q) (hCurveData4.reg Q hQ).2
    · subst hQ
      rw [Finsupp.single_eq_same]
      exact Q.bounded_mono232 (by push_cast; omega) (wronskian_order_bound hL hl Q (hreg Q) hx0 hy0 hxm hPole)
    · rw [Finsupp.single_eq_of_ne hQ, neg_zero]
      have hxQ := (hCurveData4.reg Q hQ).1
      have hReg := (hCurveData4.reg Q hQ).2
      have h1 := Q.bounded_mul67 hL.existence3 (Q.bounded_mul67 hL.existence3 (hUpperTail Q n) hReg)
        (regular_of_regular_param hL hl Q (hreg Q) hxQ)
      have h2 := Q.bounded_mul67 hL.existence3 (Q.bounded_mul67 hL.existence3 (hUpperTail Q m) hxQ)
        (regular_of_regular_param hL hl Q (hreg Q) hReg)
      simp only [add_zero] at h1 h2
      exact Q.bounded_sub8 hL.existence3 hL.dualSpan h1 h2
  let evalDerivation : Derivation ℤ F F →ₗ[Ω] F :=
    { toFun := fun a => a y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let psiMap : regularLiftPairs hL hP X →ₗ[Ω] F × F :=
    LinearMap.prod ((LinearMap.snd Ω (complexDerivations Ω) F).comp (regularLiftPairs hL hP X).subtype)
      (evalDerivation.comp ((liftLinearMap2 hP X).comp (((complexDerivations Ω).subtype.prodMap LinearMap.id).comp
        (regularLiftPairs hL hP X).subtype)))
  have hPsiEq : ∀ p : regularLiftPairs hL hP X, psiMap p = (p.1.2, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) y) :=
    fun p => rfl
  have hx : ∀ p : regularLiftPairs hL hP X, lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2) x = p.1.2 :=
    fun p => hX ▸ (lift_spec2 hP X _).2
  have hPsiMem : ∀ p : regularLiftPairs hL hP X, psiMap p ∈ L1.prod L2 := by
    intro p
    rw [hPsiEq, Submodule.mem_prod]
    obtain ⟨h1, h2, -⟩ := hmem _ _ (lift_spec2 hP X _).1 ((mem_regular_lift_pairs_iff hL hP X p.1).mp p.2)
    exact ⟨hx p ▸ h1, h2⟩
  let Ψ := psiMap.codRestrict (L1.prod L2) hPsiMem
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hp' : psiMap p = 0 := congrArg Subtype.val hp
    rw [hPsiEq, Prod.mk_eq_zero] at hp'
    obtain ⟨hMem, hay⟩ := hp'
    set a := lift hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)
    have hax : a x = 0 := (hx p).trans hMem
    have hsum := coefficient_derivative_relation (lift_spec2 hP X ((p.1.1 : Derivation ℤ Ω Ω), p.1.2)).1 hCurveData4.eq hax hay
    have hc := monomials_linear_independent hL P hx0 hy0 hmn hxm hPole _ hsum
    have hDeriv := derivation_eq_zero_of_algebraic_adjoin hD _ halg _ p.1.1.2 (by
      rintro _ ⟨q, hq, rfl⟩
      exact hc q hq)
    exact Subtype.ext (Prod.ext (Subtype.ext hDeriv) hMem)
  have hFinL1 : Module.Finite Ω L1 := hL.finiteDim Ω F _
  have hFinL2 : Module.Finite Ω L2 := hL.finiteDim Ω F _
  have hFinProd : Module.Finite Ω (L1.prod L2) := Module.Finite.equiv (Submodule.prodEquiv L1 L2).symm
  have hFinite : Module.Finite Ω (regularLiftPairs hL hP X) := Module.Finite.of_injective Ψ hinj
  refine ⟨hFinite, ?_⟩
  obtain ⟨u, hu, hu'⟩ := exists_function_with_exact_pole_order hL P (N := m) (by omega)
  have hRangeNeTop : LinearMap.range Ψ ≠ ⊤ := by
    intro htop
    have hInlMem2 : (⟨(u, 0), Submodule.mem_prod.mpr ⟨hu, L2.zero_mem⟩⟩ : L1.prod L2) ∈
        LinearMap.range Ψ := htop ▸ Submodule.mem_top
    obtain ⟨p, hp⟩ := hInlMem2
    have hp' : psiMap p = (u, 0) := congrArg Subtype.val hp
    rw [hPsiEq, Prod.mk.injEq] at hp'
    obtain ⟨hf, hay⟩ := hp'
    obtain ⟨-, -, h3⟩ := hmem _ _ (lift_spec2 hP X _).1 ((mem_regular_lift_pairs_iff hL hP X p.1).mp p.2)
    rw [hay, hx p, hf, mul_zero, sub_zero] at h3
    have hSpaceP := (hL.spaceMono Ω F _ _).mp h3 P
    rw [Finsupp.single_eq_same] at hSpaceP
    have hu0 : u ≠ 0 := fun h => hu' (Or.inl h)
    have hJointLt : P.order3 u < -m := by
      by_contra h
      exact hu' (Or.inr (by omega))
    have hcz : CharZero Ω := (inferInstance : IsCurveFunctionField Ω F).charZero3
    have hnNeZero : (n : Ω) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hCastEq : (n : F) * y * u = algebraMap Ω F (n : Ω) * (y * u) := by
      rw [map_natCast, mul_assoc]
    rw [hCastEq] at hSpaceP
    rcases hSpaceP with h | h
    · rw [← hCastEq] at h
      simp [hy0, hu0, show (n : F) ≠ 0 from by
        rw [← map_natCast (algebraMap Ω F)]; exact (map_ne_zero _).mpr hnNeZero] at h
    · rw [P.order_const_mul hL.existence3 hL.valZero hnNeZero, hL.existence3 Ω F P y u hy0 hu0, hPole] at h
      push_cast at h
      omega
  have hlt := Submodule.finrank_lt hRangeNeTop
  rw [LinearMap.finrank_range_of_inj hinj, (Submodule.prodEquiv L1 L2).finrank_eq,
    Module.finrank_prod] at hlt
  have hr1 : (Module.finrank Ω L1 : ℤ) = (m + 1 : ℕ) + 1 - genus2 Ω F :=
    finrank_single_point_space hL P (by push_cast; omega)
  have hFinrankEq : (Module.finrank Ω L2 : ℤ) = (n + 1 : ℕ) + 1 - genus2 Ω F :=
    finrank_single_point_space hL P (by push_cast; omega)
  omega

end ArithmeticCore.ValuedFunctionFields.curve2.RegularDerivationLifts
