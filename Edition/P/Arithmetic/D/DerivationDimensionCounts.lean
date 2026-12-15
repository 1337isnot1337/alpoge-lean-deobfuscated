/- Reading edition
Shows that derivations killing ℂ form a space whose dimension equals the transcendence
degree. Also gives Riemann–Roch type dimension formulas for quadratic differential spaces
and single point divisors of large degree.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.curve2.RegularDerivationLifts

open ArithmeticCore.ValuedFunctionFields

def complexDerivations (Ω : Type) [Field Ω] [Algebra ℂ Ω] : Submodule Ω (Derivation ℤ Ω Ω) where
  carrier := {d | VanishesOnComplex d}
  add_mem' := by
    intro a b ha hb c
    rw [Derivation.add_apply, ha c, hb c, add_zero]
  zero_mem' := by
    intro c
    rfl
  smul_mem' := by
    intro r d hd c
    rw [Derivation.smul_apply, hd c, smul_zero]

private theorem eq_zero_of_kills_trdeg_basis (hD : ChartDerivationReduction) {Ω : Type} [Field Ω] [Algebra ℂ Ω] {ι : Type}
    {y : ι → Ω} (hy : IsTranscendenceBasis ℂ y) {d : Derivation ℤ Ω Ω} (hd : VanishesOnComplex d)
    (h0 : ∀ i, d (y i) = 0) : d = 0 := by
  obtain ⟨e, -, he⟩ := (hD ℂ Ω).1 ι y hy 0 0
  have h1 := he d ⟨fun c => by rw [hd c]; rfl, fun i => by rw [h0 i]; rfl⟩
  have h2 := he 0 ⟨fun c => rfl, fun i => rfl⟩
  rw [h1, h2]

theorem complexDerivations_finrank_eq_trdeg (hD : ChartDerivationReduction) (Ω : Type) [Field Ω] [Algebra ℂ Ω] {s : ℕ}
    (hs : Algebra.trdeg ℂ Ω = s) :
    Module.Finite Ω (complexDerivations Ω) ∧ Module.finrank Ω (complexDerivations Ω) = s := by
  have : FaithfulSMul ℂ Ω :=
    (faithfulSMul_iff_algebraMap_injective ℂ Ω).mpr (algebraMap ℂ Ω).injective
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hcard : Cardinal.mk ι = s := hy.cardinalMk_eq_trdeg.trans hs
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ Cardinal.natCast_lt_aleph0 (n := s))
  have := Fintype.ofFinite ι
  have hc : Fintype.card ι = s := by
    rw [Cardinal.mk_fintype] at hcard
    exact_mod_cast hcard
  let f : complexDerivations Ω →ₗ[Ω] (ι → Ω) :=
    { toFun := fun d i => (d : Derivation ℤ Ω Ω) (y i)
      map_add' := fun a b => by ext i; simp
      map_smul' := fun r a => by ext i; simp }
  have hbij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      exact eq_zero_of_kills_trdeg_basis hD hy d.2 (fun i => congrFun hd i)
    · intro v
      obtain ⟨e, ⟨he1, heSecond⟩, -⟩ := (hD ℂ Ω).1 ι y hy 0 v
      exact ⟨⟨e, fun c => by rw [he1 c]; rfl⟩, funext fun i => heSecond i⟩
  let eqv := LinearEquiv.ofBijective f hbij
  refine ⟨Module.Finite.equiv eqv.symm, ?_⟩
  rw [eqv.finrank_eq, Module.finrank_fintype_fun_eq_card, hc]

private def derivationConstants3 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) (hd : VanishesOnComplex d) :
    IntermediateField ℂ Ω where
  carrier := {z | d z = 0}
  mul_mem' := by
    intro a b ha hb
    change d a = 0 at ha
    change d b = 0 at hb
    change d (a * b) = 0
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' := by
    intro a b ha hb
    change d a = 0 at ha
    change d b = 0 at hb
    change d (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := fun c => hd c
  inv_mem' := by
    intro a ha
    change d a = 0 at ha
    change d a⁻¹ = 0
    rw [Derivation.leibniz_inv, ha, smul_zero]

theorem derivation_eq_zero_of_algebraic_adjoin (hD : ChartDerivationReduction) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S : Set Ω)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ S) Ω) (d : Derivation ℤ Ω Ω)
    (hd : VanishesOnComplex d) (hS : ∀ z ∈ S, d z = 0) : d = 0 := by
  set K := IntermediateField.adjoin ℂ S
  have hK : K ≤ derivationConstants3 d hd := IntermediateField.adjoin_le_iff.mpr hS
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  ext z
  have hz : IsAlgebraic K z := Algebra.IsAlgebraic.isAlgebraic z
  exact ((hD K Ω).2 z).mp hz d (fun c => hK c.2)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
private theorem indexWeight_zero3 : (0 : Divisor2 k F).indexWeight = 0 := by
  simp [Divisor2.indexWeight]

omit [IsCurveFunctionField k F] in
private theorem degree_single10 (P : Place5 k F) (n : ℤ) :
    Divisor2.indexWeight (Finsupp.single P n) = n := by
  unfold Divisor2.indexWeight
  exact Finsupp.sum_single_index rfl

theorem finrank_quadratic_eq (hL : FunctionFieldInputs) (X : Frame k F) :
    (Module.finrank k (X.R 2 0) : ℤ) = 3 * genus2 k F - 3 + Module.finrank k (X.R (-1) 0) := by
  have h := hL.degreeMul k F X ((2 : ℤ) • X.K + 0)
  have hK := hL.degreeAdd k F X
  have hE : X.K - ((2 : ℤ) • X.K + 0) = (-1 : ℤ) • X.K + 0 := by abel
  rw [hE, Divisor2.degree_add3, Divisor2.degree_zsmul, indexWeight_zero3, hK] at h
  unfold Frame.R
  linarith

theorem finrank_single_point_space (hL : FunctionFieldInputs) (P : Place5 k F) {N : ℕ}
    (hN : 2 * (genus2 k F : ℤ) - 2 < N) :
    (Module.finrank k (riemannRochSpace2 k (Finsupp.single P (N : ℤ))) : ℤ) = N + 1 - genus2 k F := by
  have h := hL.weightData k F (Finsupp.single P (N : ℤ)) (by rw [degree_single10]; exact hN)
  rw [degree_single10] at h
  exact h

theorem exists_function_with_exact_pole_order (hL : FunctionFieldInputs) (P : Place5 k F) {N : ℕ} (hN : 2 * genus2 k F ≤ N + 1) :
    ∃ u ∈ riemannRochSpace2 k (Finsupp.single P ((N + 1 : ℕ) : ℤ)), ¬ P.OrderAtLeast3 (-N) u := by
  have hE : Finsupp.single P ((N + 1 : ℕ) : ℤ) - Finsupp.single P 1 = Finsupp.single P (N : ℤ) := by
    rw [← Finsupp.single_sub]
    congr 1
    push_cast
    ring
  have h := hL.weightSpec2 k F (Finsupp.single P ((N + 1 : ℕ) : ℤ)) P (by rw [degree_single10]; exact_mod_cast hN)
  rw [hE] at h
  by_contra hno
  push Not at hno
  have hle : riemannRochSpace2 k (Finsupp.single P ((N + 1 : ℕ) : ℤ)) ≤ riemannRochSpace2 k (Finsupp.single P (N : ℤ)) := by
    intro u hu
    have hu' := (hL.spaceMono k F _ u).mp hu
    rw [hL.spaceMono k F]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      simpa using hno u hu
    · simpa [Finsupp.single_apply, Ne.symm hQ] using hu' Q
  have : FiniteDimensional k (riemannRochSpace2 k (Finsupp.single P (N : ℤ))) := hL.finiteDim k F _
  have := Submodule.finrank_mono hle
  omega

end ArithmeticCore.ValuedFunctionFields.curve2.RegularDerivationLifts
