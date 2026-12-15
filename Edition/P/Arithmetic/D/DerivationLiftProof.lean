/- Reading edition
Shows a frame coordinate is transcendental, that constant derivations lift to the function
field, that derivations killing constants and x vanish, and assembles the derivation
lifting axioms.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

namespace DerivationLiftProof

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem hWitness (X : Frame k F) (f h : F) : scaledDerivation2 X f h = f * X.D h := rfl

theorem frame_x_transcendental (X : Frame k F) : Transcendental k X.x := by
  haveI : CharZero k := IsCurveFunctionField.charZero3 (F := F)
  intro hx
  have hi : IsIntegral k X.x := hx.isIntegral
  have hsep : (minpoly k X.x).Separable := (minpoly.irreducible hi).separable
  have h0 := X.D.map_aeval (minpoly k X.x) X.x
  rw [minpoly.aeval, X.D.map_zero, X.hD, smul_eq_mul, mul_one] at h0
  exact hsep.aeval_derivative_ne_zero (minpoly.aeval k X.x) h0.symm

theorem exists_derivation_lift (hC : FunctionFieldInputs) (X : Frame k F) (d : Derivation ℤ k k) :
    ∃ a : Derivation ℤ F F, ExtendsDerivation d a := by
  haveI : CharZero k := IsCurveFunctionField.charZero3 (F := F)
  have hnc : ∀ c : k, X.x ≠ algebraMap k F c := fun c h => by
    have := X.hD; rw [h, X.D.map_algebraMap] at this; exact zero_ne_one this
  haveI : FiniteDimensional (IntermediateField.adjoin k {X.x}) F := (hC.poleDegree k F X.x hnc).1
  let x' : IntermediateField.adjoin k {X.x} := ⟨X.x, IntermediateField.mem_adjoin_simple_self k X.x⟩
  have ht : Transcendental k x' := by
    rw [← transcendental_algebraMap_iff (algebraMap (IntermediateField.adjoin k {X.x}) F).injective]
    exact frame_x_transcendental X
  have htop : IntermediateField.adjoin k {x'} = ⊤ := by
    apply IntermediateField.map_injective (IntermediateField.adjoin k {X.x}).val
    rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  obtain ⟨A₁, hA₁, -⟩ := hC.setupB k (IntermediateField.adjoin k {X.x}) x' ht htop d 0
  haveI : CharZero (IntermediateField.adjoin k {X.x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {X.x})).injective
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin k {X.x}) F := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨A, hA, -⟩ := hC.setupA (IntermediateField.adjoin k {X.x}) F A₁
  refine ⟨A, fun c => ?_⟩
  rw [IsScalarTower.algebraMap_apply k (IntermediateField.adjoin k {X.x}) F, hA, hA₁,
    ← IsScalarTower.algebraMap_apply]

theorem derivation_eq_zero_of_kills_base_and_x (hC : FunctionFieldInputs) (X : Frame k F) (δ : Derivation ℤ F F)
    (hk : ∀ c : k, δ (algebraMap k F c) = 0) (hx : δ X.x = 0) : δ = 0 := by
  let l : F →ₗ[k] F :=
    { toFun := δ, map_add' := δ.map_add, map_smul' := fun c f => by
        rw [Algebra.smul_def, δ.leibniz, hk]; simp [Algebra.smul_def] }
  let deriv : Derivation k F F := Derivation.mk' l (fun a b => δ.leibniz a b)
  have h := hC.valInv k F X.D deriv X.x X.hD
  ext f
  have := congrArg (fun D : Derivation k F F => D f) h
  simpa [deriv, l, hx] using this

theorem derivation_zpow_eq_mul_log_deriv (a : Derivation ℤ F F) {u : F} (hu : u ≠ 0) (n : ℤ) :
    a (u ^ n) = n * u ^ n * (a u / u) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one₀ hu, a.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  | pred m ih =>
    rw [zpow_sub_one₀ hu, a.leibniz, ih, a.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

end DerivationLiftProof

open DerivationLiftProof in
theorem derivation_lift_axioms : DerivationLiftStep := by
  intro hC k F _ _ _ _ X
  have hConstZero : ∀ f (c : k), scaledDerivation2 X f (algebraMap k F c) = 0 := fun f c => by
    rw [hWitness, X.D.map_algebraMap, mul_zero]
  have hDerivX : ∀ f, scaledDerivation2 X f X.x = f := fun f => by rw [hWitness, X.hD, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d f
    obtain ⟨a₀, h₀⟩ := exists_derivation_lift hC X d
    refine ⟨a₀ + scaledDerivation2 X (f - a₀ X.x), ⟨fun c => ?_, ?_⟩, ?_⟩
    · rw [Derivation.add_apply, h₀, hConstZero, add_zero]
    · rw [Derivation.add_apply, hDerivX]; ring
    · rintro a' ⟨h', hx'⟩
      have := derivation_eq_zero_of_kills_base_and_x hC X (a' - (a₀ + scaledDerivation2 X (f - a₀ X.x))) (fun c => by
          rw [Derivation.sub_apply, Derivation.add_apply, h', h₀, hConstZero]; ring)
        (by rw [Derivation.sub_apply, Derivation.add_apply, hDerivX, hx']; ring)
      exact sub_eq_zero.mp this
  · intro f
    exact ⟨fun c => by rw [hConstZero, Derivation.zero_apply, map_zero], fun h => rfl⟩
  · intro n f g q
    simp only [weightedLieDerivative, hWitness, X.hD, mul_one, map_add, map_sub, Derivation.leibniz, Derivation.map_intCast,
      smul_eq_mul, mul_zero, add_zero]
    ring
  · intro d a ha
    refine ⟨fun a' ha' => ?_, fun n z q hz => ?_⟩
    · have := derivation_eq_zero_of_kills_base_and_x hC X (a' - (a + scaledDerivation2 X (a' X.x - a X.x))) (fun c => by
          rw [Derivation.sub_apply, Derivation.add_apply, ha', ha, hConstZero]; ring)
        (by rw [Derivation.sub_apply, Derivation.add_apply, hDerivX]; ring)
      exact sub_eq_zero.mp this
    · have hcomm : ∀ h, a (X.D h) = X.D (a h) - X.D (a X.x) * X.D h := by
        have := derivation_eq_zero_of_kills_base_and_x hC X (⁅a, X.D.restrictScalars ℤ⁆ + scaledDerivation2 X (X.D (a X.x))) (fun c => by
            rw [Derivation.add_apply, Derivation.commutator_apply, hConstZero]
            simp [ha c])
          (by rw [Derivation.add_apply, Derivation.commutator_apply, hDerivX]; simp [X.hD])
        intro h
        have h2 := congrArg (fun δ : Derivation ℤ F F => δ h) this
        simp only [Derivation.add_apply, Derivation.commutator_apply, hWitness, Derivation.zero_apply] at h2
        simp only [Derivation.coe_restrictScalars] at h2
        linear_combination h2
      have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hz
      rw [weightedLieDerivative, a.leibniz_div, derivation_zpow_eq_mul_log_deriv a hz n, hcomm z, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
