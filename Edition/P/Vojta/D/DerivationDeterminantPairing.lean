/- Reading edition
P.M60355 · The determinant pairing on the top exterior power

Given any K-basis (δⱼ) of ℚ-derivations as in P.M84208, each δⱼ kills the
number field k by separability. It induces a K-linear functional φⱼ on Ω[K⁄k]
with φⱼ(dx) = δⱼ(x) (source lines 12–37). These functionals span the dual,
so ω ↦ (φⱼ(ω))ⱼ is injective (lines 39–64).

When Ω[K⁄k] has rank n over K and the basis has n elements, this coordinate map
is also surjective. Lift the standard coordinate vectors to forms eᵢ. The matrix
(φⱼ(eᵢ)) is the identity, so the determinant sends their wedge to 1. This makes
the pairing injective on the one-dimensional top exterior power (lines 84–110).

On a wedge of exact forms the matrix has entries δⱼ(vᵢ) (lines 66–83).
For K = k(s,t), taking ∂/∂s and ∂/∂t in that order sends d(s+t) ∧ d(st)
to the determinant of the rows (1,1) and (t,s), namely s − t.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open Module Polynomial

variable {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [CharZero K]

private theorem derivation_algebra_map_eq_zero (δ : Derivation ℚ K K) (c : k) :
    δ (algebraMap k K c) = 0 := by
  have hsep : (minpoly ℚ c).Separable := Algebra.IsSeparable.isSeparable ℚ c
  have h0 : aeval (algebraMap k K c) (minpoly ℚ c) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h1 := congrArg δ h0
  rw [Derivation.map_aeval, map_zero] at h1
  have h2 : aeval (algebraMap k K c) (derivative (minpoly ℚ c)) ≠ 0 := by
    rw [Polynomial.aeval_algebraMap_apply]
    exact (_root_.map_ne_zero _).2 (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ c))
  exact (smul_eq_zero.1 h1).resolve_left h2

private noncomputable def derivationOverBase (δ : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun c x => by
        simp [Algebra.smul_def, derivation_algebra_map_eq_zero] }
    fun a b => δ.leibniz a b

private noncomputable def derivationFunctional (δ : Derivation ℚ K K) : Ω[K⁄k] →ₗ[K] K :=
  (derivationOverBase δ).liftKaehlerDifferential

private theorem derivationFunctional_D (δ : Derivation ℚ K K) (v : K) :
    derivationFunctional (k := k) δ (KaehlerDifferential.D k K v) = δ v := by
  simp [derivationFunctional, derivationOverBase]

private theorem functional_eq_basis_sum {n : ℕ} (qDerivBasis : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Ω[K⁄k] →ₗ[K] K) :
    φ = ∑ j, qDerivBasis.repr ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℚ) j •
      derivationFunctional (qDerivBasis j) := by
  apply Derivation.liftKaehlerDifferential_unique
  ext v
  have h := congrArg (fun d : Derivation ℚ K K => Derivation.coeFnAddMonoidHom d v)
    (qDerivBasis.sum_repr ((φ.compDer (KaehlerDifferential.D k K)).restrictScalars ℚ))
  simp only [map_sum, Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul,
    Pi.smul_apply, smul_eq_mul] at h
  simp only [Derivation.coe_comp, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Derivation.coeFn_coe, Function.comp_apply, LinearMap.coe_sum, LinearMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, derivationFunctional_D, smul_eq_mul]
  rw [h]
  rfl

private theorem pi_derivationFunctional_injective {n : ℕ}
    (qDerivBasis : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (LinearMap.pi fun j => derivationFunctional (k := k) (qDerivBasis j)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro ω hω
  rw [LinearMap.mem_ker] at hω
  refine (Module.forall_dual_apply_eq_zero_iff K ω).1 fun φ => ?_
  have hj : ∀ j, derivationFunctional (qDerivBasis j) ω = 0 := fun j => by simpa using congrFun hω j
  rw [functional_eq_basis_sum qDerivBasis φ]
  simp [hj]

private noncomputable def derivationDetMap {n : ℕ} (qDerivBasis : Basis (Fin n) K (Derivation ℚ K K)) :
    Ω[K⁄k] [⋀^Fin n]→ₗ[K] K :=
  (Matrix.detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).compLinearMap
    (LinearMap.pi fun j => derivationFunctional (qDerivBasis j))

private theorem derivationDetMap_apply {n : ℕ} (qDerivBasis : Basis (Fin n) K (Derivation ℚ K K))
    (ω : Fin n → Ω[K⁄k]) :
    derivationDetMap qDerivBasis ω = (Matrix.of fun i j => derivationFunctional (qDerivBasis j) (ω i)).det :=
  rfl

theorem det_pairing_exists : DetPairingExists := by
  intro k K _ _ _ _ _ n hn qDerivBasis
  refine ⟨exteriorPower.alternatingMapLinearEquiv (derivationDetMap qDerivBasis), ?_, ?_⟩
  · intro v
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, derivationDetMap_apply]
    congr 1
    ext i j
    simp [derivationFunctional_D]
  · have hfin : FiniteDimensional K Ω[K⁄k] := Module.finite_of_rank_eq_nat hn
    have hrank : finrank K Ω[K⁄k] = n := Module.finrank_eq_of_rank_eq hn
    have hsurj : Function.Surjective
        (LinearMap.pi fun j => derivationFunctional (k := k) (qDerivBasis j)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hrank, Module.finrank_fin_fun])).1 (pi_derivationFunctional_injective qDerivBasis)
    choose e he using fun i : Fin n => hsurj (Pi.single i 1)
    set E := exteriorPower.alternatingMapLinearEquiv (derivationDetMap (k := k) qDerivBasis)
    have hE : E (exteriorPower.ιMulti K n e) = 1 := by
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, derivationDetMap_apply]
      have hm : (Matrix.of fun i j => derivationFunctional (qDerivBasis j) (e i)) = 1 := by
        ext i j
        have := congrFun (he i) j
        simp only [LinearMap.pi_apply] at this
        simp [this, Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [hm, Matrix.det_one]
    have hw : exteriorPower.ιMulti K n e ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hE
      exact zero_ne_one hE
    have hTopExteriorRankOne : finrank K (⋀[K]^n Ω[K⁄k]) = 1 := by
      rw [exteriorPower.finrank_eq, hrank, Nat.choose_self]
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hw).1 hTopExteriorRankOne x
    rw [map_smul, hE, smul_eq_mul, mul_one] at hx
    rw [hx, zero_smul]

end ArithmeticCore.V.SchemeSetting2
