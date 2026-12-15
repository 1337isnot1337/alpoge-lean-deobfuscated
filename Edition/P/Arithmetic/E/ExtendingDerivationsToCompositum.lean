/- Reading edition
Shows compatible derivations on a function field and on an extended constant field extend
jointly to a derivation of the compositum, using transcendence preserved under injective
tensor product maps.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical
open Polynomial
open scoped TensorProduct

namespace DerivationExtension4

private theorem derivation_eq_zero_of_algebraic2 {K E M : Type} [Field K] [Field E] [Algebra K E]
    [CharZero K] [Algebra.IsAlgebraic K E] [AddCommGroup M] [Module E M]
    (d : Derivation ℤ E M) (h : ∀ c : K, d (algebraMap K E c) = 0) (f : E) : d f = 0 := by
  have hP : ∀ p : K[X], d (aeval f p) = aeval f (derivative p) • d f := by
    intro p
    induction p using Polynomial.induction_on with
    | C c => simp [h]
    | add p q hp hq => simp [hp, hq, add_smul]
    | monomial n c _ =>
      simp only [map_mul, map_pow, aeval_C, aeval_X, Derivation.leibniz, h, smul_zero, add_zero,
        Derivation.leibniz_pow, derivative_mul, derivative_C, zero_mul, derivative_X_pow,
        map_natCast, Nat.add_sub_cancel, zero_add]
      rw [← Nat.cast_smul_eq_nsmul E, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
  have hint : IsIntegral K f := (Algebra.IsAlgebraic.isAlgebraic f).isIntegral
  have hsep : (minpoly K f).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have h0 := hP (minpoly K f)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval K f))

private theorem transcendental_algebraMap_of_tensor_injective {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
      (IsScalarTower.toAlgHom k F F'))) {x : F} (hx : Transcendental k x) :
    Transcendental k' (algebraMap F F' x) := by
  rw [transcendental_iff_injective] at hx ⊢
  let g : k[X] →ₗ[k] F := (aeval x).toLinearMap
  let Φ : k'[X] → F' := fun p => Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    (IsScalarTower.toAlgHom k F F') (LinearMap.lTensor k' g (polyEquivTensor k k' p))
  have hΦ : Function.Injective Φ :=
    hinj.comp ((Module.Flat.lTensor_preserves_injective_linearMap g hx).comp
      (polyEquivTensor k k').injective)
  have heq : ∀ p, Φ p = aeval (algebraMap F F' x) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [Φ, map_add] at hp hq ⊢; rw [hp, hq]
    | monomial n c =>
      simp [Φ, g, aeval_monomial]
  intro p q hpq
  exact hΦ (by rw [heq, heq]; exact hpq)

private theorem exists_derivation_extending (hAlg : derivationExtendsAlgebraic) (hLocalExtend : derivationExtendsTranscendental)
    {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hF : IsCurveFunctionField k F) (hF' : IsCurveFunctionField k' F') (hExtCompat : isBaseExtension k F k' F')
    (a : Derivation ℤ F F) (a' : Derivation ℤ k' k') (b : Derivation ℤ k k)
    (hab : ∀ c : k, a (algebraMap k F c) = algebraMap k F (b c))
    (haPrimeLeB : ∀ c : k, a' (algebraMap k k' c) = algebraMap k k' (b c)) :
    ∃ A : Derivation ℤ F' F', (∀ f, A (algebraMap F F' f) = algebraMap F F' (a f)) ∧
      ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c) := by
  obtain ⟨x, hx, hfin⟩ := hF.exists_transcendental5
  have : CharZero k := hF.charZero3
  have : CharZero k' := hF'.charZero3
  set K0 := IntermediateField.adjoin k {x} with hK0
  have : Algebra.IsAlgebraic K0 F := Algebra.IsAlgebraic.of_finite K0 F
  set x' := algebraMap F F' x with hx'
  have hXTranscendental : Transcendental k' x' := transcendental_algebraMap_of_tensor_injective hExtCompat.2 hx
  set simpleField := IntermediateField.adjoin k' {x'} with hLBound
  have hmem : x' ∈ simpleField := IntermediateField.mem_adjoin_simple_self k' x'
  set generator : simpleField := ⟨x', hmem⟩ with hSubtypeDef
  have hGenTranscendental : Transcendental k' generator := fun h => hXTranscendental (h.algHom simpleField.val)
  have htop : IntermediateField.adjoin k' {generator} = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (y : F') ∈ (IntermediateField.adjoin k' {generator}).map simpleField.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := hy
    have : z = y := Subtype.ext hzy
    exact this ▸ hz
  have : CharZero simpleField := charZero_of_injective_algebraMap (algebraMap k' simpleField).injective
  have hConstantsMem : ∀ c ∈ K0, algebraMap F F' c ∈ simpleField := by
    intro c hc
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc =>
      rw [Set.mem_singleton_iff.mp hc]
      exact hmem
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' F']
      exact simpleField.algebraMap_mem _
    | add c e _ _ hc he => rw [map_add]; exact add_mem hc he
    | inv c _ hc => rw [map_inv₀]; exact inv_mem hc
    | mul c e _ _ hc he => rw [map_mul]; exact mul_mem hc he
  have halg : ∀ f : F, IsAlgebraic simpleField (algebraMap F F' f) := by
    intro f
    obtain ⟨p, hp0, hpf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K0) f
    let φ : K0 →+* simpleField := ((algebraMap F F').comp (algebraMap K0 F)).codRestrict simpleField
      (fun c => hConstantsMem c c.2)
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hp0, ?_⟩
    have hcomp : (algebraMap simpleField F').comp φ = (algebraMap F F').comp (algebraMap K0 F) :=
      RingHom.ext fun _ => rfl
    rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← aeval_def, hpf, map_zero]
  have : Algebra.IsAlgebraic simpleField F' := by
    have hle : IntermediateField.adjoin k' (Set.range (algebraMap F F')) ≤
        (algebraicClosure simpleField F').restrictScalars k' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      exact mem_algebraicClosure_iff.mpr (halg f)
    refine ⟨fun z => ?_⟩
    have hz : z ∈ (algebraicClosure simpleField F').restrictScalars k' := hle (hExtCompat.1 ▸ trivial)
    exact mem_algebraicClosure_iff.mp hz
  obtain ⟨A1, hAOne3, hAOneSpec⟩ := hLocalExtend k' simpleField generator hGenTranscendental htop a' 0
  obtain ⟨baseDerivation, hUnitInput, hUnitSpec2⟩ := hLocalExtend k' simpleField generator hGenTranscendental htop 0 1
  obtain ⟨A2, hA2, -⟩ := hAlg simpleField F' A1
  obtain ⟨extendedDerivation, hDerivationExtends, -⟩ := hAlg simpleField F' baseDerivation
  set A := A2 + algebraMap F F' (a x) • extendedDerivation with hA
  have hAOnBase : ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k' simpleField F', hA, Derivation.add_apply, Derivation.smul_apply,
      hA2, hDerivationExtends, hAOne3, hUnitInput, Derivation.zero_apply, map_zero, map_zero, smul_zero, add_zero,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨A, ?_, hAOnBase⟩
  set d : Derivation ℤ F F' := A.compAlgebraMap F - (Algebra.linearMap F F').compDer a with hd
  have hDKillsBase : ∀ c : K0, d (algebraMap K0 F c) = 0 := by
    rintro ⟨c, hc⟩
    show d c = 0
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc =>
      rw [Set.mem_singleton_iff.mp hc]
      have h1 : A x' = algebraMap F F' (a x) := by
        have hx0 : x' = algebraMap simpleField F' generator := rfl
        rw [hx0, hA, Derivation.add_apply, Derivation.smul_apply, hA2, hDerivationExtends, hAOneSpec, hUnitSpec2, map_zero,
          map_one, zero_add, smul_eq_mul, mul_one]
      have h2 : A (algebraMap F F' x) = algebraMap F F' (a x) := h1
      simp [hd, Derivation.compAlgebraMap, h2]
    | algebraMap r =>
      have h1 : A (algebraMap F F' (algebraMap k F r)) = algebraMap F F' (a (algebraMap k F r)) := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k k' F', hAOnBase, haPrimeLeB,
          hab, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      simp [hd, Derivation.compAlgebraMap, h1]
    | add c e _ _ hc he => rw [map_add, hc, he, add_zero]
    | inv c _ hc => rw [Derivation.leibniz_inv, hc, smul_zero]
    | mul c e _ _ hc he => rw [Derivation.leibniz, hc, he, smul_zero, smul_zero, add_zero]
  intro f
  have := derivation_eq_zero_of_algebraic2 d hDKillsBase f
  simpa [hd, Derivation.compAlgebraMap, sub_eq_zero] using this

end DerivationExtension4

theorem exists_derivation_extension_compositum : DerivationLiftStep2 := by
  intro hAlg hLocalExtend k F k' F' _ _ _ _ _ _ _ _ _ _ _ hF hF' hExtCompat
  have h2 := fun a a' b hab haPrimeLeB =>
    DerivationExtension4.exists_derivation_extending hAlg hLocalExtend hF hF' hExtCompat a a' b hab haPrimeLeB
  refine ⟨fun D => ?_, h2⟩
  obtain ⟨A, hAF, hARestriction⟩ := h2 (D.restrictScalars ℤ) 0 0 (by simp) (by simp)
  have hAKillsBase : ∀ c : k', A (algebraMap k' F' c) = 0 := fun c => by simp [hARestriction c]
  refine ⟨Derivation.mk' ⟨⟨A, A.map_add⟩, fun c z => ?_⟩ (fun u v => A.leibniz u v), ?_⟩
  · simp [Algebra.smul_def, Derivation.leibniz, hAKillsBase]
  · intro f
    exact hAF f

end ArithmeticCore.ValuedFunctionFields
