/- Reading edition
Proves that derivations of ℂ extend along transcendence bases with prescribed values,
computes derivatives of polynomial evaluations, and shows algebraic elements inherit
vanishing and field-membership of derivatives.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Derivation

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open ArithmeticCore.AbelianHeights2.Dual Polynomial IntermediateField

namespace DerivationExtensions

theorem reduction_baseChange {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    [AddCommGroup M] [Module R M] [Module S M] [Module T M] [IsScalarTower R S M]
    [IsScalarTower S T M] [IsScalarTower R T M] (d : Derivation R S M) :
    ∃ D : Derivation R T M, ∀ s, D (algebraMap S T s) = d s := by
  let g : Ω[T⁄R] →ₗ[T] M := (d.liftKaehlerDifferential.liftBaseChange T).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap
  refine ⟨g.compDer (KaehlerDifferential.D R T), fun s => ?_⟩
  simp [g, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem exists_derivation_of_transcendenceBasis2 (B : Type*) [Field B] [Algebra B ℂ] {ι : Type*}
    {x : ι → ℂ} (hx : IsTranscendenceBasis B x) (c : ι → ℂ) :
    ∃ D : Derivation B ℂ ℂ, ∀ i, D (x i) = c i := by
  let P := MvPolynomial ι B
  let K := FractionRing P
  let e := hx.1.aevalEquivField
  let : Algebra P ℂ := (MvPolynomial.aeval x).toAlgebra
  let : Algebra K ℂ := ((algebraMap (adjoin B (Set.range x)) ℂ).comp e.toRingHom).toAlgebra
  have hPK : ∀ a : P, algebraMap K ℂ (algebraMap P K a) = MvPolynomial.aeval x a :=
    hx.1.aevalEquivField_algebraMap_apply_coe
  have : IsScalarTower B P ℂ := IsScalarTower.of_algebraMap_eq fun b => by
    change _ = MvPolynomial.aeval x (MvPolynomial.C b)
    rw [MvPolynomial.aeval_C]
  have : IsScalarTower P K ℂ := IsScalarTower.of_algebraMap_eq fun a => (hPK a).symm
  have : IsScalarTower B K ℂ := IsScalarTower.of_algebraMap_eq fun b => by
    rw [IsScalarTower.algebraMap_apply B P K, hPK, IsScalarTower.algebraMap_apply B P ℂ]
    rfl
  have : Algebra.FormallyEtale P K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  obtain ⟨d₁, hd₁⟩ := reduction_baseChange (R := B) (T := K) (M := ℂ) (MvPolynomial.mkDerivation B c)
  have : CharZero K := (algebraMap K ℂ).charZero
  have : Algebra.IsAlgebraic K ℂ := by
    have := hx.isAlgebraic_field
    exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq e.toRingHom (RingHom.id ℂ) e.surjective
      Function.injective_id rfl
  have : Algebra.FormallyEtale K ℂ := Algebra.FormallyEtale.of_isSeparable K ℂ
  obtain ⟨D, hD⟩ := reduction_baseChange (R := B) (T := ℂ) (M := ℂ) d₁
  refine ⟨D, fun i => ?_⟩
  have hi : x i = algebraMap K ℂ (algebraMap P K (MvPolynomial.X i)) := by
    rw [hPK, MvPolynomial.aeval_X]
  rw [hi, hD, hd₁, MvPolynomial.mkDerivation_X]

theorem derivation_aeval4 {AlgNumbers : Type*} [Field AlgNumbers] [Algebra AlgNumbers ℂ] (D : Derivation AlgNumbers ℂ ℂ)
    (K : IntermediateField AlgNumbers ℂ) (y : ℂ) (p : K[X]) :
    D (aeval y p) = aeval y (derivative p) * D y + p.sum fun n a => y ^ n * D (a : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [derivative_add, map_add, map_add, map_add, hp, hq, Polynomial.sum_add_index p q _
      (fun n => by simp) (fun n a b => by rw [AddMemClass.coe_add, map_add, mul_add])]
    ring
  | monomial n a =>
    rw [Polynomial.sum_monomial_index _ _ (by simp), derivative_monomial, aeval_monomial,
      aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring

def bounded_images_form_sublattice {AlgNumbers : Type*} [Field AlgNumbers] [Algebra AlgNumbers ℂ] (D : Derivation AlgNumbers ℂ ℂ)
    (B : IntermediateField AlgNumbers ℂ) : IntermediateField AlgNumbers ℂ where
  carrier := {a | a ∈ B ∧ D a ∈ B}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩
  one_mem' := ⟨one_mem B, by rw [Derivation.map_one_eq_zero]; exact zero_mem B⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem B, by rw [map_zero]; exact zero_mem B⟩
  algebraMap_mem' c := ⟨B.algebraMap_mem c, by rw [Derivation.map_algebraMap]; exact zero_mem B⟩
  inv_mem' a ha := ⟨inv_mem ha.1, by
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]
    exact neg_mem (mul_mem (pow_mem (inv_mem ha.1) 2) ha.2)⟩

def constantsField {AlgNumbers : Type*} [Field AlgNumbers] [Algebra AlgNumbers ℂ] (D : Derivation AlgNumbers ℂ ℂ) :
    IntermediateField AlgNumbers ℂ where
  carrier := {a | D a = 0}
  mul_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz, smul_eq_mul] at *
    rw [ha, hb]; ring
  one_mem' := Derivation.map_one_eq_zero D
  add_mem' ha hb := by simp_all
  zero_mem' := map_zero D
  algebraMap_mem' c := Derivation.map_algebraMap D c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz_inv, smul_eq_mul] at *
    rw [ha]; ring

end DerivationExtensions

open DerivationExtensions in
theorem transcendence_main : DerivationExtension2 := by
  intro _ J t
  refine ⟨fun B c ht => ?_, fun D y hy => ?_⟩
  · classical
    obtain ⟨X, hX, hb⟩ := exists_isTranscendenceBasis_superset ht.to_subtype_range
    let c' : X → ℂ := fun z => if h : (z : ℂ) ∈ Set.range t then c h.choose else 0
    obtain ⟨D, hD⟩ := exists_derivation_of_transcendenceBasis2 B hb c'
    refine ⟨D.restrictScalars AlgebraicNumbers3, fun y hy => ?_, fun j => ?_⟩
    · change D (algebraMap B ℂ ⟨y, hy⟩) = 0
      exact D.map_algebraMap _
    · have hj : t j ∈ X := hX ⟨j, rfl⟩
      change D ((⟨t j, hj⟩ : X) : ℂ) = c j
      rw [hD]
      have h : t j ∈ Set.range t := ⟨j, rfl⟩
      simp only [c', h, ↓reduceDIte]
      exact congrArg c (ht.injective h.choose_spec)
  · set K := adjoin AlgebraicNumbers3 (Set.range t)
    have hint : IsIntegral K y := hy.isIntegral
    have h0 : aeval y (minpoly K y) = 0 := minpoly.aeval K y
    have hDerivNe : aeval y (derivative (minpoly K y)) ≠ 0 :=
      (minpoly.irreducible hint).separable.aeval_derivative_ne_zero h0
    have key := derivation_aeval4 D K y (minpoly K y)
    rw [h0, map_zero] at key
    refine ⟨fun ht => ?_, fun B hB hBSub => ?_⟩
    · have hK : K ≤ constantsField D := adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact ht j)
      have hs : ((minpoly K y).sum fun n a => y ^ n * D (a : ℂ)) = 0 :=
        Finset.sum_eq_zero fun n _ => by
          show y ^ n * D _ = 0
          rw [show D _ = 0 from hK ((minpoly K y).coeff n).2, mul_zero]
      rw [hs, add_zero, eq_comm, mul_eq_zero] at key
      exact key.resolve_left hDerivNe
    · have hK : K ≤ bounded_images_form_sublattice D B := adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact hB j)
      have hs : ((minpoly K y).sum fun n a => y ^ n * D (a : ℂ)) ∈ B :=
        sum_mem fun n _ => mul_mem (pow_mem hBSub n) (hK ((minpoly K y).coeff n).2).2
      have hd : aeval y (derivative (minpoly K y)) ∈ B := by
        rw [aeval_eq_sum_range]
        exact sum_mem fun i _ => by
          rw [Algebra.smul_def]
          exact mul_mem (hK ((derivative (minpoly K y)).coeff i).2).1 (pow_mem hBSub i)
      have : D y = -((minpoly K y).sum fun n a => y ^ n * D (a : ℂ)) /
          aeval y (derivative (minpoly K y)) := by
        rw [eq_div_iff hDerivNe]
        linear_combination -key
      rw [this]
      exact div_mem (neg_mem hs) hd

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
