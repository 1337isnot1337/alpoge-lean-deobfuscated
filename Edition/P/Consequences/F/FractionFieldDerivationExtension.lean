/- Reading edition
Extends a derivation from an integral domain to its fraction field by localizing a ring
homomorphism into the trivial square-zero extension.
-/

module
public import P.Consequences.P.PairHeightToNTermAbcReductions

@[expose] public section

namespace ArithmeticResults.PairHeightReductions

open TrivSqZeroExt

variable {E A L : Type} [Field E] [CommRing A] [Algebra E A] [Field L] [Algebra A L]

private def derivationSquareZeroHom (D : Derivation E A A) : A →+* TrivSqZeroExt L L where
  toFun a := inl (algebraMap A L a) + inr (algebraMap A L (D a))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp only [fst_mul, fst_add, fst_inl, fst_inr, map_mul, add_zero]
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, map_mul,
        Derivation.leibniz, smul_eq_mul, map_add, op_smul_eq_smul, zero_add, add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext <;> simp only [fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, map_add, add_zero,
      zero_add]

private lemma derivation_square_zero_hom_fst (D : Derivation E A A) (a : A) :
    (derivationSquareZeroHom (L := L) D a).fst = algebraMap A L a := by
  simp [derivationSquareZeroHom]

private lemma derivation_square_zero_hom_snd (D : Derivation E A A) (a : A) :
    (derivationSquareZeroHom (L := L) D a).snd = algebraMap A L (D a) := by
  simp only [derivationSquareZeroHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
    snd_inr, zero_add]

variable [IsDomain A] [IsFractionRing A L]

private noncomputable def localizedSquareZeroHom2 (D : Derivation E A A) : L →+* TrivSqZeroExt L L :=
  IsLocalization.lift (M := nonZeroDivisors A) (g := derivationSquareZeroHom D) fun y ↦
    isUnit_iff_isUnit_fst.2 <| isUnit_iff_ne_zero.2 <| by
      rw [derivation_square_zero_hom_fst]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2

private lemma localized_hom_algebra_map2 (D : Derivation E A A) (a : A) :
    localizedSquareZeroHom2 (L := L) D (algebraMap A L a) = derivationSquareZeroHom D a :=
  IsLocalization.lift_eq (M := nonZeroDivisors A) _ _

private lemma localized_square_zero_hom_fst (D : Derivation E A A) (z : L) :
    (localizedSquareZeroHom2 D z).fst = z := by
  have : (fstHom L L L).toRingHom.comp (localizedSquareZeroHom2 D) = RingHom.id L :=
    IsLocalization.ringHom_ext (nonZeroDivisors A) <| RingHom.ext fun a ↦ by
      simp [localized_hom_algebra_map2, derivation_square_zero_hom_fst]
  exact RingHom.congr_fun this z

variable [Algebra E L] [IsScalarTower E A L]

private noncomputable def fractionFieldDerivation (D : Derivation E A A) : Derivation E L L :=
  Derivation.mk'
    { toFun z := (localizedSquareZeroHom2 D z).snd
      map_add' x y := by simp
      map_smul' c z := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply E A L, map_mul,
          localized_hom_algebra_map2, snd_mul, localized_square_zero_hom_fst]
        simp [derivation_square_zero_hom_fst, derivation_square_zero_hom_snd, Algebra.smul_def,
          ← IsScalarTower.algebraMap_apply] }
    fun x y ↦ by simp [localized_square_zero_hom_fst, add_comm, mul_comm]

theorem fraction_field_derivation_extension : FractionFieldDerivationExtension := by
  intro E A L _ _ _ _ _ _ _ _ _ D
  refine ⟨fractionFieldDerivation D, fun a ↦ ?_⟩
  change (localizedSquareZeroHom2 D (algebraMap A L a)).snd = _
  rw [localized_hom_algebra_map2, derivation_square_zero_hom_snd]

end ArithmeticResults.PairHeightReductions
