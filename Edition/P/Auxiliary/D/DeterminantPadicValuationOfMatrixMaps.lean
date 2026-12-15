/- Reading edition
Shows that injective integer matrices preserve closed subobjects and relative heights, and
computes the height of the unit power against its image under a nonsingular matrix as the
ℓ-adic valuation of the determinant.
-/

module

public import P.Auxiliary.C.ConeInputHeightAxiomsPart2
public import P.Auxiliary.S.ShiftedUnitAndGrowthRates
import P.Auxiliary.I.IntegerMatrixInductionAndScaledInverses

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.SubmoduleGrowthTheory
open SubmoduleModel SubmoduleModel.Sub
variable (A : ArithmeticModel) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem inf_ker_nonzero_smul_one_eq_bot [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toSubmoduleModel.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ comap2 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have h0 := (A.pl ℓ).T.bot_mem' ι
  have hK := (A.pl ℓ).T.inf_comap (q • (1 : Matrix ι ι ℤ)) X hX ⊥ h0
  refine le_bot_iff.1 ((tensor_pow_le_tensor_pow_iff (padicValInt ℓ q) hK h0).1 ?_)
  rw [← A.shiftOverlap ℓ _ hK q hq, shift_bot]
  exact (map_mono2 _ inf_le_right).trans (map_comap_le2 _ _)

theorem inf_ker_eq_bot_of_mulVec_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X : (A.pl ℓ).T.toSubmoduleModel.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ comap2 t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, hst⟩ := exists_left_inverse_mul_scalar ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (inf_ker_nonzero_smul_one_eq_bot A ℓ hq hX).le)
  rw [← hst, ← comap_comap2]
  exact comap_mono2 t bot_le

theorem rel_map_of_mulVec_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec)
    {X Y : (A.pl ℓ).T.toSubmoduleModel.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel_map_map_of_inf_kernel_eq_bot t (inf_ker_eq_bot_of_mulVec_injective A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem mulVec_injective_of_det_ne_zero2 {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := by
  intro v w h
  by_contra hvw
  refine hp (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v - w, sub_ne_zero.2 hvw, ?_⟩)
  rw [Matrix.mulVec_sub, h, sub_self]

theorem rel_base_map_eq_add_of_det_ne_zero {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toSubmoduleModel.Sub ι}
    (hY : Y ∈ (A.pl ℓ).T.C ι) (h : Y ≤ (A.pl ℓ).T.o.pow ι) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) +
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (map_mono2 p h) (map_pow_le p _),
    rel_map_of_mulVec_injective A ℓ (mulVec_injective_of_det_ne_zero2 hp) (base_pow_mem_closed _) hY]

theorem rel_base_smul_one_eq_padicValInt {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.shiftOverlap ℓ _ (base_pow_mem_closed _) q hq, rel_base_shifted_unit _ (Nat.cast_nonneg _)]
  simp

theorem map_pow_diagonal_update {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} (U : M.Sub Unit) (i : ι)
    (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).comap2 (coordinateMatrix R fun _ => i) := by
  have hd : ∀ x : ι → M.W, act2 M.W (Matrix.diagonal (Function.update 1 i q)) x =
      fun k => Function.update (1 : ι → R) i q k • x k := fun x => funext fun k => by
    simp [arithmeticAction_apply, Matrix.diagonal_apply, ite_smul]
  refine ext2 fun y => ⟨?_, fun ⟨hy, u, hu, e⟩ => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨map_pow_le _ U ⟨x, hx, rfl⟩, fun _ => x i, mem_step_iff_fixed.2 fun _ => mem_step_iff_fixed.1 hx i, ?_⟩
    funext; simp [arithmeticAction_smul_apply, coordinateMatrix_action, hd]
  · refine ⟨Function.update y i (u ()), mem_step_iff_fixed.2 fun k => ?_, funext fun k => ?_⟩
    · by_cases hk : k = i
      · subst hk; simpa using mem_step_iff_fixed.1 hu ()
      · simpa [hk] using mem_step_iff_fixed.1 hy k
    · by_cases hk : k = i
      · subst hk; simpa [hd, arithmeticAction_smul_apply, coordinateMatrix_action] using congrFun e ()
      · simp [hd, hk]

theorem rel_base_map_eq_padicValInt_det {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
      (padicValInt ℓ p.det : ℕ) := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  let f (a : Matrix ι ι ℤ) := (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a)
  have split (a b : Matrix ι ι ℤ) (ha : a.det ≠ 0) : f (a * b) = f a + f b := by
    simp only [f]
    rw [← map_map2, (A.pl ℓ).T.rel_add (map_mono2 a (map_pow_le b _)) (map_pow_le a _),
      rel_map_of_mulVec_injective A ℓ (mulVec_injective_of_det_ne_zero2 ha) (base_pow_mem_closed _)
        ((A.pl ℓ).T.mapMem b _ (base_pow_mem_closed _))]
  refine matrix_induction_det_ne_zero (fun a => f a = (padicValInt ℓ a.det : ℕ)) ?_ (fun i q hq => ?_)
    (fun i j c hij => ?_) (fun a b ha hb hFactorEq hIdentity => ?_) (fun c a hc ha hTowerEval hScalarAux => ?_) hp
  · simp [f, (A.pl ℓ).T.rel_eq_zero_of_le]
  · simp only [f]
    rw [map_pow_diagonal_update, (A.pl ℓ).T.rel_refl, ← (A.pl ℓ).T.rel_map_eq_rel_comap,
      Sub.map_pow_of_mul_eq_one (coordinateMatrix_mul_transpose fun _ _ _ => Subsingleton.elim _ _), rel_base_smul_one_eq_padicValInt A ℓ hq]
    simp [Matrix.det_diagonal, Finset.prod_update_of_mem]
  · have e : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      simp [Matrix.transvection_mul_transvection_same, hij]
    simp [f, Sub.map_pow_of_mul_eq_one e, (A.pl ℓ).T.rel_eq_zero_of_le, Matrix.det_transvection_of_ne i j hij]
  · rw [split a b ha, hFactorEq, hIdentity, Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have h1 : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hc
    rw [← Matrix.one_mul a, ← Matrix.smul_mul, split _ _ h1, hTowerEval, Matrix.det_mul,
      padicValInt.mul h1 ha, Nat.cast_add] at hScalarAux
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 hScalarAux

end AuxiliaryTheory.SubmoduleGrowthTheory
