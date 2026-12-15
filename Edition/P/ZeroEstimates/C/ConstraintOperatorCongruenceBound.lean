/- Reading edition
Bounds the image of a closed bounded subobject under a matrix constraint operator by that
of a congruent matrix modulo c joined with the origin power scaled by the valuation of c.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.ZeroEstimates.C.ConstraintOperatorAlgebraicProperties
public import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.IntegralModelData
open AuxiliaryTheory
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem constraintOp_le_of_dvd_sub {c : O} (hc : c ≠ 0) {t t' : Matrix κ ι O} (h : ∀ k i, c ∣ t k i - t' k i)
    {Y : B.T.Sub ι} (hY : Y ∈ B.T.C ι) (hYLeOriginPow : Y ≤ B.T.o.pow ι) :
    B.map25 t Y ≤ B.map25 t' Y ⊔ B.T.scale2 (B.val c) (B.T.o.pow κ) := by
  classical
  choose r hr using h
  have ht : t = t' + (c • (1 : Matrix κ κ O)) * Matrix.of r := by
    ext k i
    have := hr k i
    simp only [Matrix.add_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    linear_combination this
  have hMem : B.map25 (Matrix.of r) Y ∈ B.T.C κ := B.weight5 (Matrix.of r) Y hY
  have hro : B.map25 (Matrix.of r) Y ≤ B.T.o.pow κ :=
    ((B.gc_constraintOp_pullback (Matrix.of r)).monotone_l hYLeOriginPow).trans (B.lift8 (Matrix.of r))
  have hSmulEq : B.map25 ((c • (1 : Matrix κ κ O)) * Matrix.of r) Y =
      B.T.scale2 (B.val c) (B.map25 (Matrix.of r) Y) := by
    rw [← B.constraint_op_comp]
    exact B.scalar c hc _ hMem
  rw [ht]
  refine (B.constraintOp_add_le _ _ Y).trans (sup_le_sup_left ?_ _)
  rw [hSmulEq]
  exact (AuxiliaryTheory.Closed2.shift_le_shift_iff (T := B.T) _ hMem AuxiliaryTheory.Closed2.base_pow_mem_closed).2 hro

end ZeroEstimates.Field.IntegralModelData
