/- Reading edition
Builds a degenerate genus zero instance over the integers inside ℚ(X), checking chart
triviality, transcendence of X, graded pieces spanned by powers, smoothness, and thereby
proves the trivial instance exists.
-/

module
public import P.AbelianHeights.T.TrivialFamilyStatement
import P.AbelianHeights.L.LaurentChartsAndGradedCechGluing
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence MvPolynomial

private theorem principalOpen_one_eq_bot : adjoinInverse (RatFunc ℚ) (1 : ℤ) = ⊥ := by
  simp [adjoinInverse]

private noncomputable def intEquivPrincipalOpenOne : ℤ ≃ₐ[ℤ] adjoinInverse (RatFunc ℚ) (1 : ℤ) :=
  (Algebra.botEquivOfInjective (algebraMap ℤ (RatFunc ℚ)).injective_int).symm.trans
    (Subalgebra.equivOfEq _ _ principalOpen_one_eq_bot.symm)

private theorem algebraMap_int_surjective :
    Function.Surjective (algebraMap ℤ (adjoinInverse (RatFunc ℚ) (1 : ℤ))) := fun b ↦
  ⟨intEquivPrincipalOpenOne.symm b, by
    rw [← intEquivPrincipalOpenOne.commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private instance principalOpenOne_noetherian : IsNoetherianRing (adjoinInverse (RatFunc ℚ) (1 : ℤ)) :=
  isNoetherianRing_of_surjective ℤ _ (algebraMap ℤ _) algebraMap_int_surjective

private theorem chart_unit_eq_bot (c : Unit) :
    chart2 (adjoinInverse (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c = ⊥ := by
  simp [chart2, div_self (RatFunc.X_ne_zero (K := ℚ)), Set.range_const, Algebra.adjoin_singleton_one]

private noncomputable def baseEquivSingletonChart (c : Unit) :
    adjoinInverse (RatFunc ℚ) (1 : ℤ) ≃ₐ[adjoinInverse (RatFunc ℚ) (1 : ℤ)]
      chart2 (adjoinInverse (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c :=
  ((Subalgebra.equivOfEq _ _ (chart_unit_eq_bot c)).trans
    (Algebra.botEquivOfInjective Subtype.val_injective)).symm

private theorem algebraMap_chart_surjective (c : Unit) :
    Function.Surjective (algebraMap (adjoinInverse (RatFunc ℚ) (1 : ℤ))
      (chart2 (adjoinInverse (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c)) := fun x ↦
  ⟨(baseEquivSingletonChart c).symm x, by
    rw [← (baseEquivSingletonChart c).commutes, Algebra.algebraMap_self_apply, AlgEquiv.apply_symm_apply]⟩

private theorem transcendental_X3 :
    Transcendental (adjoinInverse (RatFunc ℚ) (1 : ℤ)) (RatFunc.X : RatFunc ℚ) := by
  intro h
  have hq : IsAlgebraic ℚ (RatFunc.X : RatFunc ℚ) :=
    (IsAlgebraic.of_ringHom_of_comp_eq (a := (RatFunc.X : RatFunc ℚ)) (algebraMap ℤ _)
      (RingHom.id _) h algebraMap_int_surjective Function.injective_id
      (RingHom.ext_int _ _)).ringHom_of_comp_eq (algebraMap ℤ ℚ) (RingHom.id _)
      (algebraMap ℤ ℚ).injective_int (RingHom.ext_int _ _)
  exact RatFunc.transcendental_X (K := ℚ) (by convert hq; exact Subsingleton.elim _ _)

private theorem hasHomogeneousRelations_X :
    HasHomogeneousRelations (adjoinInverse (RatFunc ℚ) (1 : ℤ)) fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) := by
  intro G hG m
  rw [(algebraicIndependent_unique_type_iff.2 transcendental_X3).eq_zero_of_aeval_eq_zero
    G hG]
  simp

private theorem gradedPiece_eq_span_pow (m : ℕ) :
    gradedPiece (adjoinInverse (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m =
      Submodule.span _ {RatFunc.X ^ m} := by
  rw [gradedPiece, Set.range_const, Submodule.span_pow, Set.singleton_pow]

private noncomputable def gradedPieceEquivBase (m : ℕ) :
    gradedPiece (adjoinInverse (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m
      ≃ₗ[adjoinInverse (RatFunc ℚ) (1 : ℤ)] adjoinInverse (RatFunc ℚ) (1 : ℤ) :=
  (LinearEquiv.ofEq _ _ (gradedPiece_eq_span_pow m)).trans
    (LinearEquiv.toSpanNonzeroSingleton _ _ _ (pow_ne_zero m RatFunc.X_ne_zero)).symm

private theorem gradedPieceEquiv_pow_eq_one {m : ℕ}
    (s : gradedPiece (adjoinInverse (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) m)
    (hs : (s : RatFunc ℚ) = RatFunc.X ^ m) : gradedPieceEquivBase m s = 1 := by
  rw [gradedPieceEquivBase, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  ext
  simp [hs]

private noncomputable def trivialFrame :
    ChartDerivationData (adjoinInverse (RatFunc ℚ) (1 : ℤ)) Unit 0 fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ) where
  deriv j := j.elim0
  coordinates2 _ j := j.elim0
  volume := 1
  minor _ := 1
  rootSpec _ := by simp
  minorsSpanTop := by simp
  wronskian _ _ := by
    convert Submodule.zero_mem _ using 1
  gradient _ _ := by
    convert Submodule.zero_mem _ using 1

private theorem trivialFrame_detects (c : Unit) : trivialFrame.DerivationsDetectDifferentials c := by
  intro m u v _
  have := KaehlerDifferential.subsingleton_of_surjective _ _ (algebraMap_chart_surjective c)
  exact Subsingleton.elim _ _

private theorem smooth_singleton_chart (c : Unit) :
    Algebra.Smooth (adjoinInverse (RatFunc ℚ) (1 : ℤ))
      (chart2 (adjoinInverse (RatFunc ℚ) (1 : ℤ)) (fun _ : Unit ↦ (RatFunc.X : RatFunc ℚ)) c) :=
  Algebra.Smooth.of_equiv (baseEquivSingletonChart c)

private theorem formallySmooth_principalOpenOne : Algebra.FormallySmooth ℤ (adjoinInverse (RatFunc ℚ) (1 : ℤ)) :=
  Algebra.FormallySmooth.of_equiv intEquivPrincipalOpenOne

private noncomputable def trivialFamily (h : AlgebraicTools.EventualCechLiftOfFlat) :
    ScaledDerivationSetup ℤ (RatFunc ℚ) 0 where
  Source2 := Unit
  Target5 := Unit
  Open := Unit
  CoordDual := Unit
  Frame := Empty
  Member := Empty
  injective := (algebraMap ℤ (RatFunc ℚ)).injective_int
  scale := RingHom.id _
  exists_sum r := ⟨1, fun d ↦ if d = 0 then r else 0, fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd <;> simp [*], by simp⟩
  coord _ := RatFunc.X
  genericCoord_ne_zero _ := RatFunc.X_ne_zero
  scaleCoord _ := rfl
  origin := ()
  den _ := 1
  den_ne_zero _ := one_ne_zero
  scaleDen _ := ⟨0, by simp⟩
  deriv j := j.elim0
  coordinates2 _ j := j.elim0
  volume := 1
  minor _ := 1
  dimension3 := 0
  rank2 := 0
  scaleDeriv j := j.elim0
  scaleCoordinates2 _ j := j.elim0
  mapIdentity := by simp
  polynomial2 _ := trivialFrame
  polynomialDerivEq _ j := j.elim0
  polynomialCoordinatesEq _ := rfl
  polynomialVolumeEq _ := rfl
  polynomialMinorEq _ _ := (map_one _).symm
  smooth _ := smooth_singleton_chart
  faithful _ := trivialFrame_detects
  blockOfSubmodules _ := hasHomogeneousRelations_X
  order := (eventual_cech_of_smooth_charts h (fun _ ↦ RatFunc.X_ne_zero) hasHomogeneousRelations_X
    smooth_singleton_chart).choose
  evalZero4 _ := (eventual_cech_of_smooth_charts h (fun _ ↦ RatFunc.X_ne_zero) hasHomogeneousRelations_X
    smooth_singleton_chart).choose_spec
  rank := 0
  projective _ := .of_equiv' (gradedPieceEquivBase _).symm
  finrank_eq _ := by rw [(gradedPieceEquivBase _).finrank_eq, Module.finrank_self]
  vectorFamily _ _ := 1
  orderBound4 := 0
  formData _ _ := by simp
  form _ _ := (gradedPieceEquivBase _).toLinearMap
  mapCompat3 _ _ _ := by
    rw [map_one]
    exact gradedPieceEquiv_pow_eq_one _ (by simp [indexedProduct])
  support4 _ := ⟨fun _ ↦ (gradedPieceEquivBase _).symm 1, fun t ↦ by
    simp only [Finset.univ_unique, Finset.sum_singleton, LinearEquiv.coe_coe, ← map_smul,
      smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]⟩
  badLocus := 1
  independent _ _ _ _ _ := ⟨fun b ↦ b.elim0, linearIndependent_empty_type⟩
  exists_point _ _ _ x := ⟨x.comp ((baseEquivSingletonChart ()).symm : _ →+* _), fun b ↦ by simp⟩
  frame f := f.elim
  jacobian f := f.elim
  degree6 := 0
  scaleFrame f := f.elim
  scaleJacobian f := f.elim
  smoothOverBase _ := by
    convert formallySmooth_principalOpenOne
    exact Subsingleton.elim _ _
  polynomialJacobianCoords _ f := f.elim

private noncomputable def singletonFrobeniusPointReduction (h : AlgebraicTools.EventualCechLiftOfFlat) (k : Type) [Field k] :
    (trivialFamily h).GradedReduction2 k where
  Red := MvPolynomial Empty k
  red := Int.castRingHom _
  grade := homogeneousSubmodule Empty k
  blockOfSubmodules := MvPolynomial.gradedAlgebra
  adjoinEqTop := eq_top_iff.2 fun p _ ↦ by
    obtain ⟨a, rfl⟩ := C_surjective Empty p
    exact (Algebra.adjoin k _).algebraMap_mem a
  good_of_mem d r hr := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hx : algebraMap ℤ (RatFunc ℚ) r ≠ 0 := by simpa using hr0
    have h2 : (2 : RatFunc ℚ) ^ d = 1 := mul_right_cancel₀ hx (hr.symm.trans (one_mul _).symm)
    have hd : 2 ^ d = 1 := by exact_mod_cast h2
    obtain rfl : d = 0 := by simpa using hd
    change (r : MvPolynomial Empty k) ∈ homogeneousSubmodule Empty k 0
    rw [mem_homogeneousSubmodule, ← map_intCast (C : k →+* MvPolynomial Empty k)]
    exact isHomogeneous_C Empty (r : k)
  numSpec := by simp [trivialFamily]
  den_ne_zero3 _ := by simp [trivialFamily]
  jacobian_ne_zero f := f.elim
  separating u v _ hu := by simpa [trivialFamily] using (hu ()).choose_spec
  regular := by
    intro i L _ _ _ _ _ a c
    have h1 : (⟨_, coord_div_coord_mem_chart (trivialFamily h).coord a c⟩ :
        chart2 (adjoinInverse (RatFunc ℚ) ((trivialFamily h).den i)) (trivialFamily h).coord c) = 1 :=
      Subtype.ext (div_self RatFunc.X_ne_zero)
    rw [h1, ← Algebra.TensorProduct.one_def]
    exact one_mem _

theorem trivial_instance_exists : trivialFamilyReduction := fun h ↦
  ⟨trivialFamily h, (), finZeroElim, mul_one 1, fun k _ ↦ ⟨singletonFrobeniusPointReduction h k⟩⟩

end ArithmeticCore.AbelianHeights2.LogChartPatching
