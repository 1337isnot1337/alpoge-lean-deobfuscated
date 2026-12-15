/- Reading edition
Establishes homogeneity for theta expressions and their fractions, then proves that every
weighted homogeneous component of a polynomial relation vanishes separately.
-/

module
public import P.AbelianHeights.T.ThetaJacobianFieldDerivationsPart2
public import P.AbelianHeights.S.ScaleGradingOfSiegelChartJacobians

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g : ℕ}

private theorem homogeneous_one : isHomogeneousInScale 0 (1 : SiegelChartAlgebra g) :=
  ⟨fun _ => 1, fun x => by rw [pow_zero, one_mul]; rfl⟩

private theorem isHomogeneousInScale.prod12 {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (F : ι → SiegelChartAlgebra g)
    (hF : ∀ i ∈ t, isHomogeneousInScale (deg i) (F i)) : isHomogeneousInScale (∑ i ∈ t, deg i) (∏ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact homogeneous_one
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem isHomogeneousInScale.sum2 {ι : Type*} (t : Finset ι) {d : ℕ} (F : ι → SiegelChartAlgebra g)
    (hF : ∀ i ∈ t, isHomogeneousInScale d (F i)) : isHomogeneousInScale d (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact is_homogeneous_in_scale_zero d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem theta_frame_homogeneous (M : ℕ) (f : Frame g M) : isHomogeneousInScale (thetaFrameExponent g) (frameJacobianForm M f) :=
  ⟨fun τ => thetaFrameDeterminant M τ f, frameJacobianForm_apply M f⟩

private theorem isHomogeneousInScale.int_cast_mul2 {d : ℕ} (n : ℤ) {F : SiegelChartAlgebra g} (hF : isHomogeneousInScale d F) :
    isHomogeneousInScale d ((n : SiegelChartAlgebra g) * F) := by
  have h := (is_homogeneous_in_scale_const (g := g) (n : ℂ)).mul hF
  rwa [map_intCast, zero_add] at h

theorem theta_product_sum_homogeneous (M : ℕ) (n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ) :
    isHomogeneousInScale (4 ^ g) (thetaProductLinearCombination M n) := by
  refine isHomogeneousInScale.sum2 _ _ fun σ _ => isHomogeneousInScale.int_cast_mul2 _ ?_
  have hσ : (selectedThetaProduct M σ).1 = ∏ s, thetaGenerator M (σ s) := by
    rw [selectedThetaProduct]
    exact SubmonoidClass.coe_finsetProd _ _
  have hc : (∑ _s : ThetaCharacteristic g 2, (1 : ℕ)) = 4 ^ g := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ← mul_pow]
    norm_num
  rw [hσ, ← hc]
  exact isHomogeneousInScale.prod12 _ _ _ fun s _ => scaled_theta_constant_homogeneous M (σ s)

private theorem eq_zero_of_shifted_degree_sum_zero {s : Finset ℕ} (E : ℕ) {F : ℕ → SiegelChartAlgebra g}
    (hF : ∀ d ∈ s, isHomogeneousInScale (d + E) (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 := by
  classical
  choose! f hf using hF
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hτ : sourceSiegel (symmetricMatrixOfCoordinates x.1) := x.2
  have hp : (∑ d ∈ s, Polynomial.C (f d (symmetricMatrixOfCoordinates x.1)) * Polynomial.X ^ (d + E)) = 0 := by
    refine Polynomial.funext fun κ => ?_
    obtain ⟨y, hy, hScalarEq⟩ := exists_siegelChart_point hτ κ
    have h2 := map_sum (ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 y) F s
    rw [h, map_zero] at h2
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum]
    refine Eq.trans ?_ h2.symm
    refine Finset.sum_congr rfl fun d' hd' => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    change _ = (F d').1 y
    rw [hf d' hd' y, hy, hScalarEq, mul_comm]
  have hc := congrArg (fun p => Polynomial.coeff p (d + E)) hp
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single d (fun d' _ hNe => ite_eq_right (by omega)) (fun hn => absurd hd hn), ite_eq_left rfl] at hc
  change (F d).1 x = 0
  rw [hf d hd x, hc, mul_zero]

theorem isHomogeneousInScale.eq_zero_of_sum_eq_zero {s : Finset ℕ} {F : ℕ → SiegelChartAlgebra g}
    (hF : ∀ d ∈ s, isHomogeneousInScale d (F d)) (h : ∑ d ∈ s, F d = 0) : ∀ d ∈ s, F d = 0 :=
  eq_zero_of_shifted_degree_sum_zero 0 hF h

theorem homogeneous_fraction_of_algebra_map {d : ℕ} {F : SiegelChartAlgebra g} (hF : isHomogeneousInScale d F) :
    IsHomogeneousFraction d (algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F) :=
  ⟨0, F, 1, one_ne_zero, hF, homogeneous_one, by rw [map_one, mul_one]⟩

private theorem homogeneous_fraction_zero (d : ℕ) : IsHomogeneousFraction d (0 : FunctionField3 g) :=
  ⟨0, 0, 1, one_ne_zero, is_homogeneous_in_scale_zero _, homogeneous_one, by rw [zero_mul, map_zero]⟩

private theorem homogeneous_fraction_one : IsHomogeneousFraction 0 (1 : FunctionField3 g) := by
  have h := homogeneous_fraction_of_algebra_map (g := g) homogeneous_one
  rwa [map_one] at h

theorem IsHomogeneousFraction.mul {d e : ℕ} {x y : FunctionField3 g} (hx : IsHomogeneousFraction d x)
    (hy : IsHomogeneousFraction e y) : IsHomogeneousFraction (d + e) (x * y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', hFractionRelation, hEq43⟩ := hy
  refine ⟨e₁ + e₂, P * P', Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul hFractionRelation, ?_⟩
  · convert hP.mul hP' using 1
    omega
  · rw [map_mul, map_mul, ← hxe, ← hEq43]
    ring

theorem IsHomogeneousFraction.add {d : ℕ} {x y : FunctionField3 g} (hx : IsHomogeneousFraction d x)
    (hy : IsHomogeneousFraction d y) : IsHomogeneousFraction d (x + y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', hFractionRelation, hEq43⟩ := hy
  refine ⟨e₁ + e₂, P * Q' + P' * Q, Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul hFractionRelation, ?_⟩
  · refine isHomogeneousInScale.add ?_ ?_
    · convert hP.mul hFractionRelation using 1
      omega
    · convert hP'.mul hQf using 1
      omega
  · rw [map_add, map_mul, map_mul, map_mul, ← hxe, ← hEq43]
    ring

theorem IsHomogeneousFraction.int_cast_mul2 {d : ℕ} (n : ℤ) {x : FunctionField3 g} (hx : IsHomogeneousFraction d x) :
    IsHomogeneousFraction d ((n : FunctionField3 g) * x) := by
  obtain ⟨e, P, Q, hQ, hP, hQf, hxe⟩ := hx
  exact ⟨e, (n : SiegelChartAlgebra g) * P, Q, hQ, hP.int_cast_mul2 n, hQf, by rw [map_mul, map_intCast, mul_assoc, hxe]⟩

private theorem IsHomogeneousFraction.prod12 {ι : Type*} (t : Finset ι) (deg : ι → ℕ) (x : ι → FunctionField3 g)
    (hx : ∀ i ∈ t, IsHomogeneousFraction (deg i) (x i)) :
    IsHomogeneousFraction (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact homogeneous_fraction_one
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem IsHomogeneousFraction.sum2 {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → FunctionField3 g)
    (hx : ∀ i ∈ t, IsHomogeneousFraction d (x i)) : IsHomogeneousFraction d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact homogeneous_fraction_zero d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem IsHomogeneousFraction.pow {w : ℕ} {x : FunctionField3 g} (hx : IsHomogeneousFraction w x) (n : ℕ) :
    IsHomogeneousFraction (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact homogeneous_fraction_one
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

theorem homogeneous_fraction_aeval {σ : Type*} {w : σ → ℕ} {x : σ → FunctionField3 g}
    (hx : ∀ s, IsHomogeneousFraction (w s) (x s)) {G : MvPolynomial σ ℤ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : IsHomogeneousFraction d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine IsHomogeneousFraction.sum2 _ _ fun m hm => ?_
  rw [eq_intCast]
  refine IsHomogeneousFraction.int_cast_mul2 _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact IsHomogeneousFraction.prod12 _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact (hx i).pow (m i)

theorem IsHomogeneousFraction.eq_zero_of_sum_eq_zero {s : Finset ℕ} {x : ℕ → FunctionField3 g}
    (hx : ∀ d ∈ s, IsHomogeneousFraction d (x d)) (h : ∑ d ∈ s, x d = 0) : ∀ d ∈ s, x d = 0 := by
  classical
  choose! e P Q hQ hP hQf hxq using hx
  have hR : ∀ d ∈ s, isHomogeneousInScale (d + ∑ d' ∈ s, e d') (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    convert (hP d hd).mul (isHomogeneousInScale.prod12 (s.erase d) e Q fun d' hd' =>
      hQf d' (Finset.mem_of_mem_erase hd')) using 1
    rw [← Finset.add_sum_erase s e hd]
    omega
  have hxR : ∀ d ∈ s, x d * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (∏ d' ∈ s, Q d') =
      algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (P d * ∏ d' ∈ s.erase d, Q d') := by
    intro d hd
    rw [← Finset.mul_prod_erase s Q hd, map_mul, map_mul, ← mul_assoc, hxq d hd]
  have hsum : ∑ d ∈ s, P d * ∏ d' ∈ s.erase d, Q d' = 0 := by
    apply IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g)
    rw [map_sum, map_zero, ← Finset.sum_congr rfl hxR, ← Finset.sum_mul, h, zero_mul]
  have hProdNeZero : algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (∏ d' ∈ s, Q d') ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g))]
    exact Finset.prod_ne_zero_iff.mpr hQ
  intro d hd
  have hd' := hxR d hd
  rw [eq_zero_of_shifted_degree_sum_zero _ hR hsum d hd, map_zero] at hd'
  exact (mul_eq_zero.mp hd').resolve_right hProdNeZero

theorem aeval_weighted_component_eq_zero {σ : Type*} {w : σ → ℕ} {x : σ → FunctionField3 g}
    (hx : ∀ s, IsHomogeneousFraction (w s) (x s)) {G : MvPolynomial σ ℤ} (hG : aeval x G = 0) (m : ℕ) :
    aeval x (weightedHomogeneousComponent w m G) = 0 := by
  classical
  have hsub : (Function.support fun n => weightedHomogeneousComponent w n G) ⊆
      ((G.support.image (Finsupp.weight w) : Finset ℕ) : Set ℕ) := by
    intro n hn
    by_contra hnt
    exact hn (weightedHomogeneousComponent_eq_zero' n G fun d hd hdn =>
      hnt (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdn⟩)))
  have hG' := sum_weightedHomogeneousComponent w G
  rw [finsum_eq_sum_of_support_subset _ hsub] at hG'
  have hsum : ∑ n ∈ G.support.image (Finsupp.weight w), aeval x (weightedHomogeneousComponent w n G) = 0 := by
    rw [← map_sum, hG', hG]
  by_cases hm : m ∈ G.support.image (Finsupp.weight w)
  · exact IsHomogeneousFraction.eq_zero_of_sum_eq_zero
      (fun n _ => homogeneous_fraction_aeval hx (weightedHomogeneousComponent_isWeightedHomogeneous n G)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m G fun d hd hdm => hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

end ArithmeticCore.AbelianHeights2
