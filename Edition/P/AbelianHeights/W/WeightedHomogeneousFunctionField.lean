/- Reading edition
Develops a weight predicate on the function field closed under sums, products, powers and
quotients, and decomposes integral elements of the generator field into sums of
homogeneous integral pieces.
-/

module
public import P.AbelianHeights.T.ThetaGeneratorsAndWeights
public import P.AbelianHeights.C.CoefficientRingAlgebraAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence Fintype
open scoped Nat

variable {g M : ℕ}

private theorem zero_hasWeight2 (d : ℕ) : IsHomogeneousFraction d (0 : FunctionField3 g) := by
  simpa using homogeneous_fraction_of_algebra_map (g := g) (is_homogeneous_in_scale_zero d)

private theorem one_hasWeight : IsHomogeneousFraction 0 (1 : FunctionField3 g) := by
  simpa using homogeneous_fraction_of_algebra_map (g := g) (is_homogeneous_in_scale_const (g := g) 1)

private theorem IsHomogeneousFraction.rat_mul_hasWeight {d : ℕ} (q : ℚ) {x : FunctionField3 g}
    (hx : IsHomogeneousFraction d x) : IsHomogeneousFraction d (algebraMap ℚ (FunctionField3 g) q * x) := by
  have hq : algebraMap ℚ (FunctionField3 g) q = algebraMap (SiegelChartAlgebra g) (FunctionField3 g)
      (algebraMap ℂ (SiegelChartAlgebra g) (algebraMap ℚ ℂ q)) :=
    congrArg (fun f : ℚ →+* FunctionField3 g => f q) (RingHom.ext_rat _
      ((algebraMap (SiegelChartAlgebra g) (FunctionField3 g)).comp ((algebraMap ℂ (SiegelChartAlgebra g)).comp (algebraMap ℚ ℂ))))
  have h := (homogeneous_fraction_of_algebra_map (is_homogeneous_in_scale_const (g := g) (algebraMap ℚ ℂ q))).mul hx
  rwa [zero_add, ← hq] at h

private theorem IsHomogeneousFraction.pow_hasWeight {w : ℕ} {x : FunctionField3 g} (hx : IsHomogeneousFraction w x)
    (n : ℕ) : IsHomogeneousFraction (n * w) (x ^ n) := by
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    exact one_hasWeight
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hx

private theorem IsHomogeneousFraction.prod_hasWeight {ι : Type*} (t : Finset ι) (deg : ι → ℕ)
    (x : ι → FunctionField3 g) (hx : ∀ i ∈ t, IsHomogeneousFraction (deg i) (x i)) :
    IsHomogeneousFraction (∑ i ∈ t, deg i) (∏ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty]
    exact one_hasWeight
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).mul (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem IsHomogeneousFraction.sum_hasWeight {ι : Type*} (t : Finset ι) {d : ℕ} (x : ι → FunctionField3 g)
    (hx : ∀ i ∈ t, IsHomogeneousFraction d (x i)) : IsHomogeneousFraction d (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_hasWeight2 d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hx a (Finset.mem_insert_self a t)).add (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

private theorem aeval_hasWeight_of_homogeneous {σ : Type*} {w : σ → ℕ} {x : σ → FunctionField3 g}
    (hx : ∀ s, IsHomogeneousFraction (w s) (x s)) {G : MvPolynomial σ ℚ} {d : ℕ}
    (hG : G.IsWeightedHomogeneous w d) : IsHomogeneousFraction d (aeval x G) := by
  classical
  rw [aeval_def, eval₂_eq]
  refine IsHomogeneousFraction.sum_hasWeight _ _ fun m hm => ?_
  refine IsHomogeneousFraction.rat_mul_hasWeight _ ?_
  rw [← hG (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  exact IsHomogeneousFraction.prod_hasWeight _ (fun i => m i • w i) (fun i => x i ^ m i) fun i _ => by
    rw [smul_eq_mul]
    exact IsHomogeneousFraction.pow_hasWeight (hx i) (m i)

private theorem IsHomogeneousFraction.div_hasWeight {m d : ℕ} {a b : FunctionField3 g}
    (ha : IsHomogeneousFraction m a) (hb : IsHomogeneousFraction d b) (hValPos12 : b ≠ 0) (hdm : d ≤ m) :
    IsHomogeneousFraction (m - d) (a / b) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hae⟩ := ha
  obtain ⟨e₂, P', Q', hQ', hP', hFractionRelation, hbe⟩ := hb
  have hinj := IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g)
  have hPNeZero : P' ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hbe
    exact hbe.elim hValPos12 ((map_ne_zero_iff _ hinj).mpr hQ')
  refine ⟨e₁ + (d + e₂), P * Q', Q * P', mul_ne_zero hQ hPNeZero, ?_, hQf.mul hP', ?_⟩
  · convert hP.mul hFractionRelation using 1
    omega
  · rw [map_mul, map_mul, ← hae, ← hbe]
    field_simp

private theorem generator_hasWeight
    (o : Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M))) :
    IsHomogeneousFraction (extendedFrameWeight g M o) (thetaGenerator2 g M o) := by
  rcases o with _ | a | f | E
  · exact homogeneous_fraction_of_algebra_map (is_homogeneous_in_scale_const _)
  · exact homogeneous_fraction_of_algebra_map (scaled_theta_constant_homogeneous M a)
  · exact homogeneous_fraction_of_algebra_map (theta_frame_homogeneous M f)
  · exact homogeneous_fraction_of_algebra_map (scaled_gradient_det_homogeneous M E)

private theorem sum_weighted_homogeneous_components2 {σ : Type*} (w : σ → ℕ)
    (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm => ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private theorem kernel_component_mem_kernel {P : MvPolynomial
    (Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M))) ℚ}
    (hP : P ∈ RingHom.ker (aeval (R := ℚ) (thetaGenerator2 g M))) (m : ℕ) :
    weightedHomogeneousComponent (extendedFrameWeight g M) m P ∈ RingHom.ker (aeval (R := ℚ) (thetaGenerator2 g M)) := by
  classical
  rw [RingHom.mem_ker] at hP ⊢
  have hsum : ∑ k ∈ P.support.image (Finsupp.weight (extendedFrameWeight g M)),
      aeval (thetaGenerator2 g M) (weightedHomogeneousComponent (extendedFrameWeight g M) k P) = 0 := by
    rw [← map_sum, sum_weighted_homogeneous_components2, hP]
  by_cases hm : m ∈ P.support.image (Finsupp.weight (extendedFrameWeight g M))
  · exact IsHomogeneousFraction.eq_zero_of_sum_eq_zero (fun k _ => aeval_hasWeight_of_homogeneous
      generator_hasWeight (weightedHomogeneousComponent_isWeightedHomogeneous k P)) hsum m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm => hm (Finset.mem_image.2 ⟨d, hd, hdm⟩),
      map_zero]

private theorem weightedComponent_mul_lt_eq_zero {σ : Type*} {w : σ → ℕ}
    (P : MvPolynomial σ ℚ) {H : MvPolynomial σ ℚ} {D k : ℕ} (hH : H.IsWeightedHomogeneous w D)
    (hk : k < D) : weightedHomogeneousComponent w k (P * H) = 0 := by
  classical
  ext μ
  rw [coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hμ
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun pair hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb : H.coeff pair.2 = 0
    · rw [hb, mul_zero]
    · have h1 := hH hb
      have h2 : Finsupp.weight w μ = Finsupp.weight w pair.1 + Finsupp.weight w pair.2 := by
        rw [← hab, map_add]
      omega
  · rfl

private theorem mem_prime_of_integral_lower_ratio {σ : Type} {w : σ → ℕ} {𝔭 : Ideal (MvPolynomial σ ℚ)}
    [𝔭.IsPrime] (hHomogeneous13 : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
    {s H : MvPolynomial σ ℚ} {m d : ℕ} (hs : s.IsWeightedHomogeneous w m)
    (hH : H.IsWeightedHomogeneous w d) (hNotMem57 : H ∉ 𝔭) (hMLe18 : m < d)
    (hint : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭)
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 s) /
        algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H))) :
    s ∈ 𝔭 := by
  classical
  obtain ⟨p, hp, hpe⟩ := hint
  have hinj := IsFractionRing.injective (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
  have hHNeZero : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H) ≠ 0 := by
    rw [map_ne_zero_iff _ hinj, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hNotMem57
  have h2 := Polynomial.scaleRoots_eval₂_mul (p := p)
    (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 s) /
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 H)) (Ideal.Quotient.mk 𝔭 H)
  rw [mul_div_cancel₀ _ hHNeZero, hpe, mul_zero, Polynomial.eval₂_at_apply, map_eq_zero_iff _ hinj,
    Polynomial.eval_eq_sum_range, Polynomial.natDegree_scaleRoots, Finset.sum_range_succ,
    Polynomial.coeff_scaleRoots, Nat.sub_self, pow_zero, mul_one, hp.coeff_natDegree, one_mul] at h2
  choose Q hQ using fun i => Ideal.Quotient.mk_surjective (I := 𝔭) (p.coeff i)
  have hmem : ∑ i ∈ Finset.range p.natDegree, Q i * (H ^ (p.natDegree - i) * s ^ i) +
      s ^ p.natDegree ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_sum, map_pow, ← h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_scaleRoots, map_mul, map_mul, map_pow, map_pow, hQ, mul_assoc]
  have hsn : (s ^ p.natDegree).IsWeightedHomogeneous w (p.natDegree * m) := by
    simpa using hs.pow p.natDegree
  have hc := hHomogeneous13 _ hmem (p.natDegree * m)
  rw [map_add, map_sum, Finset.sum_eq_zero fun i hi => ?_, zero_add,
    hsn.weightedHomogeneousComponent_same] at hc
  · exact ‹𝔭.IsPrime›.mem_of_pow_mem _ hc
  · rw [Finset.mem_range] at hi
    refine weightedComponent_mul_lt_eq_zero _ ((hH.pow _).mul (hs.pow _)) ?_
    have h3 : (p.natDegree - i) * m < (p.natDegree - i) * d :=
      Nat.mul_lt_mul_of_pos_left hMLe18 (Nat.sub_pos_of_lt hi)
    have h4 : p.natDegree * m = (p.natDegree - i) * m + i * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi.le]
    rw [smul_eq_mul, smul_eq_mul]
    omega

private theorem aeval_mem_generatorField (P : MvPolynomial
    (Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M))) ℚ) :
    aeval (thetaGenerator2 g M) P ∈ thetaGeneratorField g M := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [aeval_C, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  | add P Q hP hQ =>
    rw [map_add]
    exact add_mem hP hQ
  | mul_X P o hP =>
    rw [map_mul, aeval_X]
    exact mul_mem hP (Subfield.subset_closure ⟨o, rfl⟩)

theorem integral_eq_sum_homogeneous {x : FunctionField3 g} (hx : x ∈ thetaGeneratorField g M)
    (hint : IsIntegral (thetaGeneratorAlgebra2 g M) x) : ∃ (D : ℕ) (xs : ℕ → FunctionField3 g),
    (∀ d, IsHomogeneousFraction d (xs d) ∧ xs d ∈ thetaGeneratorField g M ∧ IsIntegral (thetaGeneratorAlgebra2 g M) (xs d)) ∧
      x = ∑ d ∈ Finset.range D, xs d := by
  classical
  set ev : MvPolynomial (Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M))) ℚ →ₐ[ℚ]
    FunctionField3 g := aeval (thetaGenerator2 g M) with homogeneousEvaluation
  have : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev
  have hκ : Function.Injective (Ideal.kerLiftAlg ev) := Ideal.kerLiftAlg_injective ev
  let ψ : FractionRing (MvPolynomial (Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M))) ℚ ⧸
      RingHom.ker ev) →+* FunctionField3 g := IsFractionRing.lift hκ
  have hψ : ∀ a, ψ (algebraMap _ _ a) = (Ideal.kerLiftAlg ev) a := IsFractionRing.lift_algebraMap hκ
  have hPsiComp : ∀ P, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) P)) = ev P := fun P =>
    (hψ _).trans (Ideal.kerLiftAlg_mk ev P)
  have hA : ∀ P, ev P ∈ thetaGeneratorAlgebra2 g M := fun P => by
    rw [thetaGeneratorAlgebra2, Algebra.adjoin_range_eq_range_aeval, homogeneousEvaluation]
    exact ⟨P, rfl⟩
  have hKerLiftMem : ∀ a, (Ideal.kerLiftAlg ev) a ∈ thetaGeneratorAlgebra2 g M := fun a => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.kerLiftAlg_mk ev]
    exact hA P
  let e₀ := (Ideal.kerLiftAlg ev).codRestrict (thetaGeneratorAlgebra2 g M) hKerLiftMem
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun a b hab => hκ (congrArg Subtype.val hab), fun a => ?_⟩
    have ha : (a : FunctionField3 g) ∈ ev.range := by
      rw [homogeneousEvaluation, ← Algebra.adjoin_range_eq_range_aeval]
      exact a.2
    obtain ⟨P, hP⟩ := ha
    exact ⟨Ideal.Quotient.mk _ P, Subtype.ext hP⟩
  let e := RingEquiv.ofBijective e₀ he₀
  have he : ∀ a, ((e a : thetaGeneratorAlgebra2 g M) : FunctionField3 g) = (Ideal.kerLiftAlg ev) a := fun _ => rfl
  have hrange : thetaGeneratorField g M ≤ ψ.fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    exact ⟨_, (hPsiComp (X o)).trans (aeval_X _ o)⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp (hrange hx)
  have hcomp : (algebraMap (thetaGeneratorAlgebra2 g M) (FunctionField3 g)).comp e.toRingHom =
      ψ.comp (algebraMap _ _) := RingHom.ext fun a => (he a).trans (hψ a).symm
  have hy : IsIntegral (MvPolynomial (Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M))) ℚ ⧸
      RingHom.ker ev) y := by
    obtain ⟨p, hp, hpe⟩ := hint
    refine ⟨p.map (e.symm : thetaGeneratorAlgebra2 g M →+* _), hp.map _, ψ.injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    convert hpe using 2
    ext a
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hψ]
    rw [← he, e.apply_symm_apply]
    rfl
  obtain ⟨H, d, hH, hNotMem57, T, s, hs, hsSpec, hsBound⟩ :=
    ArithmeticCore.AbelianHeights2.Growth4.integral_homogeneous_decomposition ArithmeticCore.AbelianHeights2.Growth4.integral_closure_finite_and_normal
      ArithmeticCore.AbelianHeights2.Growth4.mem_submodule_of_forall_scaled_sum _ (extendedFrameWeight g M) (RingHom.ker ev)
      (fun P hP m => kernel_component_mem_kernel hP m) y hy
  have hEvHNeZero : ev H ≠ 0 := fun h0 => hNotMem57 (RingHom.mem_ker.mpr h0)
  have hPsiFraction : ∀ m, ψ (algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) (s m)) /
      algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ev) H)) = ev (s m) / ev H := fun m => by
    rw [map_div₀, hPsiComp, hPsiComp]
  have hIntegral : ∀ m ∈ T, IsIntegral (thetaGeneratorAlgebra2 g M) (ev (s m) / ev H) := fun m hm => by
    rw [← hPsiFraction]
    exact (hsBound m hm).map_of_comp_eq _ ψ hcomp
  have hLowTermsZero : ∀ m ∈ T, m < d → ev (s m) / ev H = 0 := fun m hm hMLe18 => by
    rw [RingHom.mem_ker.mp (mem_prime_of_integral_lower_ratio
      (fun P hP k => kernel_component_mem_kernel hP k) (hs m) hH hNotMem57 hMLe18 (hsBound m hm)),
      zero_div]
  have hDegBound : ∀ m, d ≤ m → IsHomogeneousFraction (m - d) (ev (s m) / ev H) := fun m hdm =>
    IsHomogeneousFraction.div_hasWeight (aeval_hasWeight_of_homogeneous generator_hasWeight (hs m))
      (aeval_hasWeight_of_homogeneous generator_hasWeight hH) hEvHNeZero hdm
  have hQuotMem : ∀ m, ev (s m) / ev H ∈ thetaGeneratorField g M := fun m =>
    div_mem (aeval_mem_generatorField _) (aeval_mem_generatorField _)
  refine ⟨T.sup id + 1, fun k => if k + d ∈ T then ev (s (k + d)) / ev H else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs with hk
    · refine ⟨?_, hQuotMem _, hIntegral _ hk⟩
      simpa using hDegBound (k + d) (Nat.le_add_left d k)
    · exact ⟨zero_hasWeight2 k, zero_mem _, isIntegral_zero⟩
  · rw [hsSpec, map_sum, Finset.sum_congr rfl fun m _ => hPsiFraction m]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => k + d) (fun k _ hk => ?_) (fun a _ _ b _ _ hab => by omega)
      (fun m hm hm0 => ?_) (fun k _ hk => ?_)
    · by_contra hMemT8
      exact hk (ite_eq_right hMemT8)
    · have hdm : d ≤ m := by
        by_contra hlt
        exact hm0 (hLowTermsZero m hm (by omega))
      refine ⟨m - d, Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le m d).trans
        (Finset.le_sup (f := id) hm))), ?_, by omega⟩
      rwa [Nat.sub_add_cancel hdm, ite_eq_left hm]
    · have hMemT8 : k + d ∈ T := by
        by_contra hMemT8
        exact hk (ite_eq_right hMemT8)
      exact ite_eq_left hMemT8

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
