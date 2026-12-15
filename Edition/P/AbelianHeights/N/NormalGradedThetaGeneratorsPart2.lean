/- Reading edition
Combines graded normalization and module finiteness hypotheses to construct homogeneous
generators integral over the integer theta algebra, including a distinguished root of
unity.
-/

module
public import P.AbelianHeights.H.HomogeneousThetaFractionRelationsPart2
public import P.AbelianHeights.W.WeightedNormalizationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g : ℕ}

abbrev thetaFraction (M : ℕ) (a : ThetaCharacteristic g M) : FunctionField3 g :=
  algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaGenerator M a)

structure NormalThetaPresentation (g M : ℕ) where
  η : Type
  [hInstance : Fintype η]
  [instGrading : DecidableEq η]
  wt : η → ℕ
  gen : η → FunctionField3 g
  root : η
  genRootEq : gen root = algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M)
  genEq : wt root = 0
  weightSpec : ∀ y, IsHomogeneousFraction (wt y) (gen y)
  memAmbient : ∀ y, gen y ∈ thetaJacobianField g M
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ), q.Monic ∧
    q.eval₂ (eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M)) (gen y) = 0
  containsSubalgebra : thetaJacobianAlgebraImage g M ≤ Algebra.adjoin ℚ (Set.range (Sum.elim (thetaFraction M) gen))
  normal : IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (Sum.elim (thetaFraction M) gen)))

attribute [instance] NormalThetaPresentation.hInstance NormalThetaPresentation.instGrading

namespace NormalThetaPresentation

variable {M : ℕ} (P : NormalThetaPresentation g M)

abbrev PresentationVariable2 : Type := ThetaCharacteristic g M ⊕ P.η

def generator4 : P.PresentationVariable2 → FunctionField3 g := Sum.elim (thetaFraction M) P.gen

def lossWeight : P.PresentationVariable2 → ℕ := Sum.elim (fun _ => 1) P.wt

def relationIdeal2 : Ideal (MvPolynomial P.PresentationVariable2 ℤ) :=
  RingHom.ker (aeval P.generator4 : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] FunctionField3 g)

def ring : Subalgebra ℚ (FunctionField3 g) := Algebra.adjoin ℚ (Set.range P.generator4)

end NormalThetaPresentation



private theorem homogeneous_one2 : isHomogeneousInScale 0 (1 : SiegelChartAlgebra g) := by
  simpa using is_homogeneous_in_scale_const (g := g) 1

private theorem homogeneous_pow2 {d : ℕ} {F : SiegelChartAlgebra g} (hF : isHomogeneousInScale d F) (n : ℕ) :
    isHomogeneousInScale (n * d) (F ^ n) := by
  induction n with
  | zero => simpa using homogeneous_one2 (g := g)
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hF

private theorem homogeneous_aeval_monomial {σ : Type*} {w : σ → ℕ} {v : σ → SiegelChartAlgebra g}
    (hWitness : ∀ s, isHomogeneousInScale (w s) (v s)) (u : σ →₀ ℕ) (c : ℚ) :
    isHomogeneousInScale (Finsupp.weight w u) (aeval v (monomial u c)) := by
  classical
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  have h : isHomogeneousInScale (∑ i ∈ u.support, u i • w i) (∏ i ∈ u.support, v i ^ u i) := by
    induction u.support using Finset.induction_on with
    | empty => simpa using homogeneous_one2 (g := g)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact (homogeneous_pow2 (hWitness a) (u a)).mul ih
  have h' := (is_homogeneous_in_scale_const (g := g) (algebraMap ℚ ℂ c)).mul h
  rwa [zero_add, ← IsScalarTower.algebraMap_apply ℚ ℂ (SiegelChartAlgebra g)] at h'

private theorem homogeneous_aeval_rat {σ : Type*} {w : σ → ℕ} {v : σ → SiegelChartAlgebra g}
    (hWitness : ∀ s, isHomogeneousInScale (w s) (v s)) {P : MvPolynomial σ ℚ} {m : ℕ}
    (hP : P.IsWeightedHomogeneous w m) : isHomogeneousInScale m (aeval v P) := by
  classical
  rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (isHomogeneousInScale m) (fun _ _ h₁ h₂ => h₁.add h₂)
    ⟨0, fun x => by simp⟩ ?_
  intro u hu
  rw [← hP (mem_support_iff.mp hu)]
  exact homogeneous_aeval_monomial hWitness u _

private theorem sum_weighted_components_eq_self {τ : Type*} (w : τ → ℕ) (P : MvPolynomial τ ℚ) :
    ∑ k ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w k P = P := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k P) ⊆
      (P.support.image (Finsupp.weight w) : Set ℕ) := fun k hk => by
    by_contra hEqOn
    refine hk (weightedHomogeneousComponent_eq_zero' k P fun d hd hdk => hEqOn ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd, hdk⟩)
  rw [← finsum_eq_sum_of_support_subset _ hsub, finsum_weightedHomogeneousComponent]

private theorem aeval_rat_weighted_component_eq_zero {σ : Type*} {w : σ → ℕ}
    {v : σ → SiegelChartAlgebra g} (hWitness : ∀ s, isHomogeneousInScale (w s) (v s)) {P : MvPolynomial σ ℚ}
    (hP : aeval v P = 0) (m : ℕ) : aeval v (weightedHomogeneousComponent w m P) = 0 := by
  classical
  set s := P.support.image (Finsupp.weight w) with hs
  by_cases hm : m ∈ s
  · have h0 : ∑ k ∈ s, aeval v (weightedHomogeneousComponent w k P) = 0 := by
      rw [← map_sum, hs, sum_weighted_components_eq_self, hP]
    exact isHomogeneousInScale.eq_zero_of_sum_eq_zero
      (fun k _ => homogeneous_aeval_rat hWitness (weightedHomogeneousComponent_isWeightedHomogeneous k P))
      h0 m hm
  · rw [weightedHomogeneousComponent_eq_zero' m P fun d hd hdm =>
      hm (Finset.mem_image.mpr ⟨d, hd, hdm⟩), map_zero]

private theorem weighted_component_X_mul {τ : Type*} (w : τ → ℕ) (i : τ) (n : ℕ)
    (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent w (w i + n) (X i * p) = X i * weightedHomogeneousComponent w n p := by
  classical
  ext m
  simp only [coeff_weightedHomogeneousComponent, coeff_X_mul']
  by_cases hi : i ∈ m.support
  · have hw := Finsupp.weight_sub_single_add (w := w) (Finsupp.mem_support_iff.mp hi)
    simp only [hi, ite_true]
    have h : (Finsupp.weight w m = w i + n) ↔ (Finsupp.weight w (m - Finsupp.single i 1) = n) := by
      omega
    simp only [h]
  · simp only [hi, ite_false, ite_self]

private theorem weighted_component_rename_inl {τ κ : Type*} (w : τ → ℕ) (w' : κ → ℕ)
    (n : ℕ) (p : MvPolynomial τ ℚ) :
    weightedHomogeneousComponent (Sum.elim w w') n (rename Sum.inl p) =
      rename Sum.inl (weightedHomogeneousComponent w n p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u c =>
    have hWeightMapInl : Finsupp.weight (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) =
        Finsupp.weight w u := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index_inj Sum.inl_injective]
      rfl
    rw [rename_monomial,
      weightedHomogeneousComponent_of_mem (m := n) (n := Finsupp.weight w u)
        (isWeightedHomogeneous_monomial _ _ _ rfl),
      weightedHomogeneousComponent_of_mem (m := n)
        (isWeightedHomogeneous_monomial (Sum.elim w w') (Finsupp.mapDomain Sum.inl u) c hWeightMapInl)]
    split_ifs <;> simp [rename_monomial]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem exists_nat_mul_eq_map_int {τ : Type*} (r : MvPolynomial τ ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : MvPolynomial τ ℤ,
      map (Int.castRingHom ℚ) z = (N : MvPolynomial τ ℚ) * r := by
  induction r using MvPolynomial.induction_on' with
  | monomial u c =>
    refine ⟨c.den, c.den_pos, monomial u c.num, ?_⟩
    rw [map_monomial, show ((c.den : ℕ) : MvPolynomial τ ℚ) = C (c.den : ℚ) from
      (map_natCast (C : ℚ →+* MvPolynomial τ ℚ) c.den).symm, C_mul_monomial]
    congr 1
    simp [Rat.den_mul_eq_num]
  | add p q hp hq =>
    obtain ⟨N₁, h₁, z₁, e₁⟩ := hp
    obtain ⟨N₂, h₂, z₂, e₂⟩ := hq
    refine ⟨N₁ * N₂, mul_pos h₁ h₂, (N₂ : MvPolynomial τ ℤ) * z₁ + (N₁ : MvPolynomial τ ℤ) * z₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

private theorem clear_theta_integrality_denominators {M : ℕ} {x : FunctionField3 g}
    (hx : IsIntegral (Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M))) x) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M)) ((n : FunctionField3 g) * x) = 0 := by
  classical
  set adjoinRing := Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M))
  set φ := eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction (g := g) M)
  have hφ : ∀ w : MvPolynomial (ThetaCharacteristic g M) ℤ,
      φ w = aeval (thetaFraction M) (map (Int.castRingHom ℚ) w) := fun w => by
    rw [aeval_def, MvPolynomial.eval₂_map, RingHom.ext_int ((algebraMap ℚ _).comp _) (Int.castRingHom _)]
    rfl
  obtain ⟨p, hMonic19, hp⟩ := hx
  have hCoeffEvalExists : ∀ i, ∃ r : MvPolynomial (ThetaCharacteristic g M) ℚ,
      aeval (thetaFraction M) r = ((p.coeff i : adjoinRing) : FunctionField3 g) := fun i => by
    simpa [adjoinRing, Algebra.adjoin_range_eq_range_aeval] using (p.coeff i).2
  choose r hr using hCoeffEvalExists
  choose den2 hDenPos7 zLast hzi using fun i => exists_nat_mul_eq_map_int (r i)
  set N := ∏ i ∈ Finset.range p.natDegree, den2 i
  have hN : 0 < N := Finset.prod_pos fun i _ => hDenPos7 i
  set pB := p.map (algebraMap adjoinRing (FunctionField3 g))
  have hPBMonic : pB.Monic := hMonic19.map _
  have hNatDegreeMap2 : pB.natDegree = p.natDegree := hMonic19.natDegree_map _
  have hRootEval7 : pB.eval₂ (RingHom.id _) x = 0 := by
    rw [Polynomial.eval₂_map]
    simpa using hp
  set q' := pB.scaleRoots (N : FunctionField3 g)
  have hScaledEvalZero : q'.eval₂ (RingHom.id _) ((N : FunctionField3 g) * x) = 0 := by
    simpa using Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id _) (s := (N : FunctionField3 g)) hRootEval7
  have hScaledMonic : q'.Monic := (Polynomial.monic_scaleRoots_iff _).mpr hPBMonic
  have hlift : q' ∈ Polynomial.lifts φ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, hNatDegreeMap2]
    rcases lt_trichotomy i p.natDegree with hi | rfl | hi
    · obtain ⟨K, hK⟩ : den2 i ∣ N := Finset.dvd_prod_of_mem den2 (Finset.mem_range.mpr hi)
      obtain ⟨k, hk⟩ : ∃ k, p.natDegree - i = k + 1 := ⟨p.natDegree - i - 1, by omega⟩
      refine ⟨(N : MvPolynomial (ThetaCharacteristic g M) ℤ) ^ k * ((K : MvPolynomial _ ℤ) * zLast i), ?_⟩
      have hc : pB.coeff i = ((p.coeff i : adjoinRing) : FunctionField3 g) := (Polynomial.coeff_map _ _).trans rfl
      simp only [hk, map_mul, map_pow, map_natCast, hφ, hzi, hr, pow_succ, hc, hK, Nat.cast_mul]
      ring
    · refine ⟨1, ?_⟩
      rw [map_one, Nat.sub_self, pow_zero, mul_one, ← hNatDegreeMap2]
      exact hPBMonic.coeff_natDegree.symm
    · refine ⟨0, ?_⟩
      rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  obtain ⟨q, hQMapEq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hScaledMonic
  refine ⟨N, hN, q, hqm, ?_⟩
  rw [← hScaledEvalZero, ← hQMapEq, Polynomial.eval₂_map, RingHom.id_comp]

private theorem theta_adjoin_le_mapped_algebra {M : ℕ} :
    Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M)) ≤ thetaJacobianAlgebraImage g M :=
  Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    exact Subalgebra.mem_map.mpr ⟨thetaGenerator M a, theta_constant_mem_jacobian_algebra M a, rfl⟩)

private theorem map_mem_theta_adjoin {M : ℕ} {r : SiegelChartAlgebra g}
    (hr : r ∈ Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M))) :
    algebraMap (SiegelChartAlgebra g) (FunctionField3 g) r ∈ Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M)) := by
  set f := IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g)
  have h : f r ∈ (Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M))).map f :=
    Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩
  rw [AlgHom.map_adjoin] at h
  refine Algebra.adjoin_mono ?_ h
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, rfl⟩

private theorem mapped_span_of_theta_span {M : ℕ} {s : Finset (SiegelChartAlgebra g)}
    (hs : (thetaJacobianAlgebra g M : Set (SiegelChartAlgebra g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M))) (s : Set (SiegelChartAlgebra g)))
    (N : Submodule (Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M))) (FunctionField3 g))
    (hN : ∀ F ∈ s, algebraMap (SiegelChartAlgebra g) (FunctionField3 g) F ∈ N) {y : FunctionField3 g}
    (hy : y ∈ thetaJacobianAlgebraImage g M) : y ∈ N := by
  obtain ⟨F, hF, rfl⟩ := Subalgebra.mem_map.mp hy
  have hF' : F ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M))) (s : Set _) := by
    rw [← SetLike.mem_coe, ← hs]; exact hF
  clear hF hy
  induction hF' using Submodule.span_induction with
  | mem x hx => exact hN x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact N.smul_mem (⟨_, map_mem_theta_adjoin a.2⟩ : Algebra.adjoin ℚ _) hx

private theorem integral_over_theta_of_finite_span {M : ℕ} (hfin : thetaJacobianModuleFinite g M) {x : FunctionField3 g}
    (hx : x ∈ thetaJacobianAlgebraImage g M) : IsIntegral (Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M))) x := by
  classical
  obtain ⟨s, hs⟩ := hfin
  set adjoinRing := Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M))
  set f := IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g)
  set N : Submodule adjoinRing (FunctionField3 g) := Submodule.span adjoinRing (f '' (s : Set (SiegelChartAlgebra g)))
  have hsub₁ : ∀ y ∈ thetaJacobianAlgebraImage g M, y ∈ N := fun y hy =>
    mapped_span_of_theta_span hs N (fun F hF => Submodule.subset_span ⟨F, hF, rfl⟩) hy
  have hNSubset : ∀ y ∈ N, y ∈ thetaJacobianAlgebraImage g M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F, hFs, rfl⟩ := hx
      exact Subalgebra.mem_map.mpr ⟨F, by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span hFs, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def]
      exact mul_mem (theta_adjoin_le_mapped_algebra a.2) hx
  refine isIntegral_of_smul_mem_submodule N ?_ ⟨s.image f, by rw [Finset.coe_image]⟩ x
    fun n hn => hsub₁ _ (mul_mem hx (hNSubset n hn))
  exact fun h => one_ne_zero ((Submodule.mem_bot _).mp (h ▸ hsub₁ 1 (one_mem _)))

private theorem integral_over_theta_of_integral_elem {M : ℕ} (hfin : thetaJacobianModuleFinite g M) {R : Type*}
    [CommRing R] (f : R →+* FunctionField3 g) (hf : ∀ r, f r ∈ thetaJacobianAlgebraImage g M) {x : FunctionField3 g}
    (hx : f.IsIntegralElem x) :
    IsIntegral (Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M))) x := by
  set adjoinRing := Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M))
  set C := integralClosure adjoinRing (FunctionField3 g)
  have hC : ∀ r, f r ∈ C := fun r => integral_over_theta_of_finite_span hfin (hf r)
  let f' : R →+* C := f.codRestrict C hC
  obtain ⟨p, hMonic19, hp⟩ := hx
  exact isIntegral_trans x ⟨p.map f', hMonic19.map _, by rwa [Polynomial.eval₂_map]⟩

private theorem ring_homs_agree_on_rat_constants {τ K : Type*} [Semiring K] (f₁ f₂ : MvPolynomial τ ℚ →+* K) (r : ℚ) :
    f₁ (C r) = f₂ (C r) :=
  RingHom.congr_fun (RingHom.ext_rat (f₁.comp C) (f₂.comp C)) r

private theorem exists_normal_homogeneous_generators (hN : Growth4.WeightedNormalizationPresentation) {σ : Type} [Fintype σ]
    {w : σ → ℕ} {v : σ → SiegelChartAlgebra g} (hWitness : ∀ s, isHomogeneousInScale (w s) (v s)) :
    ∃ (η : Type) (_ : Fintype η) (wt : η → ℕ) (Y : η → FunctionField3 g),
      IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range
        (Sum.elim (fun s => algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (v s)) Y))) ∧
      (∀ y, IsHomogeneousFraction (wt y) (Y y)) ∧
      (∀ y, ∃ P Q : MvPolynomial σ ℚ, aeval v Q ≠ 0 ∧
        Y y = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (aeval v P) /
          algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (aeval v Q)) ∧
      (∀ y, ((algebraMap (SiegelChartAlgebra g) (FunctionField3 g)).comp (aeval (R := ℚ) v).toRingHom).IsIntegralElem (Y y)) := by
  classical
  set π : MvPolynomial σ ℚ →ₐ[ℚ] SiegelChartAlgebra g := aeval v with hPermDef
  set 𝔭 : Ideal (MvPolynomial σ ℚ) := RingHom.ker π with hPrimeDef
  have hPrime : 𝔭.IsPrime := RingHom.ker_isPrime π
  have hhom : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭 := fun P hP m =>
    RingHom.mem_ker.mpr (aeval_rat_weighted_component_eq_zero hWitness (RingHom.mem_ker.mp hP) m)
  obtain ⟨η, hη, wt, J, hBound, hcomap, hIdeal, hint, hRatioBound, hclosed⟩ := hN σ w 𝔭 hPrime hhom
  choose P Q hQ hPQ using hRatioBound
  let ιR : SiegelChartAlgebra g →+* FunctionField3 g := algebraMap (SiegelChartAlgebra g) (FunctionField3 g)
  have hIotaRInjective : Function.Injective ιR := IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g)
  let quotientLift2 : MvPolynomial σ ℚ ⧸ 𝔭 →+* FunctionField3 g :=
    Ideal.Quotient.lift 𝔭 (ιR.comp π.toRingHom) fun a ha => by
      simp [RingHom.mem_ker.mp ha]
  have hLiftInjective : Function.Injective quotientLift2 := RingHom.lift_injective_of_ker_le_ideal 𝔭 _ fun a ha =>
    RingHom.mem_ker.mpr ((map_eq_zero_iff ιR hIotaRInjective).mp (RingHom.mem_ker.mp ha))
  let baseFracField := FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)
  let extendedFracField := FractionRing (MvPolynomial (σ ⊕ η) ℚ ⧸ J)
  let fractionLift : baseFracField →+* FunctionField3 g := IsFractionRing.lift hLiftInjective
  have hle : 𝔭 ≤ J.comap (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom := hcomap.ge
  let quotientMap3 : MvPolynomial σ ℚ ⧸ 𝔭 →+* MvPolynomial (σ ⊕ η) ℚ ⧸ J :=
    Ideal.quotientMap J (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom hle
  have hQuotientMapInj : Function.Injective quotientMap3 := Ideal.quotientMap_injective' hcomap.le
  let extendedFracMap : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* extendedFracField := algebraMap _ extendedFracField
  have hExtendedFracMapInjective : Function.Injective extendedFracMap := IsFractionRing.injective _ _
  let fractionEmbedding : baseFracField →+* extendedFracField := IsFractionRing.lift (g := extendedFracMap.comp quotientMap3) (hExtendedFracMapInjective.comp hQuotientMapInj)
  let baseFracMap : MvPolynomial σ ℚ ⧸ 𝔭 →+* baseFracField := algebraMap _ baseFracField
  let W : σ ⊕ η → baseFracField := Sum.elim (fun s => baseFracMap (Ideal.Quotient.mk 𝔭 (X s)))
    (fun y => baseFracMap (Ideal.Quotient.mk 𝔭 (P y)) / baseFracMap (Ideal.Quotient.mk 𝔭 (Q y)))
  let ψ : MvPolynomial (σ ⊕ η) ℚ →+* baseFracField := eval₂Hom (baseFracMap.comp (algebraMap ℚ _)) W
  have hQImageNeZero : ∀ y, extendedFracMap (Ideal.Quotient.mk J (rename Sum.inl (Q y))) ≠ 0 := fun y h => hQ y (by
    rw [← hcomap, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((map_eq_zero_iff extendedFracMap hExtendedFracMapInjective).mp h))
  have hCompPsiEq : fractionEmbedding.comp ψ = extendedFracMap.comp (Ideal.Quotient.mk J) := by
    refine MvPolynomial.ringHom_ext (fun r => ring_homs_agree_on_rat_constants _ _ r) (fun i => ?_)
    rcases i with s | y
    · simp [ψ, W, fractionEmbedding, baseFracMap, IsFractionRing.lift_algebraMap, quotientMap3, Ideal.quotientMap_mk]
    · simp only [RingHom.comp_apply, ψ, coe_eval₂Hom, eval₂_X, W, Sum.elim_inr, map_div₀, fractionEmbedding, baseFracMap,
        IsFractionRing.lift_algebraMap, quotientMap3, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [div_eq_iff (hQImageNeZero y), ← map_mul, ← map_mul]
      congr 1
      refine Ideal.Quotient.eq.mpr ?_
      rw [← neg_sub]
      exact J.neg_mem (hPQ y)
  have hPsiKillsJ : ∀ G ∈ J, ψ G = 0 := fun G hG => fractionEmbedding.injective (by
    rw [map_zero, ← RingHom.comp_apply, hCompPsiEq, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero])
  let ψ' : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* baseFracField := Ideal.Quotient.lift J ψ hPsiKillsJ
  have hPsiInj2 : Function.Injective ψ' := by
    have h : fractionEmbedding.comp ψ' = extendedFracMap := Ideal.Quotient.ringHom_ext (RingHom.ext fun G => by
      simpa [ψ'] using RingHom.congr_fun hCompPsiEq G)
    exact Function.Injective.of_comp (f := fractionEmbedding) (by rw [← RingHom.coe_comp, h]; exact hExtendedFracMapInjective)
  let Φ : MvPolynomial (σ ⊕ η) ℚ ⧸ J →+* FunctionField3 g := fractionLift.comp ψ'
  have hPhiInjective : Function.Injective Φ := fractionLift.injective.comp hPsiInj2
  let V : σ ⊕ η → FunctionField3 g := fun i => fractionLift (W i)
  have hPhiMk : ∀ G, Φ (Ideal.Quotient.mk J G) = aeval V G := by
    intro G
    have h : fractionLift.comp ψ = (aeval V).toRingHom :=
      MvPolynomial.ringHom_ext (fun r => ring_homs_agree_on_rat_constants _ _ r) (fun i => by simp [ψ, V])
    simpa [Φ, ψ'] using RingHom.congr_fun h G
  have hEvalKillsJ : ∀ G ∈ J, aeval V G = 0 := fun G hG => by
    rw [← hPhiMk, Ideal.Quotient.eq_zero_iff_mem.mpr hG, map_zero]
  have hVl : ∀ s, V (Sum.inl s) = ιR (v s) := fun s => by
    simp [V, W, fractionLift, baseFracMap, IsFractionRing.lift_algebraMap, quotientLift2, π, ιR]
  have hVr : ∀ y, V (Sum.inr y) = ιR (π (P y)) / ιR (π (Q y)) := fun y => by
    simp [V, W, fractionLift, baseFracMap, map_div₀, IsFractionRing.lift_algebraMap, quotientLift2, ιR]
  have hAevalRenameInl : ∀ R : MvPolynomial σ ℚ, aeval V (rename Sum.inl R) = ιR (π R) := fun R => by
    rw [aeval_rename, show V ∘ Sum.inl = fun s => (IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g))
      (v s) from funext hVl, ← comp_aeval, AlgHom.comp_apply]
    rfl
  refine ⟨η, hη, wt, fun y => V (Sum.inr y), ?_, ?_, ?_, ?_⟩
  ·
    have hV : Sum.elim (fun s => ιR (v s)) (fun y => V (Sum.inr y)) = V :=
      funext fun i => i.casesOn (fun s => (hVl s).symm) fun _ => rfl
    have hrange : Algebra.adjoin ℚ (Set.range V) = Φ.toRatAlgHom.range := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      ext z
      refine ⟨fun ⟨G, hG⟩ => ⟨Ideal.Quotient.mk J G, (hPhiMk G).trans hG⟩, fun ⟨a, ha⟩ => ?_⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, (hPhiMk G).symm.trans ha⟩
    rw [hV, hrange]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective Φ.toRatAlgHom hPhiInjective).toRingEquiv
  ·
    intro y
    obtain ⟨e, he⟩ : ∃ e, π (weightedHomogeneousComponent w e (Q y)) ≠ 0 := by
      by_contra! h
      apply hQ y
      rw [RingHom.mem_ker, ← sum_weighted_components_eq_self w (Q y), map_sum]
      exact Finset.sum_eq_zero fun k _ => h k
    have hcomp := hIdeal _ (hPQ y) (wt y + e)
    rw [map_sub, show wt y + e = Sum.elim w wt (Sum.inr y) + e from rfl,
      weighted_component_X_mul, weighted_component_rename_inl,
      weighted_component_rename_inl] at hcomp
    have h0 := hEvalKillsJ _ hcomp
    rw [map_sub, map_mul, aeval_X, hAevalRenameInl, hAevalRenameInl, sub_eq_zero] at h0
    exact ⟨e, π (weightedHomogeneousComponent w (wt y + e) (P y)),
      π (weightedHomogeneousComponent w e (Q y)), he,
      homogeneous_aeval_rat hWitness (weightedHomogeneousComponent_isWeightedHomogeneous _ _),
      homogeneous_aeval_rat hWitness (weightedHomogeneousComponent_isWeightedHomogeneous _ _), h0⟩
  ·
    intro y
    exact ⟨P y, Q y, fun h => hQ y (RingHom.mem_ker.mpr h), hVr y⟩
  ·
    intro y
    obtain ⟨q, hqm, hq⟩ := hint y
    refine ⟨q, hqm, ?_⟩
    have h := hEvalKillsJ _ hq
    rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
    have hcomp : ((aeval (R := ℚ) V : MvPolynomial (σ ⊕ η) ℚ →ₐ[ℚ] FunctionField3 g) :
        MvPolynomial (σ ⊕ η) ℚ →+* FunctionField3 g).comp
        (rename (R := ℚ) (Sum.inl : σ → σ ⊕ η)).toRingHom = ιR.comp π.toRingHom :=
      RingHom.ext fun R => by simpa using hAevalRenameInl R
    rw [hcomp, RingHom.coe_coe, aeval_X] at h
    exact h

private theorem mem_of_pos_nat_mul_mem {S : Subalgebra ℚ (FunctionField3 g)} {x : FunctionField3 g} {n : ℕ}
    (hn : 0 < n) (h : (n : FunctionField3 g) * x ∈ S) : x ∈ S := by
  have hn' : (n : FunctionField3 g) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (FunctionField3 g))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
  have h' := S.smul_mem h ((n : ℚ)⁻¹)
  rwa [Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hn'] at h'

private theorem twist_root_monic_relation (M : ℕ) :
    ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ), q.Monic ∧
      q.eval₂ (eval₂Hom (Int.castRingHom (FunctionField3 g)) (thetaFraction M))
        (algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M)) = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.monic_X_sub_C 1, ?_⟩
    simp [thetaRootOfUnity]
  · have hk : 8 * M ^ 2 ≠ 0 := by positivity
    refine ⟨Polynomial.X ^ (8 * M ^ 2) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hk, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) hk).pow_eq_one
    push_cast at h
    simp [thetaRootOfUnity, ← map_pow, h]

theorem nonempty_normal_theta_presentation (hN : Growth4.WeightedNormalizationPresentation) {M : ℕ} (hfin : thetaJacobianModuleFinite g M)
    (hgr : thetaJacobianHomogeneousDecomposition g M) : Nonempty (NormalThetaPresentation g M) := by
  classical
  obtain ⟨s, hs⟩ := id hfin
  have hRepresentationExists : ∀ f : s, ∃ (D : ℕ) (G : ℕ → SiegelChartAlgebra g),
      (∀ d, G d ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale d (G d)) ∧ (f : SiegelChartAlgebra g) = ∑ d ∈ Finset.range D, G d :=
    fun f => hgr f (by rw [← SetLike.mem_coe, hs]; exact Submodule.subset_span f.2)
  choose D G hG hfG using hRepresentationExists
  set ιR : SiegelChartAlgebra g →+* FunctionField3 g := algebraMap (SiegelChartAlgebra g) (FunctionField3 g)
  let v : ThetaCharacteristic g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → SiegelChartAlgebra g :=
    Sum.elim (thetaGenerator M) (Sum.elim (fun p => G p.1 p.2) fun _ => algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M))
  let w : ThetaCharacteristic g M ⊕ ((Σ f : s, Fin (D f)) ⊕ Unit) → ℕ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0)
  have hWitness : ∀ i, isHomogeneousInScale (w i) (v i) := by
    rintro (a | p | _)
    exacts [scaled_theta_constant_homogeneous M a, (hG p.1 p.2).2, is_homogeneous_in_scale_const _]
  have hVMem : ∀ i, v i ∈ thetaJacobianAlgebra g M := by
    rintro (a | p | _)
    exacts [theta_constant_mem_jacobian_algebra M a, (hG p.1 p.2).1, twist_root_mem_jacobian_algebra M]
  have hAevalMem2 : ∀ r : MvPolynomial _ ℚ, aeval v r ∈ thetaJacobianAlgebra g M := fun r =>
    Algebra.adjoin_le (Set.range_subset_iff.mpr hVMem)
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨r, rfl⟩)
  have hsub : ∀ F ∈ thetaJacobianAlgebra g M, ιR F ∈ thetaJacobianAlgebraImage g M := fun F hF =>
    Subalgebra.mem_map.mpr ⟨F, hF, rfl⟩
  obtain ⟨η', hHalf, hEtaAux, Y, hclosed, hYAux9, hYBound18, hYProperty⟩ := exists_normal_homogeneous_generators hN hWitness
  choose coeffG component_mem prime_property2 using fun p : Σ f : s, Fin (D f) =>
    clear_theta_integrality_denominators (integral_over_theta_of_finite_span hfin (hsub _ (hG p.1 p.2).1))
  choose coeffY hNormYNonneg point_property using fun y => clear_theta_integrality_denominators
    (integral_over_theta_of_integral_elem hfin (ιR.comp (aeval (R := ℚ) v).toRingHom)
      (fun r => hsub _ (hAevalMem2 r)) (hYProperty y))
  let gen : ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η' → FunctionField3 g :=
    Sum.elim (Sum.elim (fun p => (coeffG p : FunctionField3 g) * ιR (G p.1 p.2))
      fun _ => algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M)) fun y => (coeffY y : FunctionField3 g) * Y y
  have hRootEval7 : algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M) = ιR (algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M)) :=
    IsScalarTower.algebraMap_apply ℂ (SiegelChartAlgebra g) (FunctionField3 g) _
  have hAdjoinRangeEq : Algebra.adjoin ℚ (Set.range (Sum.elim (thetaFraction M) gen)) =
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun i => ιR (v i)) Y)) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro (a | (p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inl a), rfl⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inr (Sum.inr ())), hRootEval7.symm⟩
      · exact mul_mem (natCast_mem _ _) (Algebra.subset_adjoin ⟨Sum.inr y, rfl⟩)
    · refine Algebra.adjoin_le (Set.range_subset_iff.mpr ?_)
      rintro ((a | p | _) | y)
      · exact Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩
      · exact mem_of_pos_nat_mul_mem (component_mem p)
          (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl p)), rfl⟩)
      · exact Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inr ())), hRootEval7⟩
      · exact mem_of_pos_nat_mul_mem (hNormYNonneg y) (Algebra.subset_adjoin ⟨Sum.inr (Sum.inr y), rfl⟩)
  refine ⟨{
    η := ((Σ f : s, Fin (D f)) ⊕ Unit) ⊕ η'
    hInstance := inferInstance
    instGrading := inferInstance
    wt := Sum.elim (Sum.elim (fun p => (p.2 : ℕ)) fun _ => 0) hEtaAux
    gen := gen
    root := Sum.inl (Sum.inr ())
    genRootEq := rfl
    genEq := rfl
    weightSpec := ?_
    memAmbient := ?_
    integral := ?_
    containsSubalgebra := ?_
    normal := ?_ }⟩
  · rintro ((p | _) | y)
    · have h := (homogeneous_fraction_of_algebra_map (hG p.1 p.2).2).int_cast_mul2 (coeffG p : ℤ)
      rwa [Int.cast_natCast] at h
    · show IsHomogeneousFraction 0 (algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M))
      rw [hRootEval7]
      exact homogeneous_fraction_of_algebra_map (is_homogeneous_in_scale_const _)
    · have h := (hYAux9 y).int_cast_mul2 (coeffY y : ℤ)
      rwa [Int.cast_natCast] at h
  · rintro ((p | _) | y)
    · exact mul_mem (natCast_mem _ _) (algebra_image_subset_jacobian_field g M (hsub _ (hG p.1 p.2).1))
    · show algebraMap ℂ (FunctionField3 g) (thetaRootOfUnity M) ∈ thetaJacobianField g M
      rw [hRootEval7]
      exact algebra_image_subset_jacobian_field g M (hsub _ (twist_root_mem_jacobian_algebra M))
    · obtain ⟨P, Q, -, hPQ⟩ := hYBound18 y
      refine mul_mem (natCast_mem _ _) ?_
      rw [hPQ]
      exact div_mem (algebra_image_subset_jacobian_field g M (hsub _ (hAevalMem2 P)))
        (algebra_image_subset_jacobian_field g M (hsub _ (hAevalMem2 Q)))
  · rintro ((p | _) | y)
    exacts [prime_property2 p, twist_root_monic_relation M, point_property y]
  · intro y hy
    have hRT : Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M)) ≤
        Algebra.adjoin ℚ (Set.range (Sum.elim (thetaFraction M) gen)) :=
      Algebra.adjoin_mono (by rintro _ ⟨b, rfl⟩; exact ⟨Sum.inl b, rfl⟩)
    let N : Submodule (Algebra.adjoin ℚ (Set.range (thetaFraction (g := g) M))) (FunctionField3 g) :=
      { carrier := Algebra.adjoin ℚ (Set.range (Sum.elim (thetaFraction M) gen))
        add_mem' := add_mem
        zero_mem' := zero_mem _
        smul_mem' := fun c _ hx => mul_mem (hRT c.2) hx }
    refine mapped_span_of_theta_span hs N (fun f hf => ?_) hy
    show ιR f ∈ Algebra.adjoin ℚ _
    rw [show f = ((⟨f, hf⟩ : s) : SiegelChartAlgebra g) from rfl, hfG, map_sum, Finset.sum_range]
    exact sum_mem fun d _ => mem_of_pos_nat_mul_mem (component_mem ⟨⟨f, hf⟩, d⟩)
      (Algebra.subset_adjoin ⟨Sum.inr (Sum.inl (Sum.inl ⟨⟨f, hf⟩, d⟩)), rfl⟩)
  · rw [hAdjoinRangeEq]
    exact hclosed

end ArithmeticCore.AbelianHeights2
