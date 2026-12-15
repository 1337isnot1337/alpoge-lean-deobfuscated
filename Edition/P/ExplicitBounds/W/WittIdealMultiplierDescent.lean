/- Reading edition
Descends ideal-membership multipliers from an extension field to an embedded integral
domain via linear functionals and denominator clearing, then splits base Witt coordinates
to descend multipliers from specialized Witt ideals.
-/

import P.ExplicitBounds.G.GenericWittLiftingReductionCriteria

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

section PolynomialMaps
variable {F Ω V : Type}

private def mapLinearCoeff [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F) :
    MvPolynomial V Ω →+ MvPolynomial V F where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

private theorem mapLinearCoeff_coeff [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (q : MvPolynomial V Ω) (n : V →₀ ℕ) : (mapLinearCoeff l q).coeff n = l (q.coeff n) :=
  rfl

private theorem mapLinearCoeff_mul_map [CommRing F] [CommRing Ω] [Algebra F Ω] (l : Ω →ₗ[F] F)
    (c : MvPolynomial V Ω) (g : MvPolynomial V F) :
    mapLinearCoeff l (c * map (algebraMap F Ω) g) = mapLinearCoeff l c * g := by
  classical
  ext n
  rw [mapLinearCoeff_coeff, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, mapLinearCoeff_coeff, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

open Classical in
private theorem eq_sum_basis_mul_map [Field F] [Field Ω] [Algebra F Ω] (q : MvPolynomial V Ω) :
    let b := Module.Basis.ofVectorSpace F Ω
    q = ∑ k ∈ q.support.biUnion fun n => (b.repr (q.coeff n)).support,
      C (b k) * map (algebraMap F Ω) (mapLinearCoeff (b.coord k) q) := by
  intro b
  ext n
  rw [coeff_sum]
  simp only [coeff_C_mul, coeff_map, mapLinearCoeff_coeff, Module.Basis.coord_apply]
  have hsub : (b.repr (q.coeff n)).support ⊆
      q.support.biUnion fun n => (b.repr (q.coeff n)).support := by
    by_cases hn : n ∈ q.support
    · exact Finset.subset_biUnion_of_mem (fun n => (b.repr (q.coeff n)).support) hn
    · rw [notMem_support_iff.mp hn, map_zero, Finsupp.support_zero]
      exact Finset.empty_subset _
  conv_lhs => rw [← b.linearCombination_repr (q.coeff n), Finsupp.linearCombination_apply]
  rw [Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) fun i _ => zero_smul F (b i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, mul_comm]

open Classical in
private theorem exists_multiplier_descent_field [Field F] [Field Ω] [Algebra F Ω]
    (S : Set (MvPolynomial V F)) (f₀ : MvPolynomial V F) (s : MvPolynomial V Ω) (a : V → Ω)
    (hs : eval a s ≠ 0)
    (hmem : s * map (algebraMap F Ω) f₀ ∈ Ideal.span (map (algebraMap F Ω) '' S)) :
    ∃ q : MvPolynomial V F, eval a (map (algebraMap F Ω) q) ≠ 0 ∧ q * f₀ ∈ Ideal.span S := by
  set b := Module.Basis.ofVectorSpace F Ω
  have hk : ∃ k, eval a (map (algebraMap F Ω) (mapLinearCoeff (b.coord k) s)) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hs
    rw [eq_sum_basis_mul_map (F := F) s, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_mul, h k, mul_zero]
  obtain ⟨k, hk⟩ := hk
  refine ⟨mapLinearCoeff (b.coord k) s, hk, ?_⟩
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  rw [← mapLinearCoeff_mul_map, ← hc, map_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [smul_eq_mul, mapLinearCoeff_mul_map]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (ht i.2))

end PolynomialMaps

section FractionField
variable {R F Ω V : Type} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω]

omit [IsDomain R] [IsFractionRing R F] in
private theorem exists_map_eq_C_mul_of_is_integer_smul (b : R) (q : MvPolynomial V F)
    (hq : ∀ y ∈ q.coeffs, IsLocalization.IsInteger R (b • y)) :
    ∃ q' : MvPolynomial V R, map (algebraMap R F) q' = C (algebraMap R F b) * q := by
  have hr : C (algebraMap R F b) * q ∈ Set.range (map (algebraMap R F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hy
    rw [mem_support_iff, coeff_C_mul] at hn
    rw [coeff_C_mul]
    have hCoeffMem : q.coeff n ∈ q.coeffs :=
      coeff_mem_coeffs n (right_ne_zero_of_mul hn)
    obtain ⟨r, hr⟩ := hq _ hCoeffMem
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  exact hr

open Classical in
private theorem exists_multiplier_clear_denoms (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (q : MvPolynomial V F) (a : V → Ω) (hq : eval a (map (algebraMap F Ω) q) ≠ 0)
    (hmem : q * map (algebraMap R F) f₀ ∈ Ideal.span (map (algebraMap R F) '' S)) :
    ∃ t : MvPolynomial V R, eval a (map ((algebraMap F Ω).comp (algebraMap R F)) t) ≠ 0 ∧
      t * f₀ ∈ Ideal.span S := by
  rw [← Ideal.submodule_span_eq] at hmem
  obtain ⟨u, hu, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 hmem
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    ((insert q (Finset.univ.image c)).biUnion fun y => y.coeffs)
  have hint : ∀ y ∈ insert q (Finset.univ.image c), ∃ y' : MvPolynomial V R,
      map (algebraMap R F) y' = C (algebraMap R F b) * y := fun y hy =>
    exists_map_eq_C_mul_of_is_integer_smul (b : R) y fun z hz => hb z (Finset.mem_biUnion.mpr ⟨y, hy, hz⟩)
  obtain ⟨t, ht⟩ := hint q (Finset.mem_insert_self _ _)
  choose c' hc' using fun i => hint (c i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i)))
  have hMapBNeZero : algebraMap R F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨t, ?_, ?_⟩
  · rw [← map_map, ht, map_mul, map_C, map_mul, eval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap F Ω).injective).mpr hMapBNeZero) hq
  · have heq : t * f₀ = ∑ i, c' i * (i : MvPolynomial V R) := by
      apply map_injective _ (IsFractionRing.injective R F)
      rw [map_mul, ht, map_sum, mul_assoc, ← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hc' i, smul_eq_mul, mul_assoc]
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (hu i.2))

end FractionField

open Classical in
private theorem exists_multiplier_descent {R Ω V : Type} [CommRing R] [IsDomain R] [Field Ω]
    (e : R →+* Ω) (he : Function.Injective e) (S : Set (MvPolynomial V R)) (f₀ : MvPolynomial V R)
    (s : MvPolynomial V Ω) (a : V → Ω) (hs : eval a s ≠ 0)
    (hmem : s * map e f₀ ∈ Ideal.span (map e '' S)) :
    ∃ t : MvPolynomial V R, eval a (map e t) ≠ 0 ∧ t * f₀ ∈ Ideal.span S := by
  let _ : Algebra (FractionRing R) Ω := (IsFractionRing.lift he).toAlgebra
  have hcomp : (algebraMap (FractionRing R) Ω).comp (algebraMap R (FractionRing R)) = e :=
    RingHom.ext fun r => IsFractionRing.lift_algebraMap he r
  have hMapFactor : ∀ q : MvPolynomial V R, map e q =
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := fun q => by
    rw [map_map, hcomp]
  have hMapEq34 : ⇑(map e : MvPolynomial V R →+* MvPolynomial V Ω) = fun q =>
      map (algebraMap (FractionRing R) Ω) (map (algebraMap R (FractionRing R)) q) := funext hMapFactor
  rw [hMapFactor, hMapEq34] at hmem
  obtain ⟨q, hq, hqProp⟩ := exists_multiplier_descent_field
    (map (algebraMap R (FractionRing R)) '' S) _ s a hs (by simpa only [Set.image_image] using hmem)
  obtain ⟨t, ht, hEval11⟩ := exists_multiplier_clear_denoms S f₀ q a hq hqProp
  exact ⟨t, by rwa [hcomp] at ht, hEval11⟩

section Variables
variable {m : ℕ} {K ι : Type} [Field K] (T : Finset ι)

private def restrictCoordIdx (v : CoordIndex fun _ : ι => m + 1) (h : v.1.1 ∈ T) : CoordIndex fun _ : T => m + 1 :=
  ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩

private def includeCoordIdx (w : CoordIndex fun _ : T => m + 1) : CoordIndex fun _ : ι => m + 1 :=
  ⟨(w.1.1.1, w.1.2), w.2⟩

private def splitBaseVars [DecidableEq ι] :
    MvPolynomial (CoordIndex fun _ : ι => m + 1) K →ₐ[K]
      MvPolynomial (CoordIndex fun _ : ι => m + 1) (MvPolynomial (CoordIndex fun _ : T => m + 1) K) :=
  aeval fun v => if h : v.1.1 ∈ T then C (X (restrictCoordIdx T v h)) else X v

private def unsplitBaseVars :
    MvPolynomial (CoordIndex fun _ : ι => m + 1) (MvPolynomial (CoordIndex fun _ : T => m + 1) K) →+*
      MvPolynomial (CoordIndex fun _ : ι => m + 1) K :=
  eval₂Hom (rename (includeCoordIdx T)).toRingHom X

private theorem unsplitBaseVars_splitBaseVars [DecidableEq ι] (q : MvPolynomial (CoordIndex fun _ : ι => m + 1) K) :
    unsplitBaseVars T (splitBaseVars T q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [splitBaseVars, unsplitBaseVars, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [splitBaseVars, unsplitBaseVars, aeval_X, h, dite_true, coe_eval₂Hom, eval₂_C]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
      rfl
    · simp [splitBaseVars, unsplitBaseVars, h]

end Variables

private theorem ev_X {p : ℕ} {ι : Type} (K : Type) [Field K] (d : ι → ℕ) {S : Type} [CommRing S]
    [Algebra K S] (z : CoordinateFamily p ι S) (v : CoordIndex d) : ev K d z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

private theorem specialize_eq_map_splitBaseVars {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω]
    [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : CoordinateFamily p ι Ω)
    (q : MvPolynomial (CoordIndex fun _ : ι => m + 1) K) :
    specializeWittCoords T x q =
      map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (splitBaseVars T q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [specializeWittCoords, splitBaseVars, MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    by_cases h : v.1.1 ∈ T
    · simp only [specializeWittCoords, wittCoordValue, aeval_X, h, ↓reduceIte, AlgHom.toRingHom_eq_coe,
        splitBaseVars, restrictCoordIdx, ↓reduceDIte, map_C, RingHom.coe_coe, C_inj]
      exact (ev_X K (fun _ : T => m + 1) (fun l => x l) ⟨(⟨v.1.1, h⟩, v.1.2), v.2⟩).symm
    · simp [specializeWittCoords, splitBaseVars, h]

private theorem ev_unsplitBaseVars {p : ℕ} {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (T : Finset ι) (x : CoordinateFamily p ι Ω)
    (u : MvPolynomial (CoordIndex fun _ : ι => m + 1) (MvPolynomial (CoordIndex fun _ : T => m + 1) K)) :
    ev K (fun _ : ι => m + 1) x (unsplitBaseVars T u) =
      eval (wittCoordValue x) (map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom u) := by
  induction u using MvPolynomial.induction_on with
  | C r =>
    have hr : (ev K (fun _ : ι => m + 1) x).comp (rename (includeCoordIdx T)) =
        ev K (fun _ : T => m + 1) fun l => x l := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, rename_X, ev_X]
      rfl
    simp only [unsplitBaseVars, coe_eval₂Hom, eval₂_C, map_C, eval_C]
    exact DFunLike.congr_fun hr r
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    simp [unsplitBaseVars, ev, wittCoordValue]

theorem witt_ideal_multiplier_descent : IdealMembershipDescentOfInjectiveEval := by
  intro p _ m K Ω ι _ _ _ _ T x hInj G f s hs hmem
  obtain ⟨t, ht, hEval11⟩ := exists_multiplier_descent
    (ev K (fun _ : T => m + 1) fun l => x l).toRingHom hInj (splitBaseVars T '' G) (splitBaseVars T f) s
    (wittCoordValue x) hs (by
      have hMapEq34 : ⇑(specializeWittCoords T x) = fun q =>
          map (ev K (fun _ : T => m + 1) fun l => x l).toRingHom (splitBaseVars T q) :=
        funext (specialize_eq_map_splitBaseVars T x)
      rw [hMapEq34] at hmem
      simpa only [Set.image_image] using hmem)
  refine ⟨unsplitBaseVars T t, ?_, ?_⟩
  · rw [ev_unsplitBaseVars]
    exact ht
  · have h := Ideal.mem_map_of_mem (unsplitBaseVars T) hEval11
    rw [Ideal.map_span, Set.image_image] at h
    simp only [unsplitBaseVars_splitBaseVars, Set.image_id'] at h
    rwa [map_mul, unsplitBaseVars_splitBaseVars] at h

end ArithBounds.ProjectiveEstimates.OrderedLevels
