/- Reading edition
Builds linear combinations of commuting nilpotent integer generators, shows their adjoints
cube to zero, and constructs an analytic slice map into automorphisms with identity
derivative behaviour at zero.
-/

import P.PureShimura.A.AnalyticMatricesAndEigenprojections

set_option autoImplicit false
noncomputable section
namespace PureShimura2.N.NilpotentOrbitSlice
open Matrix Complex Filter Topology PureShimura2.Datum2 HermitianTransfer.B PureShimura2.N.ComplexStructureProjections
variable {D : Datum2} (a : D.NilpotentConeData)

section
variable (R : Type) [CommRing R]
def graphPoint : (Fin a.m → R) →ₗ[R] Vec2 D.n R := Fintype.linearCombination R fun j i => (a.N j i : R)
variable {R}
theorem nilpotentCombo_apply (z : Fin a.m → R) : graphPoint a R z = ∑ j, z j • fun i => (a.N j i : R) := Fintype.linearCombination_apply _ _ _
theorem ad_intCast (y : Vec2 D.n ℤ) : (ad D.L R fun i => y i) = (Int.castRingHom R).mapMatrix (ad D.L ℤ y) := by
  ext p q
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, map_apply, smul_eq_mul, eq_intCast,
    Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem ad_nilpotentCombo (z : Fin a.m → R) : ad D.L R (graphPoint a R z) = ∑ j, z j • (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N j)) := by
  rw [nilpotentCombo_apply, ad_eq_ad_linear, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ← ad_eq_ad_linear, ad_intCast]
theorem empty2 (z : Fin a.m → R) : ad D.L R (graphPoint a R z) ^ 3 = 0 := by
  simp only [pow_three', ad_nilpotentCombo, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
    fun i j k => (a.stabilizer_proj_eq_of_cond_indep i j k).2, map_zero, smul_zero, Finset.sum_const_zero]
theorem stabilizer_proj_eq_of_cond_indep (z z' : Fin a.m → R) : ad D.L R (graphPoint a R z) *ᵥ graphPoint a R z' = 0 := by
  have : ∀ i j, (Int.castRingHom R).mapMatrix (ad D.L ℤ (a.N i)) *ᵥ (fun k => (a.N j k : R)) = 0 := fun i j => funext fun k =>
    ((Int.castRingHom R).map_mulVec _ _ k).symm.trans (by rw [(a.stabilizer_proj_eq_of_cond_indep i j i).1]; exact map_zero _)
  rw [ad_nilpotentCombo, nilpotentCombo_apply]
  simp only [sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, this, smul_zero, Finset.sum_const_zero]
end
theorem complexCombo_eq (z : Fin a.m → ℂ) : a.coordVal z = graphPoint a ℂ z := (nilpotentCombo_apply a z).symm

theorem indicator2 {t : Fin a.m → ℝ} (e : graphPoint a ℝ t = 0) : t = 0 := by
  have i0 : LinearIndependent ℤ fun j i => (a.N j i : ℚ) := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 a.ind x (funext fun i => Int.cast_injective (α := ℚ) (by simpa using congrFun h i))
  refine funext (Fintype.linearIndependent_iff.1 ((linearIndependent_algebraMap_comp_iff (S := ℝ)).2
    ((LinearIndependent.iff_fractionRing ℤ ℚ).1 i0)) t (funext fun i => ?_))
  simpa [nilpotentCombo_apply] using congrFun e i

theorem eq_zero_of_ad_relation {y : Vec2 D.n ℝ} (h : y ∈ D.X) {s t : Fin a.m → ℝ}
    (e : ad D.L ℝ y *ᵥ graphPoint a ℝ s = ad D.L ℝ y ^ 2 *ᵥ graphPoint a ℝ t) : t = 0 := by
  refine indicator2 a (by_contra fun n => ?_)
  have p := (mem_periodPoints_iff h).2.dotProduct_mulVec_pos n
  have t0 : (ad D.L ℝ (graphPoint a ℝ t) * ad D.L ℝ (graphPoint a ℝ t)).trace = 0 :=
    (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left ⟨3, empty2 a t⟩)).eq_zero
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← e, mulVec_add, dotProduct_neg,
    dotProduct_add, killing_eq_trace_ad_mul, t0, ad_mul_vec_antisymm y, mulVec_smul, mulVec_neg, mulVec_mulVec, eq_neg_of_add_eq_zero_right (ad_skew_killing (L := D.L) (graphPoint a ℝ s)),
    neg_mulVec, neg_neg, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, vecMul_transpose, stabilizer_proj_eq_of_cond_indep] at p
  simp at p

theorem map_ofReal_mulVec (A : SquareMatrix D.n ℝ) (v : Vec2 D.n ℝ) : A.map ofReal *ᵥ permutationTags v = permutationTags (A *ᵥ v) :=
  funext fun i => (ofRealHom.map_mulVec A v i).symm
theorem nilpotentCombo_re_im (z : Fin a.m → ℂ) : graphPoint a ℂ z = permutationTags (graphPoint a ℝ fun j => (z j).re) + I • permutationTags (graphPoint a ℝ fun j => (z j).im) :=
  funext fun i => by
    simp only [nilpotentCombo_apply, permutationTags, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (-(a.N j i : ℂ)) * re_add_im (z j)

theorem inj {y : Vec2 D.n ℝ} (h : y ∈ D.X) {z : Fin a.m → ℂ} (e : D.pm y *ᵥ graphPoint a ℂ z = 0) : z = 0 := by
  rw [pm, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec, nilpotentCombo_re_im, ad_ofReal_eq_map] at e
  simp only [mulVec_add, mulVec_smul, map_ofReal_mulVec, mulVec_mulVec, ← pow_two] at e
  have e1 := eq_zero_of_ad_relation a h (s := fun j => (z j).re) (t := fun j => (z j).im) (funext fun i => by
    simpa [permutationTags] using congrArg im (congrFun e i))
  have e2 := eq_zero_of_ad_relation a h (s := -fun j => (z j).im) (t := fun j => (z j).re) (funext fun i => by
    rw [map_neg, mulVec_neg]
    simpa [permutationTags] using congrArg re (congrFun e i))
  exact funext fun j => Complex.ext (congrFun e2 j) (congrFun e1 j)

theorem exists_coordinates {x : Vec2 D.n ℝ} (h : x ∈ D.X) : ∃ (k : ℕ) (ξ : Fin k → Vec2 D.n ℂ) (l : Vec2 D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)),
    (∀ i, D.pm x *ᵥ ξ i = ξ i) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ graphPoint a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l {w | D.pm x *ᵥ w = w} := by
  have s : D.pm x * D.pm x = D.pm x := minusProj_idempotent (ResidueVector h)
  let f := (D.pm x).mulVecLin ∘ₗ graphPoint a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let W' := W ⊓ LinearMap.eqLocus (D.pm x).mulVecLin LinearMap.id
  let b := Module.finBasis ℂ W'
  let T := f.coprod (W'.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ graphPoint a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e')))
  have hFixedInRange : ∀ w, D.pm x *ᵥ w = w → ∃ p, T p = w := fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    rw [mulVec_add, show D.pm x *ᵥ f z = f z from (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) s)] at e
    exact ⟨(z, b.equivFun ⟨w', m, add_left_cancel e⟩), congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  refine ⟨_, fun i => (b i).1, l, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p, fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := hFixedInRange w m
  obtain ⟨p', rfl⟩ := hFixedInRange w' m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

variable {k : ℕ} (ξ : Fin k → Vec2 D.n ℂ)
def G (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : SquareMatrix D.n ℂ := D.e2 (a.coordVal p.1) * D.e2 (∑ i, p.2 i • ξ i)
theorem e2_zero2 : D.e2 0 = 1 := by rw [e2, ad_eq_ad_linear, map_zero]; simp
theorem G_zero : G a ξ 0 = 1 := by simp [G, NilpotentConeData.coordVal, e2_zero2]
theorem sliceMap_mem_analytic {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {p : X → (Fin a.m → ℂ) × (Fin k → ℂ)} (h : HasPolynomialCoordinates 𝓡 fun x => (p x).1)
    (h' : HasPolynomialCoordinates 𝓡 fun x => (p x).2) : BoundedEntries 𝓡 fun x => G a ξ (p x) := (h.padded_tensor_map_iff _).e2.mul (h'.padded_tensor_map_iff _).e2
theorem analyticAt_sliceMap (p : (Fin a.m → ℂ) × (Fin k → ℂ)) : AnalyticAt ℂ (F := hasGraphSizeBound D.n) (G a ξ) p :=
  (sliceMap_mem_analytic a ξ (vector_mem_analyticAt_iff.2 analyticAt_fst) (vector_mem_analyticAt_iff.2 analyticAt_snd)).hAnalytic2
theorem tendsto_sliceMap_one : Tendsto (G a ξ) (𝓝 0) (𝓝 1) := by
  rw [← G_zero a ξ]
  exact (analyticAt_sliceMap a ξ 0).continuousAt
variable {ξ}
theorem projector_fixes_sum {x : Vec2 D.n ℝ} (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (u : Fin k → ℂ) : D.pm x *ᵥ ∑ i, u i • ξ i = ∑ i, u i • ξ i := by
  simp only [mulVec_sum, mulVec_smul, hξ]
theorem isAutomorphism_e2_combo (idealUnit : domainAutomorphismProperties) (z : Fin a.m → ℂ) : isAutomorphismMatrix D (D.e2 (a.coordVal z)) := (idealUnit D).1 _ (complexCombo_eq a z ▸ empty2 a z)
theorem isAutomorphism_sliceMap (idealUnit : domainAutomorphismProperties) {x : Vec2 D.n ℝ} (h : x ∈ D.X) (hξ : ∀ i, D.pm x *ᵥ ξ i = ξ i) (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    isAutomorphismMatrix D (G a ξ p) := mul_mem12 (isAutomorphism_e2_combo a idealUnit _) ((idealUnit D).1 _ (((idealUnit D).2.2 x h).2.1 _ (projector_fixes_sum hξ _)))
theorem fderiv_sliceMap_zero (p : (Fin a.m → ℂ) × (Fin k → ℂ)) :
    fderiv ℂ (F := hasGraphSizeBound D.n) (G a ξ) 0 p = ad D.L ℂ (graphPoint a ℂ p.1 + ∑ i, p.2 i • ξ i) := by
  have e : ∀ (t : ℂ) Z, D.e2 (t • Z) = 1 + t • (ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2) := fun t Z => by
    rw [e2, ad_eq_ad_linear, map_smul, ← ad_eq_ad_linear, _root_.smul_pow]
    module
  have i : (fun t : ℂ => t) ∈ analyticAtSubalgebra (0 : ℂ) := analyticAt_id
  have n : ∀ Z, BoundedEntries (analyticAtSubalgebra (0 : ℂ)) fun t => ad D.L ℂ Z + t • (2 : ℂ)⁻¹ • ad D.L ℂ Z ^ 2 := fun Z =>
    (BoundedEntries.const _).add (BoundedEntries.smul i (BoundedEntries.const _))
  refine (coordinateTransformDerivatives (F := hasGraphSizeBound D.n) (c := (1 : SquareMatrix D.n ℂ)) (analyticAt_sliceMap a ξ 0).differentiableAt (((n (graphPoint a ℂ p.1)).add (n (∑ i, p.2 i • ξ i))).add
    (BoundedEntries.smul i ((n (graphPoint a ℂ p.1)).mul (n (∑ i, p.2 i • ξ i))))).hAnalytic2.differentiableAt fun t => ?_).trans ?_
  · have : ∀ A B : SquareMatrix D.n ℂ, (1 + t • A) * (1 + t • B) = 1 + t • (A + B + t • (A * B)) := fun A B => by
      simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine Eq.trans ?_ (this _ _)
    rw [zero_add, ← e, ← e, G, complexCombo_eq, Prod.smul_fst, map_smul, Finset.smul_sum]
    simp only [Prod.smul_snd, Pi.smul_apply, smul_assoc]
    rfl
  · rw [ad_eq_ad_linear (_ + _), map_add]
    simp only [zero_smul, add_zero]
    rfl

theorem slice : LocalChartFromStructure := fun ch idealUnit hBase D a x₀ h => by
  obtain ⟨k, ξ, l, hξ, hl, hRel⟩ := exists_coordinates a h
  obtain ⟨Φ, hPhi, hPhiLowerBound, hPhiUpperBound⟩ := hBase D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (idealUnit D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, movesTo D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((tendsto_sliceMap_one a ξ).eventually (hPhiUpperBound _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (isAutomorphism_sliceMap a idealUnit h hξ p)
      ⟨y, e'⟩
  rw [← G_zero a ξ] at hPhi hPhiLowerBound
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p)))
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (hPhi.hasStrictFDerivAt.comp 0 (analyticAt_sliceMap a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := hasGraphSizeBound D.n) (G a ξ) 0 p)) = p
    rw [fderiv_sliceMap_zero, hPhiLowerBound _ rfl, mulVec_add, projector_fixes_sum hξ, hl]
  refine ⟨k, ξ, hξ, fun O hO => ?_, _, ev.and S.eventually_left_inverse, fun p ⟨⟨y, t, e⟩, i⟩ p' ⟨⟨y', t', e'⟩, i'⟩ x u u' => ?_⟩
  · obtain ⟨y, t, e⟩ := ev.self_of_nhds
    rw [G_zero] at t
    rw [(c _ _ one_mem8 (movesTo_one_self h)).1 y t] at e
    have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
    rw [S.map_nhds_eq_of_equiv, ← e] at m
    filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt (c1 x₀ h)) m,
      self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
    have := hRel (c2 y t.1).1 (c2 x hx).1 ((congrArg l e).trans f)
    exact ⟨p, o, (c _ _ ((idealUnit D).1 _ (n _ (c2 x hx).1)) (c2 x hx).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩
  · rw [← i, ← i', ← e, ← e', ← (c _ _ (isAutomorphism_sliceMap a idealUnit h hξ p) t).1 x u, ← (c _ _ (isAutomorphism_sliceMap a idealUnit h hξ p') t').1 x u']

end PureShimura2.N.NilpotentOrbitSlice
