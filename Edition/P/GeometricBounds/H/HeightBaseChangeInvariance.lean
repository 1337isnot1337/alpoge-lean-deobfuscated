/- Reading edition
Proves the logarithmic height of a tuple multiplies by the field degree under base change,
by comparing infinite place maxima via multiplicities and finite place products
separately.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open NumberField Height Module Polynomial

namespace height_base_change

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

omit [NumberField F] [NumberField E] in
theorem liesOver_iff_comap_eq2 (v : InfinitePlace F) (w : InfinitePlace E) :
    w.LiesOver v ↔ w.comap (algebraMap F E) = v := by
  constructor
  · intro h
    exact InfinitePlace.LiesOver.comap_eq w v
  · intro h
    subst h
    exact ⟨rfl⟩

open scoped Classical in
theorem sum_mult_placesOver (v : InfinitePlace F) :
    ∑ w ∈ (v.placesOver E).toFinset, w.mult = finrank F E * v.mult := by
  rw [← InfinitePlace.sum_inertiaDeg_eq_finrank F E v, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' : w ∈ InfinitePlace.placesOver E v := Set.mem_toFinset.mp hw
  have : w.LiesOver v := hw'
  rw [InfinitePlace.inertiaDeg_eq_finrank v w, ← InfinitePlace.mult_mul_finrank (v := v) w,
    mul_comm]

open scoped Classical in
theorem infinite_height_base_change {ι : Type} (x : ι → F) :
    ∏ w : InfinitePlace E, (⨆ i, w (algebraMap F E (x i))) ^ w.mult =
      (∏ v : InfinitePlace F, (⨆ i, v (x i)) ^ v.mult) ^ finrank F E := by
  rw [← Finset.prod_fiberwise Finset.univ (fun w : InfinitePlace E => w.comap (algebraMap F E)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h1 : ∀ w ∈ Finset.univ.filter (fun w : InfinitePlace E => w.comap (algebraMap F E) = v),
      (⨆ i, w (algebraMap F E (x i))) ^ w.mult = (⨆ i, v (x i)) ^ w.mult := by
    intro w hw
    have hw' : w.comap (algebraMap F E) = v := (Finset.mem_filter.mp hw).2
    congr 1
    exact iSup_congr fun i => InfinitePlace.comp_of_comap_eq hw' (x i)
  have h2 : Finset.univ.filter (fun w : InfinitePlace E => w.comap (algebraMap F E) = v) =
      (v.placesOver E).toFinset := by
    ext w
    rw [Finset.mem_filter, Set.mem_toFinset]
    simp only [Finset.mem_univ, true_and]
    exact (liesOver_iff_comap_eq2 v w).symm
  rw [Finset.prod_congr rfl h1, Finset.prod_pow_eq_pow_sum, ← pow_mul, h2,
    sum_mult_placesOver, mul_comm]

theorem finite_height_base_change {ι : Type} [Finite ι] (y : ι → 𝓞 F) (hy : y ≠ 0) :
    ∏ᶠ w : FinitePlace E, ⨆ i, w (algebraMap F E (y i)) =
      (∏ᶠ v : FinitePlace F, ⨆ i, v (y i)) ^ finrank F E := by
  set wittVarsMapped : ι → 𝓞 E := fun i => algebraMap (𝓞 F) (𝓞 E) (y i) with hP3
  have hNeZero25 : wittVarsMapped ≠ 0 := by
    intro h
    apply hy
    funext i
    have := congrFun h i
    simp only [hP3, Pi.zero_apply] at this
    exact (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E)) (by simpa using this)
  have hcoe : ∀ i, algebraMap F E (y i) = ((wittVarsMapped i : 𝓞 E) : E) := by
    intro i
    simp [hP3, ← IsScalarTower.algebraMap_apply]
  have hF := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have hE := NumberField.absNorm_mul_finprod_finitePlace_eq_one hNeZero25
  have hI : Ideal.span (Set.range wittVarsMapped) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 F) (𝓞 E)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hI, Ideal.absNorm_algebraMap, Nat.cast_pow] at hE
  simp_rw [hcoe]
  set a : ℝ := ((Ideal.span (Set.range y)).absNorm : ℝ)
  set P := ∏ᶠ v : FinitePlace F, ⨆ i, v (y i)
  set Q := ∏ᶠ w : FinitePlace E, ⨆ i, w ((wittVarsMapped i : 𝓞 E) : E)
  have hd : finrank (𝓞 F) (𝓞 E) = finrank F E :=
    (IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E).symm
  rw [hd] at hE
  calc Q = Q * (a * P) ^ finrank F E := by rw [hF, one_pow, mul_one]
    _ = (a ^ finrank F E * Q) * P ^ finrank F E := by ring
    _ = P ^ finrank F E := by rw [hE, one_mul]

end height_base_change

theorem height_base_change : HeightBaseChange2 := by
  intro F E ι _ _ _ _ _ _ x
  by_cases hx : x = 0
  · subst hx
    have h0 : (algebraMap F E ∘ (0 : ι → F)) = 0 := by
      funext i
      simp
    rw [h0, logHeight_zero, logHeight_zero, mul_zero]
  obtain ⟨⟨b, hb⟩, hbx⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) x
  choose y hy using hbx
  set c : F := algebraMap (𝓞 F) F b with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)
  have hcx : c • x = fun i => ((y i : 𝓞 F) : F) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hc, ← Algebra.smul_def]
    exact (hy i).symm
  have hy0 : y ≠ 0 := by
    intro h
    apply hx
    funext i
    have := congrFun hcx i
    simp only [h, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
    simpa [hc0] using this
  have hxE : algebraMap F E ∘ (c • x) = algebraMap F E c • (algebraMap F E ∘ x) := by
    funext i
    simp
  have hENonneg : algebraMap F E c ≠ 0 := by simpa using hc0
  have key : mulHeight (algebraMap F E ∘ (c • x)) = mulHeight (c • x) ^ finrank F E := by
    have hZero : (c • x) ≠ 0 := by
      intro h
      exact hx (by simpa [hc0] using h)
    have hMapNe7 : algebraMap F E ∘ (c • x) ≠ 0 := by
      intro h
      apply hZero
      funext i
      have := congrFun h i
      simpa using this
    rw [NumberField.mulHeight_eq hMapNe7, NumberField.mulHeight_eq hZero, mul_pow]
    congr 1
    · exact height_base_change.infinite_height_base_change (E := E) (c • x)
    · rw [hcx]
      exact height_base_change.finite_height_base_change (E := E) y hy0
  rw [hxE, mulHeight_smul_eq_mulHeight _ hENonneg, mulHeight_smul_eq_mulHeight _ hc0] at key
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, key, Real.log_pow]

end ArithmeticCore.MilnorWood2.ArithmeticModel
