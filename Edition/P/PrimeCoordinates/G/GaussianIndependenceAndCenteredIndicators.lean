/- Reading edition
Proves step factorization for Gaussian pairs with pairing2 x y = 0 and InFixedPolar for
adapted paths. Under W.IsDense, centeredIndicator yields relativeDimension factorization
and pairing2 x y = 0 for fixed-polar x supported on I and disjointly generated y.
-/

module

public import P.PrimeCoordinates.D.DisjointSupportAndFixedPolarOrthogonality

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace FiniteRankModel
variable {K : Type} [Field K] {W : EquivariantModel K} {ι : Type} [Fintype ι]

section Normal
variable {L : Type*} [CompleteValuedLattice L] {x y : Filtration2 L} {p q r : ℝ}

private abbrev γ₂ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

private theorem jointMeasure_eq_gaussian_map (h : ∀ a b, val (x.step a ⊓ y.step b) = gaussianQuadrant p q r a b) :
    Filtration2.jointMeasure x y = γ₂.map fun z => (p * z.1, q * z.1 + r * z.2) :=
  Filtration2.jointMeasure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), h]
    rfl

private theorem gram_eq_mul_of_gaussian (h : ∀ a b, val (x.step a ⊓ y.step b) = gaussianQuadrant p q r a b) : pairing2 x y = p * q := by
  have hMemLp : MemLp (fun t : ℝ => t) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have int : Integrable (fun t : ℝ => t) (gaussianReal 0 1) := hMemLp.integrable one_le_two
  have sq : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := 1)
  have e : ∀ z : ℝ × ℝ, p * z.1 * (q * z.1 + r * z.2) = p * q * (z.1 ^ 2 * 1) + p * r * (z.1 * z.2) :=
    fun z => by ring
  rw [Filtration2.inner_eq_integral_mul, jointMeasure_eq_gaussian_map h, integral_map (by fun_prop) (by fun_prop)]
  simp only [e]
  rw [integral_add ((hMemLp.integrable_sq.mul_prod (integrable_const 1)).const_mul _) ((int.mul_prod int).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t), sq]
  simp

theorem val_inf_eq_mul_of_gram_zero (h : ∀ a b, val (x.step a ⊓ y.step b) = gaussianQuadrant p q r a b) (h0 : pairing2 x y = 0)
    (a b : ℝ) : val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  have hx : val (x.step a) = γ₂.real {z | a ≤ p * z.1} := by
    rw [← Filtration2.jointMeasure_Ici_prod_univ x y, jointMeasure_eq_gaussian_map h,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod .univ)]
    congr 1; ext; simp
  have hy : val (y.step b) = γ₂.real {z | b ≤ q * z.1 + r * z.2} := by
    rw [← Filtration2.jointMeasure_univ_prod_Ici x y, jointMeasure_eq_gaussian_map h,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1; ext; simp
  rw [h, hx, hy, gaussianQuadrant]
  rcases mul_eq_zero.1 ((gram_eq_mul_of_gaussian h).symm.trans h0) with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [ha]
  · have e₁ : {z : ℝ × ℝ | a ≤ p * z.1 ∧ b ≤ 0 * z.1 + r * z.2} = {t | a ≤ p * t} ×ˢ {t | b ≤ r * t} := by
      ext; simp
    have e₂ : {z : ℝ × ℝ | a ≤ p * z.1} = {t | a ≤ p * t} ×ˢ Set.univ := by ext; simp
    have e₃ : {z : ℝ × ℝ | b ≤ 0 * z.1 + r * z.2} = Set.univ ×ˢ {t | b ≤ r * t} := by ext; simp
    rw [e₁, e₂, e₃]
    simp only [measureReal_prod_prod, probReal_univ, mul_one, one_mul]
end Normal

theorem dim_inf_eq_mul_of_disjoint {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (h : x.AdaptedTo I) (h' : x'.AdaptedTo I')
    (hd : Disjoint I I') (a b : ℝ) :
    relativeDimension ((W.F x).step a ⊓ (W.F x').step b) = relativeDimension ((W.F x).step a) * relativeDimension ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact val_inf_eq_mul_of_gram_zero hn (W.inner_embed_of_disjoint h h' hd) a b

theorem exists_disjoint_renamings {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (h : x.AdaptedTo I) :
    ∃ (g : ℕ → RenamingGroup) (J : ℕ → Finset CoordSlot), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).AdaptedTo (J i) := by
  choose g _ _ hg using fun c => exists_renaming_realizing_copy c I
  refine ⟨g, fun c => I.image (CoordSlot.copyIndex c), fun i j hij => Finset.disjoint_left.2 fun n hi hj => ?_,
    fun c => hg c x h ▸ h.copyFiltration c⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hi
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hj
  exact hij (CoordSlot.copyIndex_inj e).1.symm

theorem disjoint_biUnion_range {J : ℕ → Finset CoordSlot} (h : Pairwise fun i j => Disjoint (J i) (J j)) (N : ℕ) :
    Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.1 hi).ne

theorem inFixedPolar_of_adapted {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : InFixedPolar (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, hDisjJ, on⟩ := exists_disjoint_renamings hI
  have e : ∀ i, g i • W.F x = W.F (x.move (g i).1) := fun i => W.actOn_embed (g i) ⟨I, hI⟩
  have sum : ∀ N, ∃ y : PartitionPath CoordSlot, y.AdaptedTo ((Finset.range N).biUnion J) ∧
      boxSum (fun i => g i • W.F x) N = W.F y := fun N => by
    induction N with
    | zero => exact ⟨.zeroPath, PartitionPath.supported_zero, W.embed_base_eq_zero.symm⟩
    | succ N ih =>
      obtain ⟨y, hy, hBoxSum⟩ := ih
      refine ⟨y.add (x.move (g N).1), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (on N) (disjoint_biUnion_range hDisjJ N)
      · rw [boxSum, hBoxSum, e, W.add _ _ _ _ hy (on N) (disjoint_biUnion_range hDisjJ N)]
  refine in_fixed_polar_of_orthogonal_orbit g fun N => ?_
  obtain ⟨y, hy, hBoxSum⟩ := sum N
  rw [hBoxSum, e, W.inner_embed_of_disjoint hy (on N) (disjoint_biUnion_range hDisjJ N)]

theorem gram_eq_zero_of_disjointGenerated {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (h : x.AdaptedTo I) {y : W.M.F} (hy : StepsDisjointGenerated W I y) :
    pairing2 (W.F x) y = 0 := by
  refine gram_zero_of_steps_disjoint_generated (inFixedPolar_of_adapted ⟨I, h⟩) (supported_on_of_adapted h) ?_ hy
  rintro _ ⟨I', hd, x', b, -, h', rfl⟩
  rw [gram_indicator_of_dim_inf_mul (dim_inf_eq_mul_of_disjoint h' h hd.symm b), (W.degree_norm_embed ⟨I, h⟩).1, mul_zero]

def centeredIndicator (U : W.M.Sub Unit) : W.M.F := (Filtration2.indicator2 U).translate2 (-relativeDimension U)

theorem smul_centeredIndicator (g : RenamingGroup) (U : W.M.Sub Unit) : g • centeredIndicator U = centeredIndicator ((W.act.hom g).app Unit U) := by
  rw [centeredIndicator, centeredIndicator, W.hActDim, W.smul_eq_actOn, W.actOn_shift]
  exact congrArg (Filtration2.translate2 · _)
    (Filtration2.map_indicator _ (W.hActDim g Unit) ((W.act.hom g).app Unit).map_top' U)

theorem pairing_centeredIndicator (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    degree5 (centeredIndicator U) S = relativeDimension (M := W.M) (S ⊓ U.pow ι) - relativeDimension S * relativeDimension U := by
  rw [centeredIndicator, degree_translate_indicator]; ring

theorem gram_centeredIndicator (U : W.M.Sub Unit) (y : W.M.F) : pairing2 (centeredIndicator U) y = pairing2 (Filtration2.indicator2 U) y - relativeDimension U * y.firstMoment := by
  rw [centeredIndicator, Filtration2.inner_translate_left]; ring

theorem gram_centeredIndicator_eq_zero {U V : W.M.Sub Unit} (h : relativeDimension (U ⊓ V) = relativeDimension U * relativeDimension V) : pairing2 (centeredIndicator U) (centeredIndicator V) = 0 := by
  have m : mass2 (W.M.Sub Unit) = 1 := W.mass
  rw [gram_centeredIndicator, centeredIndicator, Filtration2.inner_translate_right, Filtration2.inner_indicator_indicator, Filtration2.firstMoment_translate, Filtration2.firstMoment_indicator, Filtration2.firstMoment_indicator, m]
  simp only [val_eq_dim, h]
  ring

theorem supportedOn_centeredIndicator {I : Finset CoordSlot} {y : W.M.F} (h : SupportedOn I y) (a : ℝ) : SupportedOn I (centeredIndicator (y.step a)) :=
  fun g J hg hd => by rw [smul_centeredIndicator, ← W.actOn_step, ← W.smul_eq_actOn, h g J hg hd]

theorem gram_centeredIndicator_add {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (h : x.AdaptedTo I) (a : ℝ) {y z : W.M.F}
    (hy : StepsDisjointGenerated W I y) (hz : StepsDisjointGenerated W I z) :
    pairing2 (centeredIndicator ((W.F x).step a)) (y ⊞₂ z) = pairing2 (centeredIndicator ((W.F x).step a)) y + pairing2 (centeredIndicator ((W.F x).step a)) z := by
  have add : pairing2 (W.F x) (y ⊞₂ z) = pairing2 (W.F x) y + pairing2 (W.F x) z := by
    rw [gram_eq_zero_of_disjointGenerated h hy, gram_eq_zero_of_disjointGenerated h hz, gram_eq_zero_of_disjointGenerated h ((steps_disjoint_generated_closed_cone I).1.box y hy z hz), add_zero]
  simp only [gram_centeredIndicator, Filtration2.inner_step_add_of_inner_add add, Filtration2.firstMoment_box]
  ring

variable [W.IsDense]

theorem inFixedPolar_centeredIndicator {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (h : x.AdaptedTo I) (a : ℝ) : InFixedPolar (centeredIndicator ((W.F x).step a)) := by
  obtain ⟨g, J, hDisjJ, on⟩ := exists_disjoint_renamings h
  have e : ∀ i, g i • centeredIndicator ((W.F x).step a) = centeredIndicator ((W.F (x.move (g i).1)).step a) := fun i => by
    rw [smul_centeredIndicator, W.act_filtration_step _ _ _ ⟨I, h⟩]
  refine in_fixed_polar_of_orthogonal_orbit g fun N => ?_
  simp only [e]
  have off : ∀ i < N, StepsDisjointGenerated W (J N) (centeredIndicator ((W.F (x.move (g i).1)).step a)) := fun i hi =>
    (supportedOn_centeredIndicator (supported_on_of_adapted (on i)) a).stepsDisjointGenerated (hDisjJ hi.ne')
  have part : ∀ n ≤ N, pairing2 (centeredIndicator ((W.F (x.move (g N).1)).step a))
      (boxSum (fun i => centeredIndicator ((W.F (x.move (g i).1)).step a)) n) = 0 := fun n hn => by
    induction n with
    | zero => exact inner_zero_right2 _
    | succ n ih =>
      rw [boxSum, gram_centeredIndicator_add (on N) a ((steps_disjoint_generated_closed_cone _).1.boxSum fun i hi => off i (by omega)) (off n hn),
        ih (by omega), gram_centeredIndicator_eq_zero (dim_inf_eq_mul_of_disjoint (on N) (on n) (hDisjJ (by omega)) a a), add_zero]
  rw [inner_comm, part N le_rfl]

theorem dim_inf_eq_mul_of_supported {I : Finset CoordSlot} {U : W.M.Sub Unit} (hU : U ∈ supportedSteps PartitionPath.IsFinitelyAdapted W.F I)
    {S : W.M.Sub ι} (hS : IsDisjointGenerated W I S) : relativeDimension (M := W.M) (S ⊓ U.pow ι) = relativeDimension S * relativeDimension U := by
  obtain ⟨x, a, -, h, rfl⟩ := hU
  set U := (W.F x).step a with hU
  have word : ∀ T : W.M.Sub ι, SubmoduleModel.Generated (disjointGenerators W I) ι T → relativeDimension (M := W.M) (T ⊓ U.pow ι) = relativeDimension T * relativeDimension U := by
    intro T hT
    rw [← sub_eq_zero, ← pairing_centeredIndicator]
    refine degree_zero_of_disjoint_generated (inFixedPolar_centeredIndicator h a) (supportedOn_centeredIndicator (supported_on_of_adapted h) a) ?_ hT
    rintro _ ⟨I', hd, x', b, -, h', rfl⟩
    rw [← degree_eq_gram_indicator, pairing_centeredIndicator, SubmoduleModel.Sub.pow_unit, dim_inf_eq_mul_of_disjoint h' h hd.symm, sub_self]
  have le : relativeDimension U ≤ 1 := (dim_mono le_top).trans_eq W.mass
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨T, hT, hTSpec⟩ := hS (ε / 2) (half_pos hε)
  have h₁ := ValuedLattice.abs_val_inf_sub_le_dist (L := W.M.Sub ι) (U.pow ι) S T
  have h₂ := ValuedLattice.abs_val_sub_le_dist S T
  simp only [val_eq_dim, inf_comm (U.pow ι), word T hT] at h₁ h₂
  have h₃ : |relativeDimension T * relativeDimension U - relativeDimension S * relativeDimension U| ≤ ε / 2 := by
    rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg (dim_nonneg U)]
    nlinarith [abs_nonneg (relativeDimension S - relativeDimension T)]
  linarith [abs_sub_le (relativeDimension (M := W.M) (S ⊓ U.pow ι)) (relativeDimension T * relativeDimension U) (relativeDimension S * relativeDimension U)]

theorem gram_eq_zero_of_polar_supported {I : Finset CoordSlot} {x y : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x) (hy : StepsDisjointGenerated W I y) :
    pairing2 x y = 0 := by
  refine gram_zero_of_steps_disjoint_generated hN hx ?_ hy
  rintro U ⟨I', hd, hU⟩
  rw [gram_indicator_of_dim_inf_mul fun a => ?_, first_moment_eq_zero_of_fixed_polar hN, mul_zero]
  have := dim_inf_eq_mul_of_supported hU (hx.stepsDisjointGenerated hd.symm a)
  rwa [SubmoduleModel.Sub.pow_unit, inf_comm, mul_comm] at this

end AuxiliaryTheory.PrimeCoordinates
