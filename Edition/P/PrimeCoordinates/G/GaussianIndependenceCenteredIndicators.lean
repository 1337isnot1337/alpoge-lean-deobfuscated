/- Reading edition
Uses Gaussian second moments and disjoint renamings to show that adapted filtration steps
are independent. It defines centered indicators and computes their Gram pairings as
covariances, deriving orthogonality and fixed-polar properties.
-/

module

public import P.PrimeCoordinates.B.BoxSumGrowthAndDegreeBounds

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

private theorem integral_sq_gaussian_eq_one : ∫ t, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa [variance_eq_integral measurable_id'.aemeasurable] using
    variance_fun_id_gaussianReal (μ := 0) (v := 1)

private theorem integral_sq_gaussian_linear_combination (α β : ℝ) : ∫ z, (α * z.1 + β * z.2) ^ 2 ∂γ₂ = α ^ 2 + β ^ 2 := by
  have hIntSq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hIntId : Integrable (fun t : ℝ => t) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have c : Integrable (fun _ : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  have e : (fun z : ℝ × ℝ => (α * z.1 + β * z.2) ^ 2) = fun z =>
      α ^ 2 * (z.1 ^ 2 * 1) + (2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) := by
    funext z; ring
  have j : Integrable (fun z : ℝ × ℝ => 2 * α * β * (z.1 * z.2) + β ^ 2 * (1 * z.2 ^ 2)) γ₂ :=
    ((hIntId.mul_prod hIntId).const_mul _).add ((c.mul_prod hIntSq).const_mul _)
  rw [e, integral_add ((hIntSq.mul_prod c).const_mul _) j,
    integral_add ((hIntId.mul_prod hIntId).const_mul _) ((c.mul_prod hIntSq).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul (fun t : ℝ => t ^ 2) (fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (fun t : ℝ => t) (fun t : ℝ => t),
    integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t ^ 2), integral_sq_gaussian_eq_one,
    integral_id_gaussianReal]
  simp

theorem val_inf_eq_mul_of_gram_zero (h : ∀ a b, val (x.step a ⊓ y.step b) = gaussianQuadrant p q r a b)
    (h0 : pairing2 x y = 0) (a b : ℝ) :
    val (x.step a ⊓ y.step b) = val (x.step a) * val (y.step b) := by
  set T : ℝ × ℝ → ℝ × ℝ := fun z => (p * z.1, q * z.1 + r * z.2)
  have : IsProbabilityMeasure (γ₂.map T) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hm : ∀ s, MeasurableSet s → (γ₂.map T).real s = γ₂.real (T ⁻¹' s) := fun s hs => by
    rw [Measure.real, Measure.real, Measure.map_apply (by fun_prop) hs]
  have hl : Filtration2.jointMeasure x y = γ₂.map T := Filtration2.jointMeasure_unique x y fun a b => by
    rw [h, gaussianQuadrant, hm _ (measurableSet_Ici.prod measurableSet_Ici)]; rfl
  have hpq : p * q = 0 := by
    have e1 : norm2 x ^ 2 = p ^ 2 := by
      rw [Filtration2.norm_sq_eq_integral_sq, ← Filtration2.map_fst_jointMeasure x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      simpa [T] using integral_sq_gaussian_linear_combination p 0
    have e2 : norm2 y ^ 2 = q ^ 2 + r ^ 2 := by
      rw [Filtration2.norm_sq_eq_integral_sq, ← Filtration2.map_snd_jointMeasure x y, hl, Measure.map_map (by fun_prop) (by fun_prop),
        integral_map (by fun_prop) (by fun_prop)]
      exact integral_sq_gaussian_linear_combination q r
    have hDistSq : dist x y ^ 2 = (p - q) ^ 2 + r ^ 2 := by
      rw [Filtration2.dist_sq_eq_integral_shiftOverlap, hl, integral_map (by fun_prop) (by fun_prop)]
      convert integral_sq_gaussian_linear_combination (p - q) (-r) using 2
      · funext z; simp only [T]; ring
      · ring
    have := h0; rw [pairing2, e1, e2, hDistSq] at this; linarith
  rw [← Filtration2.jointMeasure_Ici_prod_univ x y a, ← Filtration2.jointMeasure_univ_prod_Ici x y b, ← Filtration2.jointMeasure_Ici_prod_Ici, hl,
    hm _ (measurableSet_Ici.prod measurableSet_Ici),
    hm _ (measurableSet_Ici.prod MeasurableSet.univ),
    hm _ (MeasurableSet.univ.prod measurableSet_Ici)]
  rcases mul_eq_zero.1 hpq with rfl | rfl
  · by_cases ha : a ≤ 0 <;> simp [T, Set.preimage, ha]
  · have e : ∀ (s t : Set ℝ),
        T ⁻¹' (s ×ˢ t) = ((fun u => p * u) ⁻¹' s) ×ˢ ((fun u => r * u) ⁻¹' t) :=
      fun s t => by ext z; simp [T]
    simp only [e, Set.preimage_univ, Measure.real, Measure.prod_prod, measure_univ,
      ENNReal.toReal_mul, mul_one, one_mul]

end Normal

private theorem renaming_maps_agreeOn_agreeOff {g : RenamingGroup} {I I' : Finset CoordSlot} (h : isInvolutiveSwap g I I') :
    (agreeOn I).move g.1 = agreeOn I' ∧ (agreeOff I).move g.1 = agreeOff I' := by
  obtain ⟨τ, hg, hinv, hTauProp, -⟩ := h
  have key : ∀ n, n ∈ I ↔ permuteIndex τ n ∈ I' := fun n => by
    rw [← hTauProp, Finset.mem_image]
    refine ⟨fun hn => ⟨n, hn, rfl⟩, fun ⟨m, hm, e⟩ => ?_⟩
    have := congrArg (permuteIndex τ) e
    rw [hinv, hinv] at this
    exact this ▸ hm
  have hAgreeOnIff : ∀ {J : Finset CoordSlot} {ω ω' : SampleDomain}, agreeOn J ω ω' ↔ ∀ n ∈ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  have hAgreeOffIff : ∀ {J : Finset CoordSlot} {ω ω' : SampleDomain}, agreeOff J ω ω' ↔ ∀ n ∉ J, ω n = ω' n := fun {_ _ _} =>
    ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩
  refine ⟨?_, ?_⟩ <;> ext a b
  · change agreeOn I (g.1.symm a) (g.1.symm b) ↔ agreeOn I' a b
    rw [hAgreeOnIff, hAgreeOnIff, hg]
    simp only [Locality.permute_sample_symm_apply]
    exact ⟨fun H m hm => hinv m ▸ H (permuteIndex τ m) ((key _).2 (by rwa [hinv])),
      fun H n hn => H _ ((key n).1 hn)⟩
  · change agreeOff I (g.1.symm a) (g.1.symm b) ↔ agreeOff I' a b
    rw [hAgreeOffIff, hAgreeOffIff, hg]
    simp only [Locality.permute_sample_symm_apply]
    exact ⟨fun H m hm =>
      hinv m ▸ H (permuteIndex τ m) fun h => hm (by simpa [hinv] using (key _).1 h),
      fun H n hn => H _ fun h => hn ((key n).2 h)⟩

theorem dim_inf_eq_mul_of_disjoint {I I' : Finset CoordSlot} {x x' : PartitionPath CoordSlot} (h : x.AdaptedTo I) (h' : x'.AdaptedTo I')
    (hd : Disjoint I I') (a b : ℝ) :
    size2 ((W.F x).step a ⊓ (W.F x').step b) = size2 ((W.F x).step a) * size2 ((W.F x').step b) := by
  obtain ⟨p, q, r, hn⟩ := W.normal x x' ⟨I, h⟩ ⟨I', h'⟩
  exact val_inf_eq_mul_of_gram_zero (L := W.M.Sub Unit) hn (W.inner_embed_of_disjoint h h' hd) a b

theorem exists_disjoint_renamings {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (h : x.AdaptedTo I) :
    ∃ (g : ℕ → RenamingGroup) (J : ℕ → Finset CoordSlot), Pairwise (fun i j => Disjoint (J i) (J j)) ∧
      ∀ i, (x.move (g i).1).AdaptedTo (J i) := by
  obtain ⟨σ, J, hc, -⟩ := exists_disjoint_support_swaps (Finset.disjoint_empty_left I) ∅
  exact ⟨σ, J, hc.hDisjoint7, fun i =>
    h.move (renaming_maps_agreeOn_agreeOff (hc.swap_action i)).1 (renaming_maps_agreeOn_agreeOff (hc.swap_action i)).2⟩

theorem disjoint_biUnion_range {J : ℕ → Finset CoordSlot} (h : Pairwise fun i j => Disjoint (J i) (J j))
    (N : ℕ) : Disjoint ((Finset.range N).biUnion J) (J N) :=
  (Finset.disjoint_biUnion_left _ _ _).2 fun _ hi => h (Finset.mem_range.mp hi).ne

theorem inFixedPolar_of_adapted {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : InFixedPolar (W.F x) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, J, hIndexJ, hgx⟩ := exists_disjoint_renamings hI
  have hEquivariant : ∀ i, g i • W.F x = W.F (PartitionPath.move (g i : Equiv.Perm SampleDomain) x) :=
    fun i => W.actOn_embed (g i) ⟨I, hI⟩
  have hsum : ∀ n, ∃ y : PartitionPath CoordSlot, y.AdaptedTo ((Finset.range n).biUnion J) ∧
      PrimeCoordinates.boxSum (fun i => g i • W.F x) n = W.F y := by
    intro n; induction n with
    | zero => exact ⟨PartitionPath.zeroPath, PartitionPath.topPath_adapted, by rw [W.embed_base_eq_zero]; rfl⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      refine ⟨y.add (PartitionPath.move (g n : Equiv.Perm SampleDomain) x), ?_, ?_⟩
      · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
        exact hy.add (hgx n) (disjoint_biUnion_range hIndexJ n)
      · rw [W.add _ _ _ _ hy (hgx n) (disjoint_biUnion_range hIndexJ n), ← hy', ← hEquivariant]; rfl
  refine in_fixed_polar_of_orthogonal_orbit g fun N => ?_
  obtain ⟨y, hy, hy'⟩ := hsum N
  rw [hy', hEquivariant]
  exact W.inner_embed_of_disjoint hy (hgx N) (disjoint_biUnion_range hIndexJ N)

theorem gram_eq_zero_of_disjointGenerated {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (h : x.AdaptedTo I) {y : W.M.F}
    (hy : StepsDisjointGenerated W I y) : pairing2 (W.F x) y = 0 := by
  refine gram_zero_of_steps_disjoint_generated (inFixedPolar_of_adapted ⟨I, h⟩) (supported_on_of_adapted h) ?_ hy
  rintro U ⟨I', hd, x', b, -, hx', rfl⟩
  rw [gram_indicator_of_dim_inf_mul fun a => by rw [inf_comm, mul_comm]; exact dim_inf_eq_mul_of_disjoint h hx' hd a b,
    (W.degree_norm_embed ⟨I, h⟩).1, mul_zero]

def centeredIndicator (U : W.M.Sub Unit) : W.M.F := (Filtration2.indicator2 U).translate2 (-size2 U)

private theorem gram_indicator_centered_eq_cov (U V : W.M.Sub Unit) :
    pairing2 (Filtration2.indicator2 U) (centeredIndicator V) = size2 (U ⊓ V) - size2 U * size2 V := by
  rw [centeredIndicator, Filtration2.inner_translate_right, Filtration2.inner_indicator_indicator, Filtration2.degree_indicator]
  change val (U ⊓ V) + -size2 V * val U = val (U ⊓ V) - val U * size2 V; ring

theorem smul_centeredIndicator (g : RenamingGroup) (U : W.M.Sub Unit) : g • centeredIndicator U = centeredIndicator ((W.act.hom g).app Unit U) :=
  Filtration2.ext <| funext fun a => by
    simp only [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_step, centeredIndicator, Filtration2.step_translate, Filtration2.step_indicator,
      W.hActDim g Unit U]
    split_ifs <;> first | rfl | exact SubmoduleModel.Hom.app_top _ | exact SubmoduleModel.Hom.app_bot _

theorem pairing_centeredIndicator (U : W.M.Sub Unit) (S : W.M.Sub ι) :
    degree5 (centeredIndicator U) S = size2 (M := W.M) (S ⊓ U.pow ι) - size2 S * size2 U := by
  rw [centeredIndicator, degree_translate_indicator]; ring

theorem gram_centeredIndicator (U : W.M.Sub Unit) (y : W.M.F) :
    pairing2 (centeredIndicator U) y = pairing2 (Filtration2.indicator2 U) y - size2 U * y.mean2 := by
  rw [centeredIndicator, Filtration2.inner_translate_left]; ring

theorem gram_centeredIndicator_eq_zero {U V : W.M.Sub Unit} (h : size2 (U ⊓ V) = size2 U * size2 V) :
    pairing2 (centeredIndicator U) (centeredIndicator V) = 0 := by
  rw [gram_centeredIndicator, gram_indicator_centered_eq_cov, h, centeredIndicator, Filtration2.degree_translate, Filtration2.degree_indicator,
    show AuxiliaryTheory.mass2 (W.M.Sub Unit) = 1 from W.mass]
  change size2 U * size2 V - size2 U * size2 V - size2 U * (size2 V + -size2 V * 1) = 0
  ring

theorem supportedOn_centeredIndicator {I : Finset CoordSlot} {y : W.M.F} (h : SupportedOn I y) (a : ℝ) :
    SupportedOn I (centeredIndicator (y.step a)) := by
  intro g I' hg hd
  rw [smul_centeredIndicator, ← smul_step, h g I' hg hd]

theorem gram_centeredIndicator_add {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (h : x.AdaptedTo I) (a : ℝ) {y z : W.M.F}
    (hy : StepsDisjointGenerated W I y) (hz : StepsDisjointGenerated W I z) :
    pairing2 (centeredIndicator ((W.F x).step a)) (y ⊞₂ z) =
      pairing2 (centeredIndicator ((W.F x).step a)) y + pairing2 (centeredIndicator ((W.F x).step a)) z := by
  have hF : pairing2 (W.F x) (y ⊞₂ z) = pairing2 (W.F x) y + pairing2 (W.F x) z := by
    rw [gram_eq_zero_of_disjointGenerated h ((steps_disjoint_generated_closed_cone I).1.box y hy z hz), gram_eq_zero_of_disjointGenerated h hy, gram_eq_zero_of_disjointGenerated h hz, add_zero]
  rw [gram_centeredIndicator, gram_centeredIndicator, gram_centeredIndicator, Filtration2.degree_box, Filtration2.inner_step_add_of_inner_add hF a]; ring

variable [W.IsDense]

theorem inFixedPolar_centeredIndicator {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (h : x.AdaptedTo I) (a : ℝ) :
    InFixedPolar (centeredIndicator ((W.F x).step a)) := by
  obtain ⟨g, J, hIndexJ, hgx⟩ := exists_disjoint_renamings h
  have hz : ∀ i, g i • centeredIndicator ((W.F x).step a) = centeredIndicator ((W.F (PartitionPath.move (g i) x)).step a) :=
    fun i => by rw [smul_centeredIndicator, W.act_filtration_step (g i) x a ⟨I, h⟩]
  have off : ∀ {N i}, i ≠ N → StepsDisjointGenerated W (J N) (g i • centeredIndicator ((W.F x).step a)) := fun hi => by
    rw [hz]
    exact SupportedOn.agreeOff (supportedOn_centeredIndicator (supported_of_adapted_path (hgx _)) a) (hIndexJ hi.symm)
  refine in_fixed_polar_of_orthogonal_orbit g fun N => ?_
  rw [inner_comm, hz N]
  suffices ∀ n ≤ N, pairing2 (centeredIndicator ((W.F (PartitionPath.move (g N) x)).step a))
      (PrimeCoordinates.boxSum (fun i => g i • centeredIndicator ((W.F x).step a)) n) = 0 from this N le_rfl
  intro n hn
  induction n with
  | zero => exact inner_zero_right2 _
  | succ n ih =>
    rw [PrimeCoordinates.boxSum, gram_centeredIndicator_add (hgx N) a
      (IsBoxCone.boxSum (steps_disjoint_generated_closed_cone _).1 fun i hi => off (by omega))
      (off (by omega)), ih (by omega), hz n,
      gram_centeredIndicator_eq_zero (dim_inf_eq_mul_of_disjoint (hgx N) (hgx n) (hIndexJ (by omega)) a a), add_zero]

theorem dim_inf_eq_mul_of_supported {I : Finset CoordSlot} {U : W.M.Sub Unit} (hU : U ∈ supportedSteps PartitionPath.IsFinitelyAdapted W.F I)
    {S : W.M.Sub ι} (hS : IsDisjointGenerated W I S) : size2 (M := W.M) (S ⊓ U.pow ι) = size2 S * size2 U := by
  obtain ⟨x, a, -, hx, rfl⟩ := hU
  set X := SubmoduleModel.Sub.pow ι ((W.F x).step a)
  set l := size2 ((W.F x).step a)
  have word : ∀ B, SubmoduleModel.Generated (disjointGenerators W I) ι B → size2 (B ⊓ X) = size2 B * l := fun B hB =>
    sub_eq_zero.1 <| (pairing_centeredIndicator _ B).symm.trans <| degree_zero_of_disjoint_generated (inFixedPolar_centeredIndicator hx a)
      (supportedOn_centeredIndicator (supported_of_adapted_path hx) a) (by
        rintro V ⟨I', hd, x', b, -, hx', rfl⟩
        rw [gram_indicator_centered_eq_cov, dim_inf_eq_mul_of_disjoint hx' hx hd.symm b a, sub_self]) hB
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨B, hB, hd⟩ := hS (ε / (1 + |l|)) (by positivity)
  have h1 : |size2 (S ⊓ X) - size2 (B ⊓ X)| ≤ _ :=
    (ValuedLattice.abs_val_sub_le_valDist _ _).trans (ValuedLattice.valDist_inf_le S B X)
  have h2 : |size2 S - size2 B| * |l| ≤ _ :=
    mul_le_mul_of_nonneg_right (ValuedLattice.abs_val_sub_le_valDist S B) (abs_nonneg l)
  have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + |l|)).1 hd
  nlinarith [abs_sub (size2 (S ⊓ X) - size2 (B ⊓ X)) ((size2 S - size2 B) * l), abs_mul (size2 S - size2 B) l,
    congrArg abs (show size2 (S ⊓ X) - size2 S * l = size2 (S ⊓ X) - size2 (B ⊓ X) - (size2 S - size2 B) * l by
      rw [word B hB]; ring)]

theorem gram_eq_zero_of_polar_supported {I : Finset CoordSlot} {x y : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x)
    (hy : StepsDisjointGenerated W I y) : pairing2 x y = 0 := by
  refine gram_zero_of_steps_disjoint_generated hN hx (fun U hU => ?_) hy
  obtain ⟨I', hd, hU⟩ := hU
  rw [gram_indicator_of_dim_inf_mul (fun a => ?_), first_moment_eq_zero_of_fixed_polar hN, mul_zero]
  simpa [SubmoduleModel.Sub.pow_unit, inf_comm, mul_comm] using dim_inf_eq_mul_of_supported hU (SupportedOn.agreeOff hx hd.symm a)

end AuxiliaryTheory.PrimeCoordinates
