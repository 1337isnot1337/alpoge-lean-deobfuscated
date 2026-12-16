/- Reading edition
Relates digit coordinates of the even embedding to supports and adaptedness, then computes
limiting Gram pairings and squared norms of growth sums built from level functions over
subspace lifts.
-/

module

public import P.PrimeCoordinates.D.DigitReductionAndAdaptedBasesPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace NatPrimes

theorem rho_inv_coord (g : LinearGroup p j) (i : ℕ) :
    rename2 (rho2 _ evenEmbedding g)⁻¹ (evenLinearForm (survives g i)) = coord2 (p ^ (j + 1)) (evenEmbedding i) := by
  have h := Locality.rename_rename_inv (rho2 (p ^ (j + 1)) evenEmbedding g)⁻¹ (evenLinearForm (basisVector i : LevelVector p j))
  rw [inv_inv, rho_apply_linear_form evenEmbedding two_le_prime_pow_succ] at h
  exact h.trans (linear_form_single_one evenEmbedding i)

theorem nondegenerate_lifted_coord (g : LinearGroup p j) (i : ℕ) : Uniform2 (evenLinearForm (survives g i)) := MixedLift.generator_form_nondegenerate g i

theorem adapted_of_fixed_coord {g : LinearGroup p j} {i : ℕ} {y : W.M.F} (hy : Invariant2 (evenLinearForm (survives g i)) y) :
    (coordinateExpansion evenEmbedding g i).On2 y := by
  have h := hy.smul (rho2 (p ^ (j + 1)) evenEmbedding g)⁻¹
  rw [rho_inv_coord] at h
  exact h.supported_on_of_depends_on (I := {digitIndex (p ^ (j + 1)) (evenEmbedding i)}) fun x y e => by
    simp only [coord2]; rw [e _ (by simp)]

theorem mem_image_coord_iff {q i : ℕ} {s : Finset ℕ} :
    digitIndex q (evenEmbedding i) ∈ s.image (fun l => digitIndex q (evenEmbedding l)) ↔ i ∈ s := by
  simp only [Finset.mem_image]
  refine ⟨fun ⟨l, hl, e⟩ => ?_, fun h => ⟨i, h, rfl⟩⟩
  rwa [← evenEmbedding.injective (congrArg Prod.snd e : evenEmbedding l = evenEmbedding i)]

theorem mem_initialCoordSet_iff {q n i : ℕ} : digitIndex q (evenEmbedding i) ∈ initialCoordSet q evenEmbedding n ↔ i < n := by
  rw [initialCoordSet, mem_image_coord_iff, Finset.mem_range]

theorem supportedOn_initial_of_adapted {g : LinearGroup p j} {i n : ℕ} (hg : finitaryLinearGroup.Support2 g n) (hi : i < n) {y : W.M.F}
    (hy : (coordinateExpansion evenEmbedding g i).On2 y) : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding n) y := by
  have h := (SupportedOn.mono hy (Finset.singleton_subset_iff.2 (mem_initialCoordSet_iff.2 hi))).renaming
    (rho_renaming_of_supportedOn evenEmbedding two_le_prime_pow_succ hg)
  simpa only [coordinateExpansion, smul_inv_smul] using h

theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) :=
  Locality.restrict_dependsOn I

variable [W.IsDense]

private theorem apply_digitIndex_eq_of_coord_eq {q l : ℕ} (hq : 2 ≤ q) {ω ω' : SampleDomain} (h : coord2 q l ω = coord2 q l ω') :
    ω (digitIndex q l) = ω' (digitIndex q l) := by
  have hs : SizedIndex.size (digitIndex q l) = q := by simp [digitIndex, SizedIndex.size]; omega
  have := congrArg ZMod.val h
  simp only [coord2] at this
  rw [ZMod.val_cast_of_lt ((ω _).2.trans_eq hs), ZMod.val_cast_of_lt ((ω' _).2.trans_eq hs)] at this
  exact Fin.ext this

theorem isAdapted_of_fixed_other_indices {g : LinearGroup p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i)
    {y : W.M.F} (hy : Invariant2 (fun ω α => evenLinearForm (survives g (ι α)) ω) y) : (coordinateExpansion evenEmbedding g i).IsAdapted W y := by
  classical
  refine ((hy.smul (rho2 (p ^ (j + 1)) evenEmbedding g)⁻¹).supported_on_of_depends_on
    (I := Finset.univ.image fun α => digitIndex (p ^ (j + 1)) (evenEmbedding (ι α)))
    fun x x' e => funext fun α => ?_).agreeOff
    (Finset.disjoint_singleton_left.2 ?_)
  · show rename2 _ (evenLinearForm (survives g (ι α))) x = rename2 _ (evenLinearForm (survives g (ι α))) x'
    rw [rho_inv_coord]; simp only [coord2]; rw [e _ (by simp)]
  · simp only [Finset.mem_image, not_exists, not_and]
    exact fun α _ e => hι α (evenEmbedding.injective (congrArg Prod.snd e))

theorem isAdapted_of_fixed_ne_index {g : LinearGroup p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : Invariant2 (evenLinearForm (survives g l)) y) :
    (coordinateExpansion evenEmbedding g i).IsAdapted W y :=
  isAdapted_of_fixed_other_indices (σ := Unit) (fun _ => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem isAdapted_of_fixed_initial {g : LinearGroup p j} {i : ℕ} (hg : ∀ l < i, survives g l = basisVector l) {y : W.M.F}
    (hy : Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding i)) y) : (coordinateExpansion evenEmbedding g i).IsAdapted W y := by
  refine isAdapted_of_fixed_other_indices (σ := Fin i) Fin.val (fun α => α.2.ne)
    (hy.mono fun x x' e => funext fun ⟨n, hn⟩ => ?_)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  have hl := Finset.mem_range.1 hl
  have := congrFun e ⟨l, hl⟩
  simp only [hg l hl, linear_form_single_one evenEmbedding l] at this
  exact apply_digitIndex_eq_of_coord_eq two_le_prime_pow_succ this

theorem isAdapted_of_disjoint_support {g : LinearGroup p j} {i n : ℕ} (hg : finitaryLinearGroup.Support2 g n) (hi : i < n) {I : Finset CoordSlot}
    (hI : Disjoint (initialCoordSet (p ^ (j + 1)) evenEmbedding n) I) {y : W.M.F} (hy : SupportedOn I y) :
    (coordinateExpansion evenEmbedding g i).IsAdapted W y := by
  have e : (rho2 (p ^ (j + 1)) evenEmbedding g)⁻¹ • y = y := hy _ _ (rho_renaming_of_supportedOn evenEmbedding two_le_prime_pow_succ hg).inv2 hI.symm
  show StepsDisjointGenerated W {digitIndex _ _} ((rho2 _ evenEmbedding g)⁻¹ • y)
  rw [e]
  exact hy.agreeOff (Finset.disjoint_singleton_left.2 (Finset.disjoint_left.1 hI (mem_initialCoordSet_iff.2 hi)))

theorem gram_box_add_left_eq_of_adapted {B : SignedDigitExpansion} {x y u : W.M.F} (hN : InFixedPolar x) (hx : B.On2 x) (hy : B.IsAdapted W y)
    (hu : B.IsAdapted W u) : pairing2 (x ⊞₂ y) u = pairing2 y u := by
  have hK : IsBoxCone (Set.range fun c : ℝ≥0 => c • x) := ⟨⟨0, MetricCone.zero_smul2 x⟩,
    by rintro c _ ⟨c', rfl⟩; exact ⟨c * c', mul_smul c c' x⟩,
    by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_box_smul_same a b x).symm⟩⟩
  have := (subcone_adapted_product_formulas hK (fun z ⟨c, e⟩ => e ▸ ⟨fun q hq => by
      rw [inner_smul_left2]; exact mul_nonpos_of_nonneg_of_nonpos c.2 (hN q hq),
      (on_closed_subcone B).1.smul c x hx⟩)
    ⟨1, one_smul _ x⟩ ⟨0, MetricCone.zero_smul2 x⟩ hy hu).2.1
  rwa [zero_box, inner_zero_right2, zero_add] at this

theorem exists_flat_coordinate_representation (g : LinearGroup p j) (s : Finset ℕ) {x : ℕ → W.M.F}
    (hx : ∀ l, InFixedPolar (x l) ∧ Invariant2 (evenLinearForm (survives g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 := by
  obtain ⟨𝒦, hCone5, hx', -⟩ := exists_flatSubcone_of_indep (σ := s) (Z := fun α => evenLinearForm (survives g α))
    (nondegenerate_family_iff.1 (nondegenerate_generator_family g (Function.Embedding.subtype _))).2 (x := fun α => x α) fun α => hx α
  exact ⟨𝒦, hCone5, fun l hl => hx' ⟨l, hl⟩⟩

theorem finsetBoxSum_erase_index (g : LinearGroup p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, InFixedPolar (x l) ∧ Invariant2 (evenLinearForm (survives g l)) (x l)) : coneSum s x = x i ⊞₂ coneSum (s.erase i) x := by
  classical
  obtain ⟨𝒦, hCone5, hK⟩ := exists_flat_coordinate_representation g s hx
  conv_lhs => rw [← Finset.insert_erase hi]
  exact finset_box_sum_insert_of_flat hCone5 (by simp) fun l hl => hK l (by rwa [Finset.insert_erase hi] at hl)

omit [W.IsDense] in
theorem finsetBoxSum_congr {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) :
    coneSum s x = coneSum s y := MixedLift.finsetBoxSum_congr e

theorem functionalElement_supported_disjoint {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G)
    {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) {n : ℕ} (hn : vanishesBelow p n φ) :
    ∃ I, Disjoint (initialCoordSet (p ^ (j + 1)) evenEmbedding n) I ∧ SupportedOn I (functionalElement D η l G φ) := by
  obtain ⟨g, i, t, hi, ht, -⟩ := MixedLift.exists_sparse_kernel_basis (j := j) hφ
  refine ⟨t.image fun i => digitIndex (p ^ (j + 1)) (evenEmbedding i), Finset.disjoint_left.2 fun x hx hx' => ?_,
    (liftFunctional_polar_supported h hG hφ).2 t fun m hm => not_not.1 fun hNotMem => hm ((ht m).2 hNotMem)⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  exact (ht a).1 (mem_image_coord_iff.1 hx') (hn a (Finset.mem_range.1 ha))

variable {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G)

include h hG

theorem up_symmetric : EquivariantPolarFamily (G.up (j + 1)) := (Good.up_properties h hG (Nat.le_succ j)).1

theorem up_polar_fixed {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    InFixedPolar (G.up (j + 1) (evenLinearForm a)) ∧ Invariant2 (evenLinearForm a) (G.up (j + 1) (evenLinearForm a)) :=
  ⟨(up_symmetric h hG).outputNode _ (nondegenerate_of_nonzero_reduction ha),
    fun g hg => ((up_symmetric h hG).eqv g _ (nondegenerate_of_nonzero_reduction ha)).trans (by rw [hg])⟩

theorem lift_polar_fixed {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : InFixedPolar (prependDigit G (evenLinearForm a)) ∧ Invariant2 (evenLinearForm a) (prependDigit G (evenLinearForm a)) :=
  have d := MixedLift.tail_relation_prependDigit h hG (nondegenerate_of_nonzero_reduction ha); ⟨d.outputNode, d.fix⟩

theorem correction_polar_fixed {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    InFixedPolar (tailComplementSum D η l j (evenLinearForm a)) ∧ Invariant2 (evenLinearForm a) (tailComplementSum D η l j (evenLinearForm a)) :=
  MixedLift.tail_inFixedPolar_and_fixed h hG (nondegenerate_of_nonzero_reduction ha)

theorem norm_up_sq {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : norm2 (G.up (j + 1) (evenLinearForm a)) ^ 2 = j * dyadicScale η :=
  Good.norm_sq_eq_weighted_step_sum h hG ((nondegenerate_of_nonzero_reduction ha).comp (balanced_reduce (Nat.le_succ j)))

theorem isAdapted_erase_sum (g : LinearGroup p j) (i : ℕ) (s : Finset ℕ) : (coordinateExpansion evenEmbedding g i).IsAdapted W (ExpansionWitness G g (s.erase i)) :=
  (SignedDigitExpansion.isCone_and_isClosed_adapted _).1.coneSum fun l hl =>
    isAdapted_of_fixed_ne_index (Finset.ne_of_mem_erase hl) (up_polar_fixed h hG (reduce_basis_image_ne_zero g l)).2

theorem hasOppositePairs_eventually_split (g : LinearGroup p j) (i : ℕ) : ∀ᶠ n in atTop,
    truncatedSum G n = G.up (j + 1) (evenLinearForm (survives g i)) ⊞₂ ExpansionWitness G g ((Finset.range n).erase i) := by
  filter_upwards [eventually_fixed_and_eq_generatorSum h hG g, Filter.eventually_gt_atTop i] with n hn hi
  rw [hn.2, ExpansionWitness, ExpansionWitness, finsetBoxSum_erase_index g (Finset.mem_range.2 hi) fun l => up_polar_fixed h hG (reduce_basis_image_ne_zero g l)]

theorem spanLiftSum_eventually_split (g : LinearGroup p j) (i : ℕ) :
    ∀ᶠ n in atTop, subspaceLiftSum G (Submodule.span (ZMod p) {reduceCoeffs (survives g i)}) n =
      prependDigit G (evenLinearForm (survives g i)) ⊞₂ ExpansionWitness G g ((Finset.range n).erase i) := by
  classical
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g, Filter.eventually_gt_atTop i] with n hn hi
  have hi' := Finset.mem_range.2 hi
  rw [submodule_value_eq_generator_sum h hG (g := g) (s := {i}) ⟨hn, Finset.singleton_subset_iff.2 hi', by simp⟩, mixedLiftSum,
    finsetBoxSum_erase_index g hi' fun l => by
      split_ifs
      exacts [lift_polar_fixed h hG (reduce_basis_image_ne_zero g l), up_polar_fixed h hG (reduce_basis_image_ne_zero g l)], ExpansionWitness]
  simp only [Finset.mem_singleton, ite_true]
  exact congrArg _ (finsetBoxSum_congr fun l hl => by simp [Finset.ne_of_mem_erase hl])

theorem gram_spanLiftSum_eventually_eq {g : LinearGroup p j} {i : ℕ} {u : W.M.F} (hu : (coordinateExpansion evenEmbedding g i).IsAdapted W u) : ∀ᶠ n in atTop,
    pairing2 (subspaceLiftSum G (Submodule.span (ZMod p) {reduceCoeffs (survives g i)}) n) u = pairing2 (truncatedSum G n) u ∧
    pairing2 (ExpansionWitness G g ((Finset.range n).erase i)) u = pairing2 (truncatedSum G n) u := by
  filter_upwards [hasOppositePairs_eventually_split h hG g i, spanLiftSum_eventually_split h hG g i] with n hV hz
  have hr := isAdapted_erase_sum h hG g i (Finset.range n)
  have hG' := up_polar_fixed h hG (reduce_basis_image_ne_zero g i)
  have hf := lift_polar_fixed h hG (reduce_basis_image_ne_zero g i)
  rw [hz, hV, gram_box_add_left_eq_of_adapted hG'.1 (adapted_of_fixed_coord hG'.2) hr hu, gram_box_add_left_eq_of_adapted hf.1 (adapted_of_fixed_coord hf.2) hr hu]
  exact ⟨rfl, rfl⟩

theorem gram_hasOppositePairs_eventually {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) {x : LevelFunction W (j + 1)} (hx : Eqv x) (hle : Le x (partitionValue W))
    (hip : ∀ L, Uniform2 L → pairing2 (x L) (G.up (j + 1) L) = j * dyadicScale η) :
    ∀ᶠ n in atTop, pairing2 (truncatedSum G n) (x (evenLinearForm a)) = j * dyadicScale η := by
  obtain ⟨g, rfl⟩ := exists_first_basis_image ha
  have hU := eventualEquality_single_weight h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip)
  filter_upwards [hU, eventually_gram_weightedSum h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem gram_lift_eventually {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    ∀ᶠ n in atTop, pairing2 (truncatedSum G n) (prependDigit G (evenLinearForm a)) = j * dyadicScale η :=
  gram_hasOppositePairs_eventually h hG ha (Good.prepend_digit_symmetric h hG).eqv (Good.prepend_digit_le_partition h hG) fun _ hL => (Good.prepend_up_gram_and_nonpositive h hG hL).1

theorem gram_partitionElement_eventually {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    ∀ᶠ n in atTop, pairing2 (truncatedSum G n) (partitionValue W (evenLinearForm a)) = j * dyadicScale η :=
  gram_hasOppositePairs_eventually h hG ha partitionElement_equivariant partition_element_le_self (Good.up_properties h hG (Nat.le_succ j)).2.2.2.2.1

theorem gram_up_eventually {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    ∀ᶠ n in atTop, pairing2 (truncatedSum G n) (G.up (j + 1) (evenLinearForm a)) = j * dyadicScale η := by
  filter_upwards [Filter.eventually_ge_atTop (a.support.sup id + 1)] with n hn
  rw [← submoduleValue_bot h hG (d := n)]
  exact gram_submoduleValue_up h hG bot_le ha fun l hl =>
    Finset.mem_range.2 (by have := Finset.le_sup (f := id) hl; simp at this; omega)

theorem gram_hasOppositePairs_self (n : ℕ) : pairing2 (truncatedSum G n) (truncatedSum G n) = n * (j * dyadicScale η) := by
  have := (submoduleValue_gram_and_sup_inf h hG (baseSubmodule := ⊥) (otherSubmodule := ⊥) (d := n) bot_le bot_le).1
  rwa [submoduleValue_bot h hG, inf_idem, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem gram_subspaceLiftSum {baseSubmodule : Submodule (ZMod p) (CoordSpace p)} {n : ℕ} (hB : baseSubmodule ≤ firstCoordsSubmodule p n) :
    pairing2 (truncatedSum G n) (subspaceLiftSum G baseSubmodule n) = n * (j * dyadicScale η) := by
  have := (submoduleValue_gram_and_sup_inf h hG (baseSubmodule := ⊥) (otherSubmodule := baseSubmodule) bot_le hB).1
  rwa [submoduleValue_bot h hG, bot_inf_eq, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem norm_sq_spanLiftSum {d : CoordSpace p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ firstCoordsSubmodule p n) :
    norm2 (subspaceLiftSum G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * dyadicScale η) + Real.log p := by
  have e := (submoduleValue_gram_and_sup_inf h hG hB hB).1
  rw [inf_idem, finrank_span_singleton hd, Nat.cast_one, one_mul] at e
  rw [← e, inner_self]

theorem isAdmissibleExtension_span (d : CoordSpace p) : IsAdmissibleExtension (truncatedSum G) (subspaceLiftSum G (Submodule.span (ZMod p) {d})) := by
  refine admissibleExtension_base h hG (d₀ := d.support.sup id + 1)
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((Finsupp.mem_supported _ _).2 fun l hl => ?_))
  simpa [Nat.lt_succ_iff] using Finset.le_sup (f := id) hl

end NatPrimes

end AuxiliaryTheory.PrimeCoordinates
