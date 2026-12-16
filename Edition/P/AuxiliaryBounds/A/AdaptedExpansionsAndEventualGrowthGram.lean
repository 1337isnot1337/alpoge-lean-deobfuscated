/- Reading edition
Proves support and adaptedness facts for coordinate expansions of the even embedding and
shows eventual gram identities between growth sums, subspace lift sums and lifted growth
values, giving exact squared norms.
-/

module

public import P.AuxiliaryBounds.C.CoefficientReductionModP

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (isCone_and_isClosed_adapted)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
export _root_.AuxiliaryTheory.PrimeCoordinates.Locality (restrict_dependsOn rename_rename_inv)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SupportedOn
export _root_.AuxiliaryTheory.PrimeCoordinates.SupportedOn (mono)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SupportedOn
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (subcone_adapted_product_formulas partition_element_le_self)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace DenseLattice

theorem rename_inv_rho_even_generator_form (g : LinearGroup p j) (i : ℕ) :
    rename2 (rho2 _ evenEmbedding g)⁻¹ (evenForm (basisImage g i)) = coord2 (p ^ (j + 1)) (evenEmbedding i) := by
  have h := Locality.rename_rename_inv (rho2 (p ^ (j + 1)) evenEmbedding g)⁻¹ (evenForm (basisVector i : PrimePowerCoordSpace p j))
  rw [inv_inv, rho_apply_linear_form evenEmbedding two_le_prime_pow_succ] at h
  exact h.trans (linear_form_single_one evenEmbedding i)

theorem even_generator_form_nondegenerate (g : LinearGroup p j) (i : ℕ) : Uniform2 (evenForm (basisImage g i)) := MixedLift.nondegenerate_even_linear_form_survives2 g i

theorem on_of_fixed_by_generator {g : LinearGroup p j} {i : ℕ} {y : W.M.F} (hy : Invariant2 (evenForm (basisImage g i)) y) :
    (coordinateExpansion evenEmbedding g i).On2 y := by
  have h := hy.smul (rho2 (p ^ (j + 1)) evenEmbedding g)⁻¹
  rw [rename_inv_rho_even_generator_form] at h
  exact h.supported_on_of_depends_on (I := {digitIndex (p ^ (j + 1)) (evenEmbedding i)}) fun x y e => by
    simp only [coord2]; rw [e _ (by simp)]

theorem even_digit_index_mem_image_iff {q i : ℕ} {s : Finset ℕ} :
    digitIndex q (evenEmbedding i) ∈ s.image (fun l => digitIndex q (evenEmbedding l)) ↔ i ∈ s := by
  simp only [Finset.mem_image]
  refine ⟨fun ⟨l, hl, e⟩ => ?_, fun h => ⟨i, h, rfl⟩⟩
  rwa [← evenEmbedding.injective (congrArg Prod.snd e : evenEmbedding l = evenEmbedding i)]

theorem mem_initial_coord_set_iff {q n i : ℕ} : digitIndex q (evenEmbedding i) ∈ initialCoordSet q evenEmbedding n ↔ i < n := by
  rw [initialCoordSet, even_digit_index_mem_image_iff, Finset.mem_range]

theorem supported_on_initial_coords_of_on {g : LinearGroup p j} {i n : ℕ} (hg : finitaryLinearGroup.Support2 g n) (hi : i < n) {y : W.M.F}
    (hy : (coordinateExpansion evenEmbedding g i).On2 y) : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding n) y := by
  have h := (SupportedOn.mono hy (Finset.singleton_subset_iff.2 (mem_initial_coord_set_iff.2 hi))).renaming
    (rho_renaming_of_supportedOn evenEmbedding two_le_prime_pow_succ hg)
  simpa only [coordinateExpansion, smul_inv_smul] using h

theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) :=
  Locality.restrict_dependsOn I

variable [W.IsDense]

private theorem digit_eq_of_coord_eq {q l : ℕ} (hq : 2 ≤ q) {ω ω' : SampleDomain} (h : coord2 q l ω = coord2 q l ω') :
    ω (digitIndex q l) = ω' (digitIndex q l) := by
  have hs : SizedIndex.size (digitIndex q l) = q := by simp [digitIndex, SizedIndex.size]; omega
  have := congrArg ZMod.val h
  simp only [coord2] at this
  rw [ZMod.val_cast_of_lt ((ω _).2.trans_eq hs), ZMod.val_cast_of_lt ((ω' _).2.trans_eq hs)] at this
  exact Fin.ext this

theorem is_adapted_other_generator_forms {g : LinearGroup p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i)
    {y : W.M.F} (hy : Invariant2 (fun ω α => evenForm (basisImage g (ι α)) ω) y) : (coordinateExpansion evenEmbedding g i).IsAdapted W y := by
  classical
  refine ((hy.smul (rho2 (p ^ (j + 1)) evenEmbedding g)⁻¹).supported_on_of_depends_on
    (I := Finset.univ.image fun α => digitIndex (p ^ (j + 1)) (evenEmbedding (ι α)))
    fun x x' e => funext fun α => ?_).agreeOff
    (Finset.disjoint_singleton_left.2 ?_)
  · show rename2 _ (evenForm (basisImage g (ι α))) x = rename2 _ (evenForm (basisImage g (ι α))) x'
    rw [rename_inv_rho_even_generator_form]; simp only [coord2]; rw [e _ (by simp)]
  · simp only [Finset.mem_image, not_exists, not_and]
    exact fun α _ e => hι α (evenEmbedding.injective (congrArg Prod.snd e))

theorem is_adapted_of_fixed_by_other_generator {g : LinearGroup p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : Invariant2 (evenForm (basisImage g l)) y) :
    (coordinateExpansion evenEmbedding g i).IsAdapted W y :=
  is_adapted_other_generator_forms (σ := Unit) (fun _ => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem is_adapted_of_fixed_by_initial_coords {g : LinearGroup p j} {i : ℕ} (hg : ∀ l < i, basisImage g l = basisVector l) {y : W.M.F}
    (hy : Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding i)) y) : (coordinateExpansion evenEmbedding g i).IsAdapted W y := by
  refine is_adapted_other_generator_forms (σ := Fin i) Fin.val (fun α => α.2.ne)
    (hy.mono fun x x' e => funext fun ⟨n, hn⟩ => ?_)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  have hl := Finset.mem_range.1 hl
  have := congrFun e ⟨l, hl⟩
  simp only [hg l hl, linear_form_single_one evenEmbedding l] at this
  exact digit_eq_of_coord_eq two_le_prime_pow_succ this

theorem is_adapted_of_disjoint_support {g : LinearGroup p j} {i n : ℕ} (hg : finitaryLinearGroup.Support2 g n) (hi : i < n) {I : Finset CoordSlot}
    (hI : Disjoint (initialCoordSet (p ^ (j + 1)) evenEmbedding n) I) {y : W.M.F} (hy : SupportedOn I y) :
    (coordinateExpansion evenEmbedding g i).IsAdapted W y := by
  have e : (rho2 (p ^ (j + 1)) evenEmbedding g)⁻¹ • y = y := hy _ _ (rho_renaming_of_supportedOn evenEmbedding two_le_prime_pow_succ hg).inv2 hI.symm
  show StepsDisjointGenerated W {digitIndex _ _} ((rho2 _ evenEmbedding g)⁻¹ • y)
  rw [e]
  exact hy.agreeOff (Finset.disjoint_singleton_left.2 (Finset.disjoint_left.1 hI (mem_initial_coord_set_iff.2 hi)))

theorem gram_box_eq_right_of_adapted {B : SignedDigitExpansion} {x y u : W.M.F} (hN : InFixedPolar x) (hx : B.On2 x) (hy : B.IsAdapted W y)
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
    (hx : ∀ l, InFixedPolar (x l) ∧ Invariant2 (evenForm (basisImage g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 := by
  obtain ⟨𝒦, hCone5, hx', -⟩ := exists_flatSubcone_of_indep (σ := s) (Z := fun α => evenForm (basisImage g α))
    (nondegenerate_family_iff.1 (nondegenerate_even_linear_form_family g (Function.Embedding.subtype _))).2 (x := fun α => x α) fun α => hx α
  exact ⟨𝒦, hCone5, fun l hl => hx' ⟨l, hl⟩⟩

theorem finset_box_sum_eq_box_erase (g : LinearGroup p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, InFixedPolar (x l) ∧ Invariant2 (evenForm (basisImage g l)) (x l)) : coneSum s x = x i ⊞₂ coneSum (s.erase i) x := by
  classical
  obtain ⟨𝒦, hCone5, hK⟩ := exists_flat_coordinate_representation g s hx
  conv_lhs => rw [← Finset.insert_erase hi]
  exact finset_box_sum_insert_of_flat hCone5 (by simp) fun l hl => hK l (by rwa [Finset.insert_erase hi] at hl)

omit [W.IsDense] in
theorem finsetBoxSum_congr {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) :
    coneSum s x = coneSum s y := MixedLift.finsetBoxSum_congr e

theorem exists_disjoint_support_functional_element {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) {G : DigitFamily W j} (hG : Good D η l j G)
    {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) {n : ℕ} (hn : vanishesBelow p n φ) :
    ∃ I, Disjoint (initialCoordSet (p ^ (j + 1)) evenEmbedding n) I ∧ SupportedOn I (hyperplaneLift D η l G φ) := by
  obtain ⟨g, i, t, hi, ht, -⟩ := MixedLift.exists_sparse_adapted_basis_ker (j := j) hφ
  refine ⟨t.image fun i => digitIndex (p ^ (j + 1)) (evenEmbedding i), Finset.disjoint_left.2 fun x hx hx' => ?_,
    (hyperplane_lift_in_fixed_polar_and_support h hG hφ).2 t fun m hm => not_not.1 fun hNotMem => hm ((ht m).2 hNotMem)⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  exact (ht a).1 (even_digit_index_mem_image_iff.1 hx') (hn a (Finset.mem_range.1 ha))

variable {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) {G : DigitFamily W j} (hG : Good D η l j G)

include h hG

theorem equivariant_polar_family_level : EquivariantPolarFamily (G.up (j + 1)) := (Good.up_properties_of_le h hG (Nat.le_succ j)).1

theorem up_in_fixed_polar_and_fixed {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) :
    InFixedPolar (G.up (j + 1) (evenForm a)) ∧ Invariant2 (evenForm a) (G.up (j + 1) (evenForm a)) :=
  ⟨(equivariant_polar_family_level h hG).outputNode _ (nondegenerate_even_linear_form ha),
    fun g hg => ((equivariant_polar_family_level h hG).eqv g _ (nondegenerate_even_linear_form ha)).trans (by rw [hg])⟩

theorem prepend_digit_in_fixed_polar_and_fixed {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) : InFixedPolar (prependDigit G (evenForm a)) ∧ Invariant2 (evenForm a) (prependDigit G (evenForm a)) :=
  have d := MixedLift.polar_fixed_pair_prepend_digit_tail h hG (nondegenerate_even_linear_form ha); ⟨d.outputNode, d.fix⟩

theorem tail_complement_in_fixed_polar_and_fixed {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) :
    InFixedPolar (shiftedComplementSum D η l j (evenForm a)) ∧ Invariant2 (evenForm a) (shiftedComplementSum D η l j (evenForm a)) :=
  MixedLift.tail_complement_sum_polar_and_fixed h hG (nondegenerate_even_linear_form ha)

theorem normFromZero_up_sq {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) : norm2 (G.up (j + 1) (evenForm a)) ^ 2 = j * logWindowWidth η :=
  Good.norm_sq_eq_weighted_step_sum h hG ((nondegenerate_even_linear_form ha).comp (balanced_reduce (Nat.le_succ j)))

theorem is_adapted_transformed_growth_sum_erase (g : LinearGroup p j) (i : ℕ) (s : Finset ℕ) : (coordinateExpansion evenEmbedding g i).IsAdapted W (basisLiftSum G g (s.erase i)) :=
  (SignedDigitExpansion.isCone_and_isClosed_adapted _).1.coneSum fun l hl =>
    is_adapted_of_fixed_by_other_generator (Finset.ne_of_mem_erase hl) (up_in_fixed_polar_and_fixed h hG (reduce_coeffs_survives_ne_zero g l)).2

theorem eventually_eq_up_box_transformed_growth_sum (g : LinearGroup p j) (i : ℕ) : ∀ᶠ n in atTop,
    initialLiftSum G n = G.up (j + 1) (evenForm (basisImage g i)) ⊞₂ basisLiftSum G g ((Finset.range n).erase i) := by
  filter_upwards [eventually_fixed_and_eq_growth_sum h hG g, Filter.eventually_gt_atTop i] with n hn hi
  rw [hn.2, basisLiftSum, basisLiftSum, finset_box_sum_eq_box_erase g (Finset.mem_range.2 hi) fun l => up_in_fixed_polar_and_fixed h hG (reduce_coeffs_survives_ne_zero g l)]

theorem eventually_lift_eq_prepend_box_growth_sum (g : LinearGroup p j) (i : ℕ) :
    ∀ᶠ n in atTop, levelContribution G (Submodule.span (ZMod p) {reduceCoeffs (basisImage g i)}) n =
      prependDigit G (evenForm (basisImage g i)) ⊞₂ basisLiftSum G g ((Finset.range n).erase i) := by
  classical
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g, Filter.eventually_gt_atTop i] with n hn hi
  have hi' := Finset.mem_range.2 hi
  rw [subspace_lift_sum_eq_mixed_basis_lift_sum h hG (g := g) (s := {i}) ⟨hn, Finset.singleton_subset_iff.2 hi', by simp⟩, mixedBasisLiftSum,
    finset_box_sum_eq_box_erase g hi' fun l => by
      split_ifs
      exacts [prepend_digit_in_fixed_polar_and_fixed h hG (reduce_coeffs_survives_ne_zero g l), up_in_fixed_polar_and_fixed h hG (reduce_coeffs_survives_ne_zero g l)], basisLiftSum]
  simp only [Finset.mem_singleton, ite_true]
  exact congrArg _ (finsetBoxSum_congr fun l hl => by simp [Finset.ne_of_mem_erase hl])

theorem eventually_gram_lift_and_erase_of_adapted {g : LinearGroup p j} {i : ℕ} {u : W.M.F} (hu : (coordinateExpansion evenEmbedding g i).IsAdapted W u) : ∀ᶠ n in atTop,
    pairing2 (levelContribution G (Submodule.span (ZMod p) {reduceCoeffs (basisImage g i)}) n) u = pairing2 (initialLiftSum G n) u ∧
    pairing2 (basisLiftSum G g ((Finset.range n).erase i)) u = pairing2 (initialLiftSum G n) u := by
  filter_upwards [eventually_eq_up_box_transformed_growth_sum h hG g i, eventually_lift_eq_prepend_box_growth_sum h hG g i] with n hV hz
  have hr := is_adapted_transformed_growth_sum_erase h hG g i (Finset.range n)
  have hG' := up_in_fixed_polar_and_fixed h hG (reduce_coeffs_survives_ne_zero g i)
  have hf := prepend_digit_in_fixed_polar_and_fixed h hG (reduce_coeffs_survives_ne_zero g i)
  rw [hz, hV, gram_box_eq_right_of_adapted hG'.1 (on_of_fixed_by_generator hG'.2) hr hu, gram_box_eq_right_of_adapted hf.1 (on_of_fixed_by_generator hf.2) hr hu]
  exact ⟨rfl, rfl⟩

theorem eventually_gram_of_eqv_le_partition {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) {x : DigitFamily W (j + 1)} (hx : Eqv x) (hle : Le x (partitionValue W))
    (hip : ∀ L, Uniform2 L → pairing2 (x L) (G.up (j + 1) L) = j * logWindowWidth η) :
    ∀ᶠ n in atTop, pairing2 (initialLiftSum G n) (x (evenForm a)) = j * logWindowWidth η := by
  obtain ⟨g, rfl⟩ := exists_generator_with_first_vector ha
  have hU := eventually_matches_growth_single h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip)
  filter_upwards [hU, eventually_gram_signed_coordinate_sum h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem eventually_gram_prepend_digit {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) :
    ∀ᶠ n in atTop, pairing2 (initialLiftSum G n) (prependDigit G (evenForm a)) = j * logWindowWidth η :=
  eventually_gram_of_eqv_le_partition h hG ha (Good.equivariant_polar_family_prepend_digit h hG).eqv (Good.prepend_digit_le_partition_element h hG) fun _ hL => (Good.prepend_digit_up_grams_and_polar h hG hL).1

theorem eventually_gram_partition_element {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) :
    ∀ᶠ n in atTop, pairing2 (initialLiftSum G n) (partitionValue W (evenForm a)) = j * logWindowWidth η :=
  eventually_gram_of_eqv_le_partition h hG ha partitionElement_equivariant partition_element_le_self (Good.up_properties_of_le h hG (Nat.le_succ j)).2.2.2.2.1

theorem eventually_gram_up {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) :
    ∀ᶠ n in atTop, pairing2 (initialLiftSum G n) (G.up (j + 1) (evenForm a)) = j * logWindowWidth η := by
  filter_upwards [Filter.eventually_ge_atTop (a.support.sup id + 1)] with n hn
  rw [← subspace_lift_sum_bot h hG (d := n)]
  exact gram_subspace_lift_sum_up_even_linear_form h hG bot_le ha fun l hl =>
    Finset.mem_range.2 (by have := Finset.le_sup (f := id) hl; simp at this; omega)

theorem gram_growth_sum_self (n : ℕ) : pairing2 (initialLiftSum G n) (initialLiftSum G n) = n * (j * logWindowWidth η) := by
  have := (gram_and_add_subspace_lift_sums h hG (baseSubmodule := ⊥) (otherSubmodule := ⊥) (d := n) bot_le bot_le).1
  rwa [subspace_lift_sum_bot h hG, inf_idem, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem gram_subspace_lift_sum {baseSubmodule : Submodule (ZMod p) (CoordSpace p)} {n : ℕ} (hB : baseSubmodule ≤ initialCoordSubspace p n) :
    pairing2 (initialLiftSum G n) (levelContribution G baseSubmodule n) = n * (j * logWindowWidth η) := by
  have := (gram_and_add_subspace_lift_sums h hG (baseSubmodule := ⊥) (otherSubmodule := baseSubmodule) bot_le hB).1
  rwa [subspace_lift_sum_bot h hG, bot_inf_eq, finrank_bot, Nat.cast_zero, zero_mul, add_zero] at this

theorem norm_sq_subspace_lift_sum_span_singleton {d : CoordSpace p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ initialCoordSubspace p n) :
    norm2 (levelContribution G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * logWindowWidth η) + Real.log p := by
  have e := (gram_and_add_subspace_lift_sums h hG hB hB).1
  rw [inf_idem, finrank_span_singleton hd, Nat.cast_one, one_mul] at e
  rw [← e, inner_self]

theorem admissible_extension_span_singleton (d : CoordSpace p) : IsAdmissibleExtension (initialLiftSum G) (levelContribution G (Submodule.span (ZMod p) {d})) := by
  refine admissible_extension_subspace_lift_sum h hG (d₀ := d.support.sup id + 1)
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((Finsupp.mem_supported _ _).2 fun l hl => ?_))
  simpa [Nat.lt_succ_iff] using Finset.le_sup (f := id) hl

end DenseLattice

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
