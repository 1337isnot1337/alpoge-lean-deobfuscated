/- Reading edition
Establishes adaptedness and support facts for lifted coordinates, then computes eventual
Gram pairings and norms of subspace lift sums, combining them to verify an admissible
extension property.
-/

module

public import P.PrimeCoordinates.P.PrimePowerBasisAndProjectiveLifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace SignedCoordinate

theorem rho_inv_coord (g : LinearGroup p j) (i : ℕ) :
    rename2 (rho2 _ evenEmbedding g)⁻¹ (evenLinearForm (survives g i)) = coord2 (p ^ (j + 1)) (evenEmbedding i) := by
  rw [← map_inv, rho_apply_linear_form evenEmbedding two_le_prime_pow_succ, ← linear_form_single_one]
  exact congrArg _ (g.1.symm_apply_apply _)

theorem nondegenerate_lifted_coord (g : LinearGroup p j) (i : ℕ) : Uniform2 (evenLinearForm (survives g i)) := nondegenerate_of_nonzero_reduction (reduce_basis_image_ne_zero g i)

theorem adapted_of_fixed_coord {g : LinearGroup p j} {i : ℕ} {y : W.M.F} (hy : Invariant2 (evenLinearForm (survives g i)) y) : (coordinateExpansion evenEmbedding g i).On2 y :=
  hy.on (le_of_eq (expansion_is_generator g i).symm)

theorem mem_image_coord_iff {q i : ℕ} {s : Finset ℕ} : digitIndex q (evenEmbedding i) ∈ s.image (fun l => digitIndex q (evenEmbedding l)) ↔ i ∈ s :=
  Function.Injective.mem_finset_image (f := fun l => digitIndex q (evenEmbedding l)) fun _ _ e => evenEmbedding.injective (congrArg Prod.snd e)

theorem mem_initialCoordSet_iff {q n i : ℕ} : digitIndex q (evenEmbedding i) ∈ initialCoordSet q evenEmbedding n ↔ i < n := mem_image_coord_iff.trans Finset.mem_range

theorem supportedOn_initial_of_adapted {g : LinearGroup p j} {i n : ℕ} (hg : finitaryLinearGroup.Support2 g n) (hi : i < n) {y : W.M.F}
    (hy : (coordinateExpansion evenEmbedding g i).On2 y) : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding n) y := by
  have := (SupportedOn.mono hy (Finset.singleton_subset_iff.2 (mem_initialCoordSet_iff.2 hi))).renaming (rho_renaming_of_supportedOn evenEmbedding two_le_prime_pow_succ hg)
  rwa [coordinateExpansion, smul_inv_smul] at this

theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) :=
  fun _ _ h => funext fun n => h n n.2

variable [W.IsDense]

theorem isAdapted_of_fixed_other_indices {g : LinearGroup p j} {i : ℕ} {σ : Type} [Fintype σ] (ι : σ → ℕ) (hι : ∀ α, ι α ≠ i) {y : W.M.F}
    (hy : Invariant2 (fun ω α => evenLinearForm (survives g (ι α)) ω) y) : (coordinateExpansion evenEmbedding g i).IsAdapted W y := by
  have dep : DependsOn (rename2 (rho2 _ evenEmbedding g)⁻¹ fun ω α => evenLinearForm (survives g (ι α)) ω)
      (((Finset.univ.image ι).image fun l => digitIndex (p ^ (j + 1)) (evenEmbedding l) : Finset CoordSlot) : Set CoordSlot) := fun ω ω' e => by
    funext α
    have := fun ω => congrFun (rho_inv_coord g (ι α)) ω
    refine (this ω).trans (Eq.trans ?_ (this ω').symm)
    rw [coord2, coord2, e _ (Finset.mem_coe.2 (mem_image_coord_iff.2 (by simp)))]
  refine ((hy.smul _).supported_on_of_depends_on dep).agreeOff ?_
  rw [coordinateExpansion, Finset.disjoint_singleton_left, mem_image_coord_iff]
  simpa using hι

theorem isAdapted_of_fixed_ne_index {g : LinearGroup p j} {i l : ℕ} (hl : l ≠ i) {y : W.M.F} (hy : Invariant2 (evenLinearForm (survives g l)) y) :
    (coordinateExpansion evenEmbedding g i).IsAdapted W y :=
  isAdapted_of_fixed_other_indices (fun _ : Unit => l) (fun _ => hl) (hy.mono fun _ _ e => congrFun e ())

theorem isAdapted_of_fixed_initial {g : LinearGroup p j} {i : ℕ} (hg : ∀ l < i, survives g l = basisVector l) {y : W.M.F}
    (hy : Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding i)) y) : (coordinateExpansion evenEmbedding g i).IsAdapted W y := by
  refine isAdapted_of_fixed_other_indices (fun l : Fin i => l) (fun l => l.2.ne) (hy.mono fun ω ω' e => ?_)
  have : Setoid.ker (fun ω (l : Fin i) => coord2 (p ^ (j + 1)) (evenEmbedding l) ω) ω ω' := funext fun l => by
    have := congrFun e l
    rwa [hg l l.2, evenLinearForm, linear_form_single_one] at this
  rw [initial_coords_is_copySupport evenEmbedding two_le_prime_pow_succ i] at this
  exact this

theorem isAdapted_of_disjoint_support {g : LinearGroup p j} {i n : ℕ} (hg : finitaryLinearGroup.Support2 g n) (hi : i < n) {I : Finset CoordSlot}
    (hI : Disjoint (initialCoordSet (p ^ (j + 1)) evenEmbedding n) I) {y : W.M.F} (hy : SupportedOn I y) : (coordinateExpansion evenEmbedding g i).IsAdapted W y := by
  have fix : (rho2 _ evenEmbedding g)⁻¹ • y = y := inv_smul_eq_iff.2 (hy _ _ (rho_renaming_of_supportedOn evenEmbedding two_le_prime_pow_succ hg) hI.symm).symm
  rw [SignedDigitExpansion.IsAdapted, coordinateExpansion, fix]
  exact hy.agreeOff (hI.mono_left (Finset.singleton_subset_iff.2 (mem_initialCoordSet_iff.2 hi)))

theorem gram_box_eq_of_adapted {B : SignedDigitExpansion} {x y u : W.M.F} (hN : InFixedPolar x) (hx : B.On2 x) (hy : B.IsAdapted W y) (hu : B.IsAdapted W u) :
    pairing2 (x ⊞₂ y) u = pairing2 y u := by
  have cone : TangentRealization (Set.range fun c : ℝ≥0 => c • x) :=
    ⟨⟨0, MetricCone.zero_smul2 x⟩, by rintro c _ ⟨a, rfl⟩; exact ⟨c * a, mul_smul c a x⟩,
      by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a + b, (smul_box_smul_same a b x).symm⟩⟩
  have := subcone_adapted_product_formulas (B := B) cone (by rintro _ ⟨c, rfl⟩; exact ⟨hN.smul c, (on_closed_subcone B).1.smul c _ hx⟩)
    ⟨1, one_smul _ x⟩ cone.zero hy hu
  simpa using this.2.1

theorem exists_flat_coordinate_representation (g : LinearGroup p j) (s : Finset ℕ) {x : ℕ → W.M.F} (hx : ∀ l, InFixedPolar (x l) ∧ Invariant2 (evenLinearForm (survives g l)) (x l)) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ ∀ l ∈ s, x l ∈ 𝒦 :=
  let ⟨𝒦, h, h', _⟩ := exists_flatSubcone_of_indep (nondegenerate_family_iff.1 (nondegenerate_generator_family g (Function.Embedding.subtype (· ∈ s)))).2
    (x := fun l : s => x l) fun l => hx l
  ⟨𝒦, h, fun l hl => h' ⟨l, hl⟩⟩

theorem finsetBoxSum_erase_index (g : LinearGroup p j) {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) {x : ℕ → W.M.F}
    (hx : ∀ l, InFixedPolar (x l) ∧ Invariant2 (evenLinearForm (survives g l)) (x l)) : coneSum s x = x i ⊞₂ coneSum (s.erase i) x := by
  obtain ⟨𝒦, h, h'⟩ := exists_flat_coordinate_representation g s hx
  rw [← finset_box_sum_insert_of_flat h (s.notMem_erase i) (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]

omit [W.IsDense] in
theorem finsetBoxSum_congr {s : Finset ℕ} {x y : ℕ → W.M.F} (e : ∀ l ∈ s, x l = y l) : coneSum s x = coneSum s y := by
  rw [coneSum, coneSum, List.map_congr_left fun l hl => e l (Finset.mem_toList.1 hl)]

theorem functionalElement_supported_disjoint {D : WeightedSupportSystem W} {η l : ℝ} (h : Orthogonal2 p η l) {G : LevelFunction W j} (hG : Good D η l j G) {φ : CoordDual p}
    (hφ : IsAdmissibleForm p φ) {n : ℕ} (hn : vanishesBelow p n φ) :
    ∃ I, Disjoint (initialCoordSet (p ^ (j + 1)) evenEmbedding n) I ∧ SupportedOn I (functionalElement D η l G φ) := by
  obtain ⟨m, hm⟩ := (IsAdmissibleForm.eventually_vanishes_on_tail hφ).exists
  refine ⟨_, ?_, (liftFunctional_polar_supported h hG hφ).2 (Finset.Ico n m) fun i hi => ?_⟩
  · rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [mem_initialCoordSet_iff, not_lt]
    exact (Finset.mem_Ico.1 hi).1
  · rcases lt_or_ge i n with hi' | hi'
    · exact hn i hi'
    · exact hm i (by rw [Finset.mem_Ico] at hi; omega)

variable {D : WeightedSupportSystem W} {η l : ℝ} (h : Orthogonal2 p η l) {G : LevelFunction W j} (hG : Good D η l j G)
include h hG

theorem up_symmetric : EquivariantPolarFamily (G.up (j + 1)) := (hG.up_properties h j.le_succ).1

theorem up_polar_fixed {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    InFixedPolar (G.up (j + 1) (evenLinearForm a)) ∧ Invariant2 (evenLinearForm a) (G.up (j + 1) (evenLinearForm a)) :=
  ⟨(up_symmetric h hG).outputNode _ (nondegenerate_of_nonzero_reduction ha), (up_symmetric h hG).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_of_nonzero_reduction ha)⟩

theorem lift_polar_fixed {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : InFixedPolar (prependDigit G (evenLinearForm a)) ∧ Invariant2 (evenLinearForm a) (prependDigit G (evenLinearForm a)) :=
  ⟨(hG.prepend_digit_symmetric h).outputNode _ (nondegenerate_of_nonzero_reduction ha), (hG.prepend_digit_symmetric h).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_of_nonzero_reduction ha)⟩

theorem correction_polar_fixed {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : InFixedPolar (tailComplementSum D η l j (evenLinearForm a)) ∧ Invariant2 (evenLinearForm a) (tailComplementSum D η l j (evenLinearForm a)) :=
  ⟨(hG.tail_complement_symmetric h).outputNode _ (nondegenerate_of_nonzero_reduction ha), (hG.tail_complement_symmetric h).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_of_nonzero_reduction ha)⟩

theorem norm_up_sq {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : norm2 (G.up (j + 1) (evenLinearForm a)) ^ 2 = j * dyadicScale η :=
  hG.norm_sq_eq_weighted_step_sum h ((nondegenerate_of_nonzero_reduction ha).comp (balanced_reduce j.le_succ))

theorem isAdapted_erase_sum (g : LinearGroup p j) (i : ℕ) (s : Finset ℕ) : (coordinateExpansion evenEmbedding g i).IsAdapted W (transformedGrowthSum G g (s.erase i)) :=
  (coordinateExpansion evenEmbedding g i).isCone_and_isClosed_adapted.1.coneSum fun k hk =>
    isAdapted_of_fixed_ne_index (Finset.ne_of_mem_erase hk) (up_polar_fixed h hG (reduce_basis_image_ne_zero g k)).2

theorem hasOppositePairs_eventually_split (g : LinearGroup p j) (i : ℕ) : ∀ᶠ n in atTop,
    hasOppositePairs G n = G.up (j + 1) (evenLinearForm (survives g i)) ⊞₂ transformedGrowthSum G g ((Finset.range n).erase i) := by
  filter_upwards [eventually_fixed_and_eq_generatorSum h hG g, eventually_gt_atTop i] with n hn hi
  rw [hn.2]
  exact finsetBoxSum_erase_index g (Finset.mem_range.2 hi) fun k => up_polar_fixed h hG (reduce_basis_image_ne_zero g k)

theorem spanLiftSum_eventually_split (g : LinearGroup p j) (i : ℕ) : ∀ᶠ n in atTop, subspaceLiftSum G (Submodule.span (ZMod p) {reduceCoeffs (survives g i)}) n =
    prependDigit G (evenLinearForm (survives g i)) ⊞₂ transformedGrowthSum G g ((Finset.range n).erase i) := by
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g, eventually_gt_atTop i] with n hn hi
  rw [submodule_value_eq_generator_sum h hG (g := g) (s := {i}) ⟨hn, by simpa using hi, by simp⟩, mixedLiftSum,
    finsetBoxSum_erase_index g (Finset.mem_range.2 hi) fun k => ?_, ite_eq_left (Finset.mem_singleton_self i), transformedGrowthSum]
  · exact congrArg _ (finsetBoxSum_congr fun k hk => ite_eq_right (by simpa using Finset.ne_of_mem_erase hk))
  · split_ifs
    exacts [lift_polar_fixed h hG (reduce_basis_image_ne_zero g k), up_polar_fixed h hG (reduce_basis_image_ne_zero g k)]

theorem gram_spanLiftSum_eventually_eq {g : LinearGroup p j} {i : ℕ} {u : W.M.F} (hu : (coordinateExpansion evenEmbedding g i).IsAdapted W u) : ∀ᶠ n in atTop,
    pairing2 (subspaceLiftSum G (Submodule.span (ZMod p) {reduceCoeffs (survives g i)}) n) u = pairing2 (hasOppositePairs G n) u ∧
    pairing2 (transformedGrowthSum G g ((Finset.range n).erase i)) u = pairing2 (hasOppositePairs G n) u := by
  filter_upwards [hasOppositePairs_eventually_split h hG g i, spanLiftSum_eventually_split h hG g i] with n hV hz
  have hf := lift_polar_fixed h hG (reduce_basis_image_ne_zero g i)
  have hG' := up_polar_fixed h hG (reduce_basis_image_ne_zero g i)
  rw [hV, hz, gram_box_eq_of_adapted hf.1 (adapted_of_fixed_coord hf.2) (isAdapted_erase_sum h hG g i _) hu,
    gram_box_eq_of_adapted hG'.1 (adapted_of_fixed_coord hG'.2) (isAdapted_erase_sum h hG g i _) hu]
  exact ⟨rfl, rfl⟩

theorem gram_hasOppositePairs_eventually {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) {x : LevelFunction W (j + 1)} (hx : Eqv x) (hle : Le x (partitionValue W))
    (hip : ∀ L, Uniform2 L → pairing2 (x L) (G.up (j + 1) L) = j * dyadicScale η) : ∀ᶠ n in atTop, pairing2 (hasOppositePairs G n) (x (evenLinearForm a)) = j * dyadicScale η := by
  obtain ⟨g, rfl⟩ := exists_first_basis_image ha
  filter_upwards [eventualEquality_single_weight h hG g 0 hx (ϱ := 1) (by simpa using hle) (by simpa using hip),
    eventually_gram_weightedSum h hG g (Finsupp.single 0 ((1 : ℝ≥0) : ℝ))] with n hn e
  rw [hn.2, e]
  simp

theorem gram_lift_eventually {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : ∀ᶠ n in atTop, pairing2 (hasOppositePairs G n) (prependDigit G (evenLinearForm a)) = j * dyadicScale η :=
  gram_hasOppositePairs_eventually h hG ha (hG.prepend_digit_symmetric h).eqv (hG.prepend_digit_le_partition h) fun _ hL => (hG.prepend_up_gram_and_nonpositive h hL).1

theorem gram_partitionElement_eventually {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : ∀ᶠ n in atTop, pairing2 (hasOppositePairs G n) (partitionValue W (evenLinearForm a)) = j * dyadicScale η :=
  gram_hasOppositePairs_eventually h hG ha partitionElement_equivariant partition_element_le_self (hG.up_properties h j.le_succ).2.2.2.2.1

theorem gram_up_eventually {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : ∀ᶠ n in atTop, pairing2 (hasOppositePairs G n) (G.up (j + 1) (evenLinearForm a)) = j * dyadicScale η :=
  (eventually_support_subset_range a).mono fun n hn => by rw [← submoduleValue_bot h hG, gram_submoduleValue_up h hG bot_le ha hn]

theorem gram_hasOppositePairs_self (n : ℕ) : pairing2 (hasOppositePairs G n) (hasOppositePairs G n) = n * (j * dyadicScale η) := by
  rw [← submoduleValue_bot h hG, (submoduleValue_gram_and_sup_inf h hG bot_le bot_le).1]
  simp

theorem gram_subspaceLiftSum {ExpansionTermIndex : Submodule (ZMod p) (CoordSpace p)} {n : ℕ} (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p n) :
    pairing2 (hasOppositePairs G n) (subspaceLiftSum G ExpansionTermIndex n) = n * (j * dyadicScale η) := by
  rw [← submoduleValue_bot h hG, (submoduleValue_gram_and_sup_inf h hG bot_le hB).1]
  simp

theorem norm_sq_spanLiftSum {d : CoordSpace p} (hd : d ≠ 0) {n : ℕ} (hB : Submodule.span (ZMod p) {d} ≤ firstCoordsSubmodule p n) :
    norm2 (subspaceLiftSum G (Submodule.span (ZMod p) {d}) n) ^ 2 = n * (j * dyadicScale η) + Real.log p := by
  rw [← inner_self, (submoduleValue_gram_and_sup_inf h hG hB hB).1, inf_idem, finrank_span_singleton hd]
  simp

theorem isAdmissibleExtension_span (d : CoordSpace p) : IsAdmissibleExtension (hasOppositePairs G) (subspaceLiftSum G (Submodule.span (ZMod p) {d})) :=
  let ⟨_, hn⟩ := (eventually_span_le_prefix d).exists
  admissibleExtension_base h hG hn

end SignedCoordinate

end AuxiliaryTheory.PrimeCoordinates
