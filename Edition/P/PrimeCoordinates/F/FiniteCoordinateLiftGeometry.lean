/- Reading edition
Establishes stability of subspace lifts under coordinate enlargement, computes their
distances from ranks, and derives Gram identities involving correction sums.
-/

module

public import P.PrimeCoordinates.E.ElementaryLiftFunctional

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationProfiles
open MetricCone CompleteCATZeroSpace Module
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

theorem coordinate_space_mono {d d' : ℕ} (h : d ≤ d') : firstCoordsSubmodule p d ≤ firstCoordsSubmodule p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))
theorem mem_firstCoords_iff_support {d : ℕ} {v : CoordSpace p} : v ∈ firstCoordsSubmodule p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset
theorem basis_mem_firstCoords {i d : ℕ} (h : i < d) : e p i ∈ firstCoordsSubmodule p d :=
  Finsupp.single_mem_supported _ _ (by simpa using h)
theorem eventually_mem_firstCoords (v : CoordSpace p) : ∀ᶠ d in atTop, v ∈ firstCoordsSubmodule p d :=
  (eventually_gt_atTop (v.support.sup id)).mono fun _ hd => mem_firstCoords_iff_support.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)
instance instFiniteFirstCoords (d : ℕ) : Module.Finite (ZMod p) (firstCoordsSubmodule p d) := by
  rw [firstCoordsSubmodule, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)
theorem sup_ker_inf_firstCoords_eq {d : ℕ} {ExpansionTermIndex : Submodule (ZMod p) (CoordSpace p)} (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d) {φ : CoordDual p} {v : CoordSpace p}
    (hWitness : v ∈ ExpansionTermIndex) (hφ : φ v ≠ 0) : ExpansionTermIndex ⊔ LinearMap.ker φ ⊓ firstCoordsSubmodule p d = firstCoordsSubmodule p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  have hc : (φ w / φ v) • v ∈ ExpansionTermIndex := ExpansionTermIndex.smul_mem _ hWitness
  refine Submodule.mem_sup.2 ⟨_, hc, w - (φ w / φ v) • v, ⟨?_, sub_mem hw (hB hc)⟩, add_sub_cancel _ _⟩
  simp [hφ]
def subspaceDistSq (ExpansionTermIndex auxSpace : Submodule (ZMod p) (CoordSpace p)) : ℝ :=
  (finrank (ZMod p) ExpansionTermIndex + finrank (ZMod p) auxSpace - 2 * finrank (ZMod p) (ExpansionTermIndex ⊓ auxSpace : Submodule (ZMod p) (CoordSpace p))) *
    Real.log p

abbrev FixedByInitialCoords (j d : ℕ) (u : W.M.F) : Prop := Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) u
theorem FixedByInitialCoords.mono {d d' : ℕ} {u : W.M.F} (h : FixedByInitialCoords j d u) (hd : d ≤ d') : FixedByInitialCoords j d' u :=
  Invariant2.mono h fun _ _ e => funext fun n => congrFun e ⟨n.1, Finset.image_subset_image (Finset.range_mono hd) n.2⟩
theorem FixedByInitialCoords.box {d : ℕ} {u u' : W.M.F} (h : FixedByInitialCoords j d u) (h' : FixedByInitialCoords j d u') : FixedByInitialCoords j d (u ⊞₂ u') :=
  (stabilizer_fixed_closed_subcone _).1.box _ h _ h'
omit [Fact p.Prime] in
theorem indep_basis_of_not_mem (d : ℕ) : Indep (evenLinearForm (basisVector d : LevelVector p j)) (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) := by
  refine indep_of_disjoint_supports (I := {digitIndex (p ^ (j + 1)) (evenEmbedding d)}) (I' := initialCoordSet (p ^ (j + 1)) evenEmbedding d) ?_ ?_ ?_
  · intro ω ω' e
    simp only [evenLinearForm, basisVector, linear_form_single_one, coord2]
    rw [e _ (by simp)]
  · exact fun ω ω' e => funext fun n => e n n.2
  · refine Finset.disjoint_singleton_left.2 fun hd => ?_
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_range.1 hi).ne (evenEmbedding.injective (congrArg Prod.snd e))
theorem reduceCoeffs_basis_ne_zero (d : ℕ) : reduceCoeffs (basisVector d : LevelVector p j) ≠ 0 := fun e =>
  (isUnit_iff_digit_zero_ne_zero (p := p) (n := j) 1).1 isUnit_one (by simpa [reduceCoeffs] using DFunLike.congr_fun e d)

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : Orthogonal2 p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {ExpansionTermIndex auxSpace : Submodule (ZMod p) (CoordSpace p)} {d₀ d : ℕ}
include h hG
theorem fixedByInitialCoords_subspaceLiftSum (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d) : FixedByInitialCoords j d (subspaceLiftSum G ExpansionTermIndex d) := (submoduleValue_polar_fixed_gram_nonneg h hG hB).2.1
private theorem basis_up_polar_and_fixed (d : ℕ) : InFixedPolar (G.up (j + 1) (evenLinearForm (basisVector d))) ∧ Invariant2 (evenLinearForm (basisVector d : LevelVector p j)) (G.up (j + 1) (evenLinearForm (basisVector d))) :=
  have hSuccessorSpec := (hG.up_properties h j.le_succ).1
  ⟨hSuccessorSpec.outputNode _ (nondegenerate_of_nonzero_reduction (reduceCoeffs_basis_ne_zero d)), hSuccessorSpec.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_of_nonzero_reduction (reduceCoeffs_basis_ne_zero d))⟩

theorem gram_subspaceLiftSum_stable (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) {u : W.M.F} (hu : FixedByInitialCoords j d₀ u) (hd : d₀ ≤ d) :
    pairing2 (subspaceLiftSum G ExpansionTermIndex d) u = pairing2 (subspaceLiftSum G ExpansionTermIndex d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hB' := hB.trans (coordinate_space_mono hd)
    have hN := basis_up_polar_and_fixed h hG d
    have := (indep_product_formulas (indep_basis_of_not_mem d) hN.1 (x' := 0) (fun q _ => (inner_zero_left2 q).le) (by simpa using hN.1) hN.2
      (stabilizer_fixed_closed_subcone _).1.zero (fixedByInitialCoords_subspaceLiftSum h hG hB') (hu.mono hd)).2.1
    rw [submoduleValue_succ h hG hB', box_comm, ← ih]
    simpa using this

theorem box_lift_eq_of_coord_extension (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : auxSpace ≤ firstCoordsSubmodule p d₀) {u u' : W.M.F} (hu : FixedByInitialCoords j d₀ u) (hu' : FixedByInitialCoords j d₀ u')
    (e : subspaceLiftSum G ExpansionTermIndex d₀ ⊞₂ u = subspaceLiftSum G auxSpace d₀ ⊞₂ u') (hd : d₀ ≤ d) : subspaceLiftSum G ExpansionTermIndex d ⊞₂ u = subspaceLiftSum G auxSpace d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    have hN := basis_up_polar_and_fixed h hG d
    have step : ∀ {ExpansionTermIndex : Submodule (ZMod p) (CoordSpace p)} {u : W.M.F}, ExpansionTermIndex ≤ firstCoordsSubmodule p d₀ → FixedByInitialCoords j d₀ u →
        subspaceLiftSum G ExpansionTermIndex (d + 1) ⊞₂ u = G.up (j + 1) (evenLinearForm (basisVector d)) ⊞₂ (subspaceLiftSum G ExpansionTermIndex d ⊞₂ u) := fun hB hu => by
      have hB := hB.trans (coordinate_space_mono hd)
      rw [submoduleValue_succ h hG hB, (dist_box_and_assoc_of_indep (indep_basis_of_not_mem d) hN.1 hN.2 (fixedByInitialCoords_subspaceLiftSum h hG hB) (hu.mono hd)).2,
        box_comm (subspaceLiftSum G _ d)]
    rw [step hB hu, step hB' hu', ih]

theorem dist_subspaceLiftSum (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d) (hB' : auxSpace ≤ firstCoordsSubmodule p d) : dist (subspaceLiftSum G ExpansionTermIndex d) (subspaceLiftSum G auxSpace d) = √(subspaceDistSq ExpansionTermIndex auxSpace) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := subspaceLiftSum G ExpansionTermIndex d)), dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, (submoduleValue_gram_and_sup_inf h hG hB hB).1,
    (submoduleValue_gram_and_sup_inf h hG hB' hB').1, (submoduleValue_gram_and_sup_inf h hG hB hB').1, inf_idem, inf_idem, subspaceDistSq]
  congr 1
  ring
omit [W.IsDense] h hG in
theorem subspaceDistSq_nonneg (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d) (hB' : auxSpace ≤ firstCoordsSubmodule p d) : 0 ≤ subspaceDistSq ExpansionTermIndex auxSpace := by
  have : Module.Finite (ZMod p) ExpansionTermIndex := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) auxSpace := Submodule.finiteDimensional_of_le hB'
  have h₁ : (finrank (ZMod p) (ExpansionTermIndex ⊓ auxSpace : Submodule (ZMod p) (CoordSpace p)) : ℝ) ≤ finrank (ZMod p) ExpansionTermIndex :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_left)
  have h₂ : (finrank (ZMod p) (ExpansionTermIndex ⊓ auxSpace : Submodule (ZMod p) (CoordSpace p)) : ℝ) ≤ finrank (ZMod p) auxSpace :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_right)
  exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)

theorem gram_eq_mul_scale_of_le (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hd : d₀ ≤ d) : pairing2 (truncatedSum G d) (subspaceLiftSum G ExpansionTermIndex d₀) = d₀ * (j * dyadicScale η) := by
  rw [← submoduleValue_bot h hG, gram_subspaceLiftSum_stable h hG bot_le (fixedByInitialCoords_subspaceLiftSum h hG hB) hd, (submoduleValue_gram_and_sup_inf h hG bot_le hB).1]
  simp
theorem gram_base_box_lifts_add (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : auxSpace ≤ firstCoordsSubmodule p d₀) (hd : d₀ ≤ d) :
    pairing2 (truncatedSum G d) (subspaceLiftSum G ExpansionTermIndex d₀ ⊞₂ subspaceLiftSum G auxSpace d₀) = pairing2 (truncatedSum G d) (subspaceLiftSum G ExpansionTermIndex d₀) + pairing2 (truncatedSum G d) (subspaceLiftSum G auxSpace d₀) := by
  rw [gram_eq_mul_scale_of_le h hG hB hd, gram_eq_mul_scale_of_le h hG hB' hd, ← submoduleValue_bot h hG,
    gram_subspaceLiftSum_stable h hG bot_le ((fixedByInitialCoords_subspaceLiftSum h hG hB).box (fixedByInitialCoords_subspaceLiftSum h hG hB')) hd, submoduleValue_bot h hG, gram_pairs_add_base h hG hB hB',
    gram_eq_mul_scale_of_le h hG hB le_rfl, gram_eq_mul_scale_of_le h hG hB' le_rfl]
theorem box_disjoint_lifts_and_gram_add (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : auxSpace ≤ firstCoordsSubmodule p d₀) (linear_relation_descent : ExpansionTermIndex ⊓ auxSpace = ⊥) (hd : d₀ ≤ d) :
    subspaceLiftSum G ExpansionTermIndex d ⊞₂ subspaceLiftSum G auxSpace d₀ = subspaceLiftSum G (ExpansionTermIndex ⊔ auxSpace) d₀ ⊞₂ truncatedSum G d ∧
    pairing2 (truncatedSum G d) (subspaceLiftSum G ExpansionTermIndex d ⊞₂ subspaceLiftSum G auxSpace d₀) = pairing2 (truncatedSum G d) (subspaceLiftSum G ExpansionTermIndex d) + pairing2 (truncatedSum G d) (subspaceLiftSum G auxSpace d₀) := by
  have hS := sup_le hB hB'
  have e : subspaceLiftSum G ExpansionTermIndex d ⊞₂ subspaceLiftSum G auxSpace d₀ = truncatedSum G d ⊞₂ subspaceLiftSum G (ExpansionTermIndex ⊔ auxSpace) d₀ := by
    rw [← submoduleValue_bot h hG]
    exact box_lift_eq_of_coord_extension h hG hB bot_le (fixedByInitialCoords_subspaceLiftSum h hG hB') (fixedByInitialCoords_subspaceLiftSum h hG hS)
      (by rw [(submoduleValue_gram_and_sup_inf h hG hB hB').2, linear_relation_descent, box_comm]) hd
  have self : ∀ x w : W.M.F, pairing2 x (x ⊞₂ w) = pairing2 x x + pairing2 x w := fun x w => by
    rw [pairing2, dist_self_box, normOf_box_sq, inner_self]; ring
  refine ⟨e.trans (box_comm _ _), ?_⟩
  rw [e, self, gram_eq_mul_scale_of_le h hG hS hd, gram_eq_mul_scale_of_le h hG hB' hd, gram_eq_mul_scale_of_le h hG (hB.trans (coordinate_space_mono hd)) le_rfl]
  nth_rw 2 [← submoduleValue_bot h hG]
  rw [gram_eq_mul_scale_of_le h hG bot_le le_rfl]

omit [Fact p.Prime] h hG in
theorem supportedOn_one (d : ℕ) : finitaryLinearGroup.Support2 (1 : LinearGroup p j) d :=
  ⟨fun _ _ => rfl, fun _ hl => Finsupp.support_single_subset.trans (by simpa using hl)⟩
theorem correction_box_fullLift_eq_zero (d₀ : ℕ) : correctionSum D η l (1 : LinearGroup p j) d₀ ⊞₂ fullLiftSum G d₀ = 0 :=
  (box_comm _ _).trans (lift_opposite_polar_supported_cancels h hG (supportedOn_one d₀)).1
theorem cancelsAt_f_of_compatible (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hd : d₀ ≤ d) :
    Filtration2.CancelsOnSteps (fullLiftSum G d₀) (correctionSum D η l (1 : LinearGroup p j) d₀) (subspaceLiftSum G ExpansionTermIndex d) := (lift_opposite_polar_supported_cancels h hG (supportedOn_one d₀)).2.2.2.1 ExpansionTermIndex d hB hd
theorem orthogonal_correction_full_lift (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hd : d₀ ≤ d) : MetricCone.Orthogonal2 (correctionSum D η l (1 : LinearGroup p j) d₀) (fullLiftSum G d₀) (subspaceLiftSum G ExpansionTermIndex d) :=
  MetricCone.Orthogonal2.symm (((lift_opposite_polar_supported_cancels h hG (supportedOn_one d₀)).1.compatible_iff_inner_add_eq_zero _).1 (cancelsAt_f_of_compatible h hG hB hd))
theorem gram_lift_box_correction_add (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) (hB' : auxSpace ≤ firstCoordsSubmodule p d₀) (hd : d₀ ≤ d) :
    pairing2 (subspaceLiftSum G ExpansionTermIndex d) (subspaceLiftSum G auxSpace d₀ ⊞₂ correctionSum D η l (1 : LinearGroup p j) d₀) =
      pairing2 (subspaceLiftSum G ExpansionTermIndex d) (subspaceLiftSum G auxSpace d₀) + pairing2 (subspaceLiftSum G ExpansionTermIndex d) (correctionSum D η l (1 : LinearGroup p j) d₀) :=
  MetricCone.Orthogonal2.inner_box_left_of_compatible (correction_box_fullLift_eq_zero h hG d₀) (orthogonal_correction_full_lift h hG hB' le_rfl) (orthogonal_correction_full_lift h hG hB hd)
theorem gram_lift_corrected_eq_zero_of_le (hB : ExpansionTermIndex ≤ auxSpace) (hB' : auxSpace ≤ firstCoordsSubmodule p d₀) (hd : d₀ ≤ d) :
    pairing2 (subspaceLiftSum G ExpansionTermIndex d) (subspaceLiftSum G auxSpace d₀ ⊞₂ correctionSum D η l (1 : LinearGroup p j) d₀) = 0 := by
  have hA := hB.trans hB'
  have par : _ + _ = (0 : ℝ) := orthogonal_correction_full_lift h hG hA hd
  rw [fullLiftSum, gram_subspaceLiftSum_stable h hG hA (fixedByInitialCoords_subspaceLiftSum h hG le_rfl) hd, (submoduleValue_gram_and_sup_inf h hG hA le_rfl).1, inf_eq_left.2 hA] at par
  rw [gram_lift_box_correction_add h hG hA hB' hd, gram_subspaceLiftSum_stable h hG hA (fixedByInitialCoords_subspaceLiftSum h hG hB') hd, (submoduleValue_gram_and_sup_inf h hG hA hB').1, inf_eq_left.2 hB,
    add_comm, par]

end AuxiliaryTheory.PrimeCoordinates.FiltrationProfiles
