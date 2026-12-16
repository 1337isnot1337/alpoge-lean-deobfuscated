/- Reading edition
Studies lifted sums attached to subspaces of finitely supported vectors over ZMod p,
showing their Gram values stabilise, their distances equal a rank-based squared distance,
and orthogonality with correction terms holds.
-/

module

public import P.PrimeCoordinates.K.KernelLiftCandidateStabilityPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.InvariantAction

open MetricCone CompleteCATZeroSpace Module

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

theorem coordinate_space_mono {d d' : ℕ} (h : d ≤ d') : firstCoordsSubmodule p d ≤ firstCoordsSubmodule p d' := MixedLift.coordinate_space_mono h

theorem mem_firstCoords_iff_support {d : ℕ} {v : CoordSpace p} : v ∈ firstCoordsSubmodule p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset

theorem basis_mem_firstCoords {i d : ℕ} (h : i < d) : e p i ∈ firstCoordsSubmodule p d :=
  mem_firstCoords_iff_support.2 <| Finsupp.support_single_subset.trans <| by simpa using h

theorem eventually_mem_firstCoords (v : CoordSpace p) : ∀ᶠ d in atTop, v ∈ firstCoordsSubmodule p d :=
  eventually_atTop.2 ⟨v.support.sup id + 1, fun _ hd => mem_firstCoords_iff_support.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)⟩

instance instFiniteFirstCoords (d : ℕ) : Module.Finite (ZMod p) (firstCoordsSubmodule p d) := by
  rw [firstCoordsSubmodule, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)

theorem sup_ker_inf_firstCoords_eq {d : ℕ} {baseSubmodule : Submodule (ZMod p) (CoordSpace p)} (hB : baseSubmodule ≤ firstCoordsSubmodule p d) {φ : CoordDual p}
    {v : CoordSpace p} (hWitness : v ∈ baseSubmodule) (hφ : φ v ≠ 0) : baseSubmodule ⊔ LinearMap.ker φ ⊓ firstCoordsSubmodule p d = firstCoordsSubmodule p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  rw [show w = (φ w / φ v) • v + (w - (φ w / φ v) • v) by abel]
  refine Submodule.add_mem_sup (baseSubmodule.smul_mem _ hWitness)
    (Submodule.mem_inf.2 ⟨?_, Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (hB hWitness))⟩)
  simp [LinearMap.mem_ker, hφ]

def logDistanceSq (baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)) : ℝ :=
  (finrank (ZMod p) baseSubmodule + finrank (ZMod p) otherSubmodule -
    2 * finrank (ZMod p) (baseSubmodule ⊓ otherSubmodule : Submodule (ZMod p) (CoordSpace p))) * Real.log p

abbrev FixedByInitialCoords (j d : ℕ) (u : W.M.F) : Prop := Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) u

theorem FixedByInitialCoords.mono {d d' : ℕ} {u : W.M.F} (h : FixedByInitialCoords j d u) (hd : d ≤ d') : FixedByInitialCoords j d' u :=
  Invariant2.mono h <| MixedLift.pair_index_mutual_dependence fun _ _ e => funext fun n =>
    e n (Finset.image_subset_image (Finset.range_mono hd) n.2)

theorem FixedByInitialCoords.box {d : ℕ} {u u' : W.M.F} (h : FixedByInitialCoords j d u) (h' : FixedByInitialCoords j d u') :
    FixedByInitialCoords j d (u ⊞₂ u') := fun g hg => by rw [smul_box2, h g hg, h' g hg]

omit [Fact p.Prime] in
theorem indep_basis_of_not_mem (d : ℕ) : Indep (evenLinearForm (basisVector d : LevelVector p j)) (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) :=
  indep_of_disjoint_supports (MixedLift.tripleForm_dependsOn_image evenEmbedding Finsupp.support_single_subset)
    (MixedLift.restrict_dependsOn _)
    (MixedLift.pairIndexImage_disjoint (s := {d}) (t := Finset.range d) (by simp))

theorem reduceCoeffs_basis_ne_zero (d : ℕ) : reduceCoeffs (basisVector d : LevelVector p j) ≠ 0 := by
  rw [MixedLift.reduce_coeffs_basis]; exact Finsupp.single_ne_zero.2 one_ne_zero

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)} {d₀ d : ℕ}

include h hG

theorem fixedByInitialCoords_subspaceLiftSum (hB : baseSubmodule ≤ firstCoordsSubmodule p d) : FixedByInitialCoords j d (subspaceLiftSum G baseSubmodule d) := (submoduleValue_polar_fixed_gram_nonneg h hG hB).2.1

private theorem subspaceLiftSum_succ_step (hB : baseSubmodule ≤ firstCoordsSubmodule p d) {u : W.M.F} (hu : FixedByInitialCoords j d u) :
    pairing2 (subspaceLiftSum G baseSubmodule (d + 1)) u = pairing2 (subspaceLiftSum G baseSubmodule d) u ∧
      subspaceLiftSum G baseSubmodule (d + 1) ⊞₂ u = G.up (j + 1) (evenLinearForm (basisVector d)) ⊞₂ (subspaceLiftSum G baseSubmodule d ⊞₂ u) := by
  have read := (hG.up_properties h j.le_succ).1
  have hN : InFixedPolar (G.up (j + 1) (evenLinearForm (basisVector d))) := read.outputNode _ (MixedLift.generator_form_nondegenerate 1 d)
  have := indep_product_formulas (indep_basis_of_not_mem d) hN (fun q _ => (gram_zero_left4 q).le) (by rwa [box_zero])
    (read.eqv.perm_apply_eq_of_fixes_torsion (MixedLift.generator_form_nondegenerate 1 d)) (fun g _ => action_zero g) (fixedByInitialCoords_subspaceLiftSum h hG hB) hu
  rw [zero_box, inner_zero_right2, zero_add, box_zero] at this
  rw [submoduleValue_succ h hG hB, box_comm (subspaceLiftSum G baseSubmodule d)]
  exact this.2

theorem gram_subspaceLiftSum_stable (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) {u : W.M.F} (hu : FixedByInitialCoords j d₀ u) (hd : d₀ ≤ d) :
    pairing2 (subspaceLiftSum G baseSubmodule d) u = pairing2 (subspaceLiftSum G baseSubmodule d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih => rw [(subspaceLiftSum_succ_step h hG (hB.trans (coordinate_space_mono hd)) (FixedByInitialCoords.mono hu hd)).1, ih]

theorem box_lift_eq_of_coord_extension (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) {u u' : W.M.F} (hu : FixedByInitialCoords j d₀ u)
    (hu' : FixedByInitialCoords j d₀ u') (e : subspaceLiftSum G baseSubmodule d₀ ⊞₂ u = subspaceLiftSum G otherSubmodule d₀ ⊞₂ u') (hd : d₀ ≤ d) :
    subspaceLiftSum G baseSubmodule d ⊞₂ u = subspaceLiftSum G otherSubmodule d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    rw [(subspaceLiftSum_succ_step h hG (hB.trans (coordinate_space_mono hd)) (FixedByInitialCoords.mono hu hd)).2,
      (subspaceLiftSum_succ_step h hG (hB'.trans (coordinate_space_mono hd)) (FixedByInitialCoords.mono hu' hd)).2, ih]

theorem dist_subspaceLiftSum (hB : baseSubmodule ≤ firstCoordsSubmodule p d) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d) :
    dist (subspaceLiftSum G baseSubmodule d) (subspaceLiftSum G otherSubmodule d) = √(logDistanceSq baseSubmodule otherSubmodule) := by
  have h1 := (submoduleValue_gram_and_sup_inf h hG hB hB').1
  have h2 := (submoduleValue_gram_and_sup_inf h hG hB hB).1
  have h3 := (submoduleValue_gram_and_sup_inf h hG hB' hB').1
  rw [AuxiliaryTheory.MetricCone.inner_self, inf_idem] at h2 h3
  rw [pairing2] at h1
  have e : dist (subspaceLiftSum G baseSubmodule d) (subspaceLiftSum G otherSubmodule d) ^ 2 = logDistanceSq baseSubmodule otherSubmodule := by
    rw [logDistanceSq]; linear_combination h2 + h3 - 2 * h1
  rw [← e, Real.sqrt_sq dist_nonneg]

omit [W.IsDense] h hG in
theorem subspaceDistSq_nonneg (hB : baseSubmodule ≤ firstCoordsSubmodule p d) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d) : 0 ≤ logDistanceSq baseSubmodule otherSubmodule := by
  have := Submodule.finiteDimensional_of_le hB
  have := Submodule.finiteDimensional_of_le hB'
  have f1 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_left : baseSubmodule ⊓ otherSubmodule ≤ baseSubmodule))
  have f2 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_right : baseSubmodule ⊓ otherSubmodule ≤ otherSubmodule))
  refine mul_nonneg ?_ (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  linarith

theorem gram_eq_mul_scale_of_le (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hd : d₀ ≤ d) :
    pairing2 (truncatedSum G d) (subspaceLiftSum G baseSubmodule d₀) = d₀ * (j * dyadicScale η) := by
  rw [← submoduleValue_bot h hG, gram_subspaceLiftSum_stable h hG bot_le (fixedByInitialCoords_subspaceLiftSum h hG hB) hd, (submoduleValue_gram_and_sup_inf h hG bot_le hB).1,
    bot_inf_eq, finrank_bot]
  simp

theorem gram_base_box_lifts_add (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) (hd : d₀ ≤ d) :
    pairing2 (truncatedSum G d) (subspaceLiftSum G baseSubmodule d₀ ⊞₂ subspaceLiftSum G otherSubmodule d₀) =
      pairing2 (truncatedSum G d) (subspaceLiftSum G baseSubmodule d₀) + pairing2 (truncatedSum G d) (subspaceLiftSum G otherSubmodule d₀) := by
  rw [← submoduleValue_bot h hG, gram_subspaceLiftSum_stable h hG bot_le (FixedByInitialCoords.box (fixedByInitialCoords_subspaceLiftSum h hG hB) (fixedByInitialCoords_subspaceLiftSum h hG hB')) hd,
    gram_subspaceLiftSum_stable h hG bot_le (fixedByInitialCoords_subspaceLiftSum h hG hB) hd, gram_subspaceLiftSum_stable h hG bot_le (fixedByInitialCoords_subspaceLiftSum h hG hB') hd, submoduleValue_bot h hG]
  exact gram_pairs_add_base h hG hB hB'

theorem box_disjoint_lifts_and_gram_add (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) (hInfEqBot : baseSubmodule ⊓ otherSubmodule = ⊥)
    (hd : d₀ ≤ d) : subspaceLiftSum G baseSubmodule d ⊞₂ subspaceLiftSum G otherSubmodule d₀ = subspaceLiftSum G (baseSubmodule ⊔ otherSubmodule) d₀ ⊞₂ truncatedSum G d ∧
    pairing2 (truncatedSum G d) (subspaceLiftSum G baseSubmodule d ⊞₂ subspaceLiftSum G otherSubmodule d₀) =
      pairing2 (truncatedSum G d) (subspaceLiftSum G baseSubmodule d) + pairing2 (truncatedSum G d) (subspaceLiftSum G otherSubmodule d₀) := by
  have one : subspaceLiftSum G baseSubmodule d ⊞₂ subspaceLiftSum G otherSubmodule d₀ = subspaceLiftSum G (baseSubmodule ⊔ otherSubmodule) d₀ ⊞₂ truncatedSum G d := by
    induction d, hd using Nat.le_induction with
    | base => rw [(submoduleValue_gram_and_sup_inf h hG hB hB').2, hInfEqBot, submoduleValue_bot h hG]
    | succ d hd ih =>
      rw [← submoduleValue_bot h hG] at ih ⊢
      rw [(subspaceLiftSum_succ_step h hG (hB.trans (coordinate_space_mono hd)) (FixedByInitialCoords.mono (fixedByInitialCoords_subspaceLiftSum h hG hB') hd)).2, ih,
        box_comm (subspaceLiftSum G (baseSubmodule ⊔ otherSubmodule) d₀) (subspaceLiftSum G ⊥ (d + 1)),
        (subspaceLiftSum_succ_step h hG bot_le (FixedByInitialCoords.mono (fixedByInitialCoords_subspaceLiftSum h hG (sup_le hB hB')) hd)).2,
        box_comm (subspaceLiftSum G ⊥ d)]
  refine ⟨one, ?_⟩
  have bs : ∀ x y : W.M.F, pairing2 x (x ⊞₂ y) = norm2 x ^ 2 + pairing2 x y := fun x y => by
    rw [pairing2, dist_self_box, normOf_box_sq]; ring
  rw [one, box_comm, bs, ← AuxiliaryTheory.MetricCone.inner_self, ← submoduleValue_bot h hG,
    (submoduleValue_gram_and_sup_inf h hG bot_le bot_le).1, (submoduleValue_gram_and_sup_inf h hG bot_le (hB.trans (coordinate_space_mono hd))).1, submoduleValue_bot h hG,
    gram_eq_mul_scale_of_le h hG (sup_le hB hB') hd, gram_eq_mul_scale_of_le h hG hB' hd, bot_inf_eq, bot_inf_eq]

omit [Fact p.Prime] h hG in
theorem supportedOn_one (d : ℕ) : finitaryLinearGroup.Support2 (1 : LinearGroup p j) d := MixedLift.one_supported_in_range d

theorem correction_box_fullLift_eq_zero (d₀ : ℕ) : correctionSum D η l (1 : LinearGroup p j) d₀ ⊞₂ fullLiftSum G d₀ = 0 :=
  (box_comm _ _).trans (lift_opposite_polar_supported_cancels h hG (MixedLift.one_supported_in_range d₀)).1

theorem cancelsOnSteps_correction (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hd : d₀ ≤ d) :
    Filtration2.CancelsOnSteps (fullLiftSum G d₀) (correctionSum D η l (1 : LinearGroup p j) d₀) (subspaceLiftSum G baseSubmodule d) :=
  (lift_opposite_polar_supported_cancels h hG (MixedLift.one_supported_in_range d₀)).2.2.2.1 baseSubmodule d hB hd

theorem orthogonal_correction_lift (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hd : d₀ ≤ d) :
    MetricCone.Orthogonal2 (correctionSum D η l (1 : LinearGroup p j) d₀) (fullLiftSum G d₀) (subspaceLiftSum G baseSubmodule d) :=
  ((lift_opposite_polar_supported_cancels h hG (MixedLift.one_supported_in_range d₀)).1.compatible_iff_params_ok.1 (cancelsOnSteps_correction h hG hB hd)).symm

theorem gram_lift_box_correction_add (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) (hd : d₀ ≤ d) :
    pairing2 (subspaceLiftSum G baseSubmodule d) (subspaceLiftSum G otherSubmodule d₀ ⊞₂ correctionSum D η l (1 : LinearGroup p j) d₀) =
      pairing2 (subspaceLiftSum G baseSubmodule d) (subspaceLiftSum G otherSubmodule d₀) + pairing2 (subspaceLiftSum G baseSubmodule d) (correctionSum D η l (1 : LinearGroup p j) d₀) :=
  (lift_opposite_polar_supported_cancels h hG (MixedLift.one_supported_in_range d₀)).1.symm.inner_box_left_of_compatible (cancelsOnSteps_correction h hG hB' le_rfl).symm
    (cancelsOnSteps_correction h hG hB hd).symm

theorem gram_lift_corrected_eq_zero_of_le (hB : baseSubmodule ≤ otherSubmodule) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d₀) (hd : d₀ ≤ d) :
    pairing2 (subspaceLiftSum G baseSubmodule d) (subspaceLiftSum G otherSubmodule d₀ ⊞₂ correctionSum D η l (1 : LinearGroup p j) d₀) = 0 := by
  have hB₀ := hB.trans hB'
  have par : pairing2 (subspaceLiftSum G baseSubmodule d) (correctionSum D η l (1 : LinearGroup p j) d₀) + pairing2 (subspaceLiftSum G baseSubmodule d) (fullLiftSum G d₀) = 0 :=
    orthogonal_correction_lift h hG hB₀ hd
  rw [gram_lift_box_correction_add h hG hB₀ hB' hd, gram_subspaceLiftSum_stable h hG hB₀ (fixedByInitialCoords_subspaceLiftSum h hG hB') hd,
    eq_neg_of_add_eq_zero_left par, fullLiftSum, gram_subspaceLiftSum_stable h hG hB₀ (fixedByInitialCoords_subspaceLiftSum h hG le_rfl) hd,
    (submoduleValue_gram_and_sup_inf h hG hB₀ hB').1, (submoduleValue_gram_and_sup_inf h hG hB₀ le_rfl).1, inf_eq_left.2 hB, inf_eq_left.2 hB₀]
  ring

end AuxiliaryTheory.PrimeCoordinates.InvariantAction
