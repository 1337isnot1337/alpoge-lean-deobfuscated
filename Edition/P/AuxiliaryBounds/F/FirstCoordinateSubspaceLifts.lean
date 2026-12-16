/- Reading edition
Studies submodules supported on first coordinates, a log-rank distance between subspaces,
and lifts of subspaces, proving stabilization in depth, additivity of pairings and the
distance formula √ of rank discrepancy.
-/

module

public import P.AuxiliaryBounds.F.FunctionalElementCutoffIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InvariantAction
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace Module

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

theorem firstCoordsSubmodule_mono {d d' : ℕ} (h : d ≤ d') : initialCoordSubspace p d ≤ initialCoordSubspace p d' := MixedLift.firstCoordsSubmodule_mono h

theorem mem_firstCoordsSubmodule_iff {d : ℕ} {v : CoordSpace p} : v ∈ initialCoordSubspace p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset

theorem single_mem_firstCoordsSubmodule {i d : ℕ} (h : i < d) : e p i ∈ initialCoordSubspace p d :=
  mem_firstCoordsSubmodule_iff.2 <| Finsupp.support_single_subset.trans <| by simpa using h

theorem eventually_mem_firstCoordsSubmodule (v : CoordSpace p) : ∀ᶠ d in atTop, v ∈ initialCoordSubspace p d :=
  eventually_atTop.2 ⟨v.support.sup id + 1, fun _ hd => mem_firstCoordsSubmodule_iff.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)⟩

instance instFiniteFirstCoords (d : ℕ) : Module.Finite (ZMod p) (initialCoordSubspace p d) := by
  rw [initialCoordSubspace, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)

theorem sup_ker_inf_eq {d : ℕ} {baseSubmodule : Submodule (ZMod p) (CoordSpace p)} (hB : baseSubmodule ≤ initialCoordSubspace p d) {φ : CoordDual p}
    {v : CoordSpace p} (hWitness : v ∈ baseSubmodule) (hφ : φ v ≠ 0) : baseSubmodule ⊔ LinearMap.ker φ ⊓ initialCoordSubspace p d = initialCoordSubspace p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  rw [show w = (φ w / φ v) • v + (w - (φ w / φ v) • v) by abel]
  refine Submodule.add_mem_sup (baseSubmodule.smul_mem _ hWitness)
    (Submodule.mem_inf.2 ⟨?_, Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (hB hWitness))⟩)
  simp [LinearMap.mem_ker, hφ]

def logDistanceSq2 (baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)) : ℝ :=
  (finrank (ZMod p) baseSubmodule + finrank (ZMod p) otherSubmodule -
    2 * finrank (ZMod p) (baseSubmodule ⊓ otherSubmodule : Submodule (ZMod p) (CoordSpace p))) * Real.log p

abbrev FixedByInitialCoords (j d : ℕ) (u : W.M.F) : Prop := Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) u

theorem FixedByInitialCoords.mono {d d' : ℕ} {u : W.M.F} (h : FixedByInitialCoords j d u) (hd : d ≤ d') : FixedByInitialCoords j d' u :=
  Invariant2.mono h <| MixedLift.pair_index_mutual_dependence fun _ _ e => funext fun n =>
    e n (Finset.image_subset_image (Finset.range_mono hd) n.2)

theorem FixedByInitialCoords.box {d : ℕ} {u u' : W.M.F} (h : FixedByInitialCoords j d u) (h' : FixedByInitialCoords j d u') :
    FixedByInitialCoords j d (u ⊞₂ u') := fun g hg => by rw [smul_box2, h g hg, h' g hg]

omit [Fact p.Prime] in
theorem indep_evenLinearForm_basisVector (d : ℕ) : Indep (evenForm (basisVector d : PrimePowerCoordSpace p j)) (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) :=
  indep_of_disjoint_supports (MixedLift.triple_form_depends_on_digit_indices evenEmbedding Finsupp.support_single_subset)
    (MixedLift.restrict_dependsOn _)
    (MixedLift.disjoint_digit_indices (s := {d}) (t := Finset.range d) (by simp))

theorem reduceCoeffs_basis_ne_zero (d : ℕ) : reduceCoeffs (basisVector d : PrimePowerCoordSpace p j) ≠ 0 := by
  rw [MixedLift.reduce_coeffs_basis]; exact Finsupp.single_ne_zero.2 one_ne_zero

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) {G : DigitFamily W j} (hG : Good D η l j G)
  {baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)} {d₀ d : ℕ}

include h hG

theorem fixedByInitial_subspaceLiftSum (hB : baseSubmodule ≤ initialCoordSubspace p d) : FixedByInitialCoords j d (levelContribution G baseSubmodule d) := (subspace_lift_sum_polar_fixed_gram_nonneg h hG hB).2.1

private theorem gram_subspaceLiftSum_succ (hB : baseSubmodule ≤ initialCoordSubspace p d) {u : W.M.F} (hu : FixedByInitialCoords j d u) :
    pairing2 (levelContribution G baseSubmodule (d + 1)) u = pairing2 (levelContribution G baseSubmodule d) u ∧
      levelContribution G baseSubmodule (d + 1) ⊞₂ u = G.up (j + 1) (evenForm (basisVector d)) ⊞₂ (levelContribution G baseSubmodule d ⊞₂ u) := by
  have read := (hG.up_properties_of_le h j.le_succ).1
  have hN : InFixedPolar (G.up (j + 1) (evenForm (basisVector d))) := read.outputNode _ (MixedLift.nondegenerate_even_linear_form_survives2 1 d)
  have := indep_product_formulas (indep_evenLinearForm_basisVector d) hN (fun q _ => (gram_zero_left4 q).le) (by rwa [box_zero])
    (read.eqv.perm_apply_eq_of_fixes_torsion (MixedLift.nondegenerate_even_linear_form_survives2 1 d)) (fun g _ => action_zero g) (fixedByInitial_subspaceLiftSum h hG hB) hu
  rw [zero_box, inner_zero_right2, zero_add, box_zero] at this
  rw [subspace_lift_sum_succ h hG hB, box_comm (levelContribution G baseSubmodule d)]
  exact this.2

theorem gram_subspaceLiftSum_of_le (hB : baseSubmodule ≤ initialCoordSubspace p d₀) {u : W.M.F} (hu : FixedByInitialCoords j d₀ u) (hd : d₀ ≤ d) :
    pairing2 (levelContribution G baseSubmodule d) u = pairing2 (levelContribution G baseSubmodule d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih => rw [(gram_subspaceLiftSum_succ h hG (hB.trans (firstCoordsSubmodule_mono hd)) (FixedByInitialCoords.mono hu hd)).1, ih]

theorem subspaceLiftSum_box_ext_of_le (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) {u u' : W.M.F} (hu : FixedByInitialCoords j d₀ u)
    (hu' : FixedByInitialCoords j d₀ u') (e : levelContribution G baseSubmodule d₀ ⊞₂ u = levelContribution G otherSubmodule d₀ ⊞₂ u') (hd : d₀ ≤ d) :
    levelContribution G baseSubmodule d ⊞₂ u = levelContribution G otherSubmodule d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    rw [(gram_subspaceLiftSum_succ h hG (hB.trans (firstCoordsSubmodule_mono hd)) (FixedByInitialCoords.mono hu hd)).2,
      (gram_subspaceLiftSum_succ h hG (hB'.trans (firstCoordsSubmodule_mono hd)) (FixedByInitialCoords.mono hu' hd)).2, ih]

theorem dist_subspaceLiftSum (hB : baseSubmodule ≤ initialCoordSubspace p d) (hB' : otherSubmodule ≤ initialCoordSubspace p d) :
    dist (levelContribution G baseSubmodule d) (levelContribution G otherSubmodule d) = √(logDistanceSq2 baseSubmodule otherSubmodule) := by
  have h1 := (gram_and_add_subspace_lift_sums h hG hB hB').1
  have h2 := (gram_and_add_subspace_lift_sums h hG hB hB).1
  have h3 := (gram_and_add_subspace_lift_sums h hG hB' hB').1
  rw [AuxiliaryTheory.MetricCone.inner_self, inf_idem] at h2 h3
  rw [pairing2] at h1
  have e : dist (levelContribution G baseSubmodule d) (levelContribution G otherSubmodule d) ^ 2 = logDistanceSq2 baseSubmodule otherSubmodule := by
    rw [logDistanceSq2]; linear_combination h2 + h3 - 2 * h1
  rw [← e, Real.sqrt_sq dist_nonneg]

omit [W.IsDense] h hG in
theorem subspaceDistSq_nonneg (hB : baseSubmodule ≤ initialCoordSubspace p d) (hB' : otherSubmodule ≤ initialCoordSubspace p d) : 0 ≤ logDistanceSq2 baseSubmodule otherSubmodule := by
  have := Submodule.finiteDimensional_of_le hB
  have := Submodule.finiteDimensional_of_le hB'
  have f1 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_left : baseSubmodule ⊓ otherSubmodule ≤ baseSubmodule))
  have f2 := (Nat.cast_le (α := ℝ)).2 (Submodule.finrank_mono (inf_le_right : baseSubmodule ⊓ otherSubmodule ≤ otherSubmodule))
  refine mul_nonneg ?_ (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  linarith

theorem gram_oppositePairs_subspaceLiftSum (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hd : d₀ ≤ d) :
    pairing2 (initialLiftSum G d) (levelContribution G baseSubmodule d₀) = d₀ * (j * logWindowWidth η) := by
  rw [← subspace_lift_sum_bot h hG, gram_subspaceLiftSum_of_le h hG bot_le (fixedByInitial_subspaceLiftSum h hG hB) hd, (gram_and_add_subspace_lift_sums h hG bot_le hB).1,
    bot_inf_eq, finrank_bot]
  simp

theorem gram_oppositePairs_box (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) (hd : d₀ ≤ d) :
    pairing2 (initialLiftSum G d) (levelContribution G baseSubmodule d₀ ⊞₂ levelContribution G otherSubmodule d₀) =
      pairing2 (initialLiftSum G d) (levelContribution G baseSubmodule d₀) + pairing2 (initialLiftSum G d) (levelContribution G otherSubmodule d₀) := by
  rw [← subspace_lift_sum_bot h hG, gram_subspaceLiftSum_of_le h hG bot_le (FixedByInitialCoords.box (fixedByInitial_subspaceLiftSum h hG hB) (fixedByInitial_subspaceLiftSum h hG hB')) hd,
    gram_subspaceLiftSum_of_le h hG bot_le (fixedByInitial_subspaceLiftSum h hG hB) hd, gram_subspaceLiftSum_of_le h hG bot_le (fixedByInitial_subspaceLiftSum h hG hB') hd, subspace_lift_sum_bot h hG]
  exact gram_subspace_lift_sum_add h hG hB hB'

theorem subspaceLiftSum_box_of_disjoint (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) (hInfEqBot : baseSubmodule ⊓ otherSubmodule = ⊥)
    (hd : d₀ ≤ d) : levelContribution G baseSubmodule d ⊞₂ levelContribution G otherSubmodule d₀ = levelContribution G (baseSubmodule ⊔ otherSubmodule) d₀ ⊞₂ initialLiftSum G d ∧
    pairing2 (initialLiftSum G d) (levelContribution G baseSubmodule d ⊞₂ levelContribution G otherSubmodule d₀) =
      pairing2 (initialLiftSum G d) (levelContribution G baseSubmodule d) + pairing2 (initialLiftSum G d) (levelContribution G otherSubmodule d₀) := by
  have one : levelContribution G baseSubmodule d ⊞₂ levelContribution G otherSubmodule d₀ = levelContribution G (baseSubmodule ⊔ otherSubmodule) d₀ ⊞₂ initialLiftSum G d := by
    induction d, hd using Nat.le_induction with
    | base => rw [(gram_and_add_subspace_lift_sums h hG hB hB').2, hInfEqBot, subspace_lift_sum_bot h hG]
    | succ d hd ih =>
      rw [← subspace_lift_sum_bot h hG] at ih ⊢
      rw [(gram_subspaceLiftSum_succ h hG (hB.trans (firstCoordsSubmodule_mono hd)) (FixedByInitialCoords.mono (fixedByInitial_subspaceLiftSum h hG hB') hd)).2, ih,
        box_comm (levelContribution G (baseSubmodule ⊔ otherSubmodule) d₀) (levelContribution G ⊥ (d + 1)),
        (gram_subspaceLiftSum_succ h hG bot_le (FixedByInitialCoords.mono (fixedByInitial_subspaceLiftSum h hG (sup_le hB hB')) hd)).2,
        box_comm (levelContribution G ⊥ d)]
  refine ⟨one, ?_⟩
  have bs : ∀ x y : W.M.F, pairing2 x (x ⊞₂ y) = norm2 x ^ 2 + pairing2 x y := fun x y => by
    rw [pairing2, dist_self_box, normOf_box_sq]; ring
  rw [one, box_comm, bs, ← AuxiliaryTheory.MetricCone.inner_self, ← subspace_lift_sum_bot h hG,
    (gram_and_add_subspace_lift_sums h hG bot_le bot_le).1, (gram_and_add_subspace_lift_sums h hG bot_le (hB.trans (firstCoordsSubmodule_mono hd))).1, subspace_lift_sum_bot h hG,
    gram_oppositePairs_subspaceLiftSum h hG (sup_le hB hB') hd, gram_oppositePairs_subspaceLiftSum h hG hB' hd, bot_inf_eq, bot_inf_eq]

omit [Fact p.Prime] h hG in
theorem supportedOn_one (d : ℕ) : finitaryLinearGroup.Support2 (1 : LinearGroup p j) d := MixedLift.one_supported_in_range d

theorem correction_box_fullLiftSum_eq_zero (d₀ : ℕ) : oppositeLiftSum D η l (1 : LinearGroup p j) d₀ ⊞₂ fullSubspaceLiftSum G d₀ = 0 :=
  (box_comm _ _).trans (opposite_lift_sum_properties h hG (MixedLift.one_supported_in_range d₀)).1

theorem cancelsOnSteps_correction (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hd : d₀ ≤ d) :
    Filtration2.CancelsOnSteps (fullSubspaceLiftSum G d₀) (oppositeLiftSum D η l (1 : LinearGroup p j) d₀) (levelContribution G baseSubmodule d) :=
  (opposite_lift_sum_properties h hG (MixedLift.one_supported_in_range d₀)).2.2.2.1 baseSubmodule d hB hd

theorem orthogonal_correction_lift (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hd : d₀ ≤ d) :
    MetricCone.Orthogonal2 (oppositeLiftSum D η l (1 : LinearGroup p j) d₀) (fullSubspaceLiftSum G d₀) (levelContribution G baseSubmodule d) :=
  ((opposite_lift_sum_properties h hG (MixedLift.one_supported_in_range d₀)).1.compatible_iff_params_ok.1 (cancelsOnSteps_correction h hG hB hd)).symm

theorem gram_subspaceLiftSum_box_correction (hB : baseSubmodule ≤ initialCoordSubspace p d₀) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) (hd : d₀ ≤ d) :
    pairing2 (levelContribution G baseSubmodule d) (levelContribution G otherSubmodule d₀ ⊞₂ oppositeLiftSum D η l (1 : LinearGroup p j) d₀) =
      pairing2 (levelContribution G baseSubmodule d) (levelContribution G otherSubmodule d₀) + pairing2 (levelContribution G baseSubmodule d) (oppositeLiftSum D η l (1 : LinearGroup p j) d₀) :=
  (opposite_lift_sum_properties h hG (MixedLift.one_supported_in_range d₀)).1.symm.inner_box_left_of_compatible (cancelsOnSteps_correction h hG hB' le_rfl).symm
    (cancelsOnSteps_correction h hG hB hd).symm

theorem gram_subspaceLiftSum_of_le_eq_zero (hB : baseSubmodule ≤ otherSubmodule) (hB' : otherSubmodule ≤ initialCoordSubspace p d₀) (hd : d₀ ≤ d) :
    pairing2 (levelContribution G baseSubmodule d) (levelContribution G otherSubmodule d₀ ⊞₂ oppositeLiftSum D η l (1 : LinearGroup p j) d₀) = 0 := by
  have hB₀ := hB.trans hB'
  have par : pairing2 (levelContribution G baseSubmodule d) (oppositeLiftSum D η l (1 : LinearGroup p j) d₀) + pairing2 (levelContribution G baseSubmodule d) (fullSubspaceLiftSum G d₀) = 0 :=
    orthogonal_correction_lift h hG hB₀ hd
  rw [gram_subspaceLiftSum_box_correction h hG hB₀ hB' hd, gram_subspaceLiftSum_of_le h hG hB₀ (fixedByInitial_subspaceLiftSum h hG hB') hd,
    eq_neg_of_add_eq_zero_left par, fullSubspaceLiftSum, gram_subspaceLiftSum_of_le h hG hB₀ (fixedByInitial_subspaceLiftSum h hG le_rfl) hd,
    (gram_and_add_subspace_lift_sums h hG hB₀ hB').1, (gram_and_add_subspace_lift_sums h hG hB₀ le_rfl).1, inf_eq_left.2 hB, inf_eq_left.2 hB₀]
  ring

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InvariantAction
