/- Reading edition
Studies the labellings E1 + sE2, proving nondegeneracy, independence and equivariance,
defines the cut built from interpolation at three sample points, and bounds its
displacement under group action using a parameter bounds structure.
-/

module

public import P.AuxiliaryBounds.T.TowerShiftBoundStructures
public import P.AuxiliaryBounds.I.IntegerFibreInterpolationEstimates
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
export _root_.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions (EntropyBound box_interchange_of_indep dist_box_le_left dist_smul_proj_le_of_same_fibers exists_rename_add_independent exists_rename_add_independent_pair)
export _root_.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions (fixed_box fixed_proj fixed_smul norm_box_le_add norm_le_sqrt_log_card dist_proj_le2)
export _root_.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions (proj_pair_box_of_indep rename_eq_of_factors_through)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (invariantPart_and_polar_box_of_indep stabilizer_fixed_closed_subcone weight_cut_box_defect_le weight_cut_preserves_fixed dist_weight_cut_le exists_nondegenerate_indep)
export _root_.AuxiliaryTheory.PrimeCoordinates (smul_weight_cut fixedProj stabilizer_proj_eq_of_mutual_dep pair_proj_box_of_indep)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
export _root_.AuxiliaryTheory.PrimeCoordinates.Uniform2 (H)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace TowerApproximation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ Δ : Type}

namespace EquivariantPartitions
open _root_.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
section lineFamilyEstimates
variable {m : ℕ} [NeZero m] {E₁ E₂ : SampleDomain → ZMod m}

omit [NeZero m] in
theorem linear_combo_determined_by {Z : SampleDomain → Δ} (h₁ : determinedBy E₁ Z) (h₂ : determinedBy E₂ Z) (s : ℤ) :
    determinedBy (scaledCombination E₁ E₂ s) Z := by
  intro ω ω' h
  simp only [scaledCombination, h₁ ω ω' h, h₂ ω ω' h]

theorem nondegenerate_line_point_pair (h : Uniform2 (pair2 E₁ E₂)) (s : ℤ) : Uniform2 (pair2 (scaledCombination E₁ E₂ s) E₂) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
    { toFun := fun a => (a.1 + (s : ZMod m) * a.2, a.2)
      invFun := fun a => (a.1 - (s : ZMod m) * a.2, a.2)
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  exact Locality.nondegenerate_comp_equiv h e

omit [NeZero m] in
theorem indep_pair_linear_combo {Z : SampleDomain → Δ} (h : Indep (pair2 E₁ E₂) Z) (s : ℤ) :
    Indep (pair2 (scaledCombination E₁ E₂ s) E₂) Z :=
  h.mono (pair_determinedBy_restrict_union (linear_combo_determined_by (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) s) (snd_factors_through_pair _ _)) (factors_through_self Z)

omit [NeZero m] in
theorem linear_combo_add (V₁ V₂ : SampleDomain → ZMod m) (s : ℤ) : scaledCombination (fun ω => E₁ ω + V₁ ω) (fun ω => E₂ ω + V₂ ω) s =
    fun ω => scaledCombination E₁ E₂ s ω + scaledCombination V₁ V₂ s ω := by
  funext ω
  simp only [scaledCombination]
  ring

omit [NeZero m] in
theorem rename_linear_combo (g : RenamingGroup) (s : ℤ) : rename2 g (scaledCombination E₁ E₂ s) = scaledCombination (rename2 g E₁) (rename2 g E₂) s := rfl

end lineFamilyEstimates

abbrev cutInterpAtSix (θ : ℝ≥0) (y : Fin 3 → W.M.F) : W.M.F := cut2 W θ (hDataZ p (fun v => (interpolationNodes v : ℤ)) y 6)
variable [W.IsDense] (hp : 7 ≤ p)
include hp
theorem fixed_by_stabilizer_cut_interp_at_six {Z : SampleDomain → Γ} (hDataZ : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, Invariant2 Z (y v)) (θ : ℝ≥0) :
    Invariant2 Z (cutInterpAtSix θ y) :=
  weight_cut_preserves_fixed hDataZ (fixed_by_stabilizer_fibre_interp_int (injective_cast_interpolation_nodes hp) hy 6) θ

theorem smul_cut_interp_at_six {Z : SampleDomain → Γ} (hDataZ : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, Invariant2 Z (y v))
    (θ : ℝ≥0) (g : RenamingGroup) : g • cutInterpAtSix θ y = cutInterpAtSix θ fun v => g • y v := by
  rw [cutInterpAtSix, smul_weight_cut g ((fixed_by_stabilizer_fibre_interp_int (injective_cast_interpolation_nodes hp) hy 6).fixed_by_finite_coord_stabilizer hDataZ), smul_fibre_interp_int (injective_cast_interpolation_nodes hp)]

theorem dist_cut_interp_at_six_le_sum {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Loc Z) (hZ' : Loc Z') {y y' : Fin 3 → W.M.F}
    (hy : ∀ v, Invariant2 Z (y v)) (hy' : ∀ v, Invariant2 Z' (y' v)) (θ : ℝ≥0) :
    dist (cutInterpAtSix θ y) (cutInterpAtSix θ y') ≤ ∑ v, dist (y v) (y' v) :=
  (dist_weight_cut_le ((fixed_by_stabilizer_fibre_interp_int (injective_cast_interpolation_nodes hp) hy 6).fixed_by_finite_coord_stabilizer hDataZ) ((fixed_by_stabilizer_fibre_interp_int (injective_cast_interpolation_nodes hp) hy' 6).fixed_by_finite_coord_stabilizer hZ')
    θ).trans (dist_fibre_interp_int_le_sum p (injective_cast_interpolation_nodes hp) y y' 6)

theorem dist_smul_cut_interp_at_six_le_sum {Z : SampleDomain → Γ} (hDataZ : Loc Z) {y : Fin 3 → W.M.F} (hy : ∀ v, Invariant2 Z (y v))
    (θ : ℝ≥0) (g : RenamingGroup) : dist (g • cutInterpAtSix θ y) (cutInterpAtSix θ y) ≤ ∑ v, dist (g • y v) (y v) := by
  rw [smul_cut_interp_at_six hp hDataZ hy]
  exact dist_cut_interp_at_six_le_sum hp (hDataZ.rename2 g) hDataZ (fun v => (hy v).smul g) hy θ

omit hp [W.IsDense] in
theorem equivariant_polar_and_le_partition_element [NeZero p] {n : ℕ} {lam η : ℝ} {T : TowerConstants2 W n lam η} {j : ℕ} (hj : j < n)
    {r : (SampleDomain → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    EquivariantPolarFamily r ∧ Le r (partitionValue W) := by
  rcases hr with rfl | rfl
  exacts [⟨T.equivariantF j hj, T.bounded9 j hj⟩, ⟨T.equivariantG (j + 1) hj, T.lePartition (j + 1) hj⟩]

end EquivariantPartitions
open EquivariantPartitions

variable [NeZero p] [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants2 W n lam η}
theorem renaming_bound_of_nondegenerate_pair (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {r : (SampleDomain → ZMod (p ^ n)) → W.M.F}
    (hr : r = T.f j ∨ r = T.G (j + 1)) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
    {Z : SampleDomain → Δ} (hi : Indep (pair2 E₁ E₂) Z) {y : Fin 3 → W.M.F} (hy : ∀ v, Invariant2 Z (y v)) (σ : RenamingGroup)
    {δ : ℝ} :
    let x := fun v : Fin 3 => lam.toNNReal • r (scaledCombination E₁ E₂ (interpolationNodes v)) ⊞₂ lam.toNNReal • T.G j E₂
    let target4 := cut2 W (cutScale η lam) (hDataZ p (fun v => (interpolationNodes v : ℤ)) y 6)
    let Φ := T.q j (scaledCombination E₁ E₂ 6) ⊞₂ hiNNReal η lam • T.G j E₂
    ∑ v, dist (σ • (x v ⊞₂ y v)) (x v ⊞₂ y v) ≤ δ → dist (σ • (Φ ⊞₂ target4)) (Φ ⊞₂ target4) ≤
      δ + 2 * √(2 * (∑ v, norm2 (x v) + cutScale η lam * √(H (pair2 E₁ E₂))) * norm2 (fixedProj target4)) := by
  intro x target4 Φ hδ
  obtain ⟨hN, hSplitAux, hsplit⟩ := T.split3 j hj r hr E₁ E₂ hE
  have hinj := injective_cast_interpolation_nodes hp
  have hG := T.equivariantG j hj.le
  have fx : ∀ v, Invariant2 (pair2 E₁ E₂) (x v) := fun v =>
    fixed_box (fixed_smul (((equivariant_polar_and_le_partition_element hj hr).1.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE _)).1).mono
      (linear_combo_determined_by (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) _)) _)
      (fixed_smul ((hG.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 hE).2.1).mono (snd_factors_through_pair _ _)) _)
  have hEvalFixedX := fixed_by_stabilizer_fibre_interp_int hinj fx 6
  have hEvalFixedY := fixed_by_stabilizer_fibre_interp_int hinj hy 6
  set w := hDataZ p (fun v => (interpolationNodes v : ℤ)) x 6 ⊞₂ hDataZ p (fun v => (interpolationNodes v : ℤ)) y 6 with hw
  have hPairFixed : Invariant2 (pair2 (pair2 E₁ E₂) Z) w :=
    fixed_box (hEvalFixedX.mono (fst_factors_through_pair _ _)) (hEvalFixedY.mono (snd_factors_through_pair _ _))
  have hloc := hi.1.pair2 hi.2.1
  obtain ⟨hNondegLeft4, hNondegRight2, hIndep64⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hE 6)
  have hΦ : InFixedPolar Φ := (invariantPart_and_polar_box_of_indep hIndep64 ((T.equivariantQ j hj).outputNode _ hNondegLeft4) ((T.equivariantQ j hj).eqv.perm_apply_eq_of_fixes_torsion hNondegLeft4)
    (fixed_smul (hG.eqv.perm_apply_eq_of_fixes_torsion hNondegRight2) _)).2 ((hG.outputNode _ hNondegRight2).smul _)
  have hcb := weight_cut_box_defect_le hE hi hEvalFixedX hEvalFixedY (cutScale η lam) hN (hSplitAux ▸ hΦ)
  rw [hSplitAux] at hcb
  have hε := (le_abs_self _).trans (Real.abs_le_sqrt (hcb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (norm_fibre_interp_int_le_sum p hinj x 6) le_rfl) zero_le_two)
    (normOf_nonneg _))))
  set weightCut := cut2 W (cutScale η lam) w with hFactorLeFour
  have hσ : dist (σ • weightCut) weightCut ≤ δ := by
    rw [hFactorLeFour, smul_weight_cut σ (hPairFixed.fixed_by_finite_coord_stabilizer hloc)]
    refine (dist_weight_cut_le ((hPairFixed.smul σ).fixed_by_finite_coord_stabilizer (hloc.rename2 σ)) (hPairFixed.fixed_by_finite_coord_stabilizer hloc) _).trans ?_
    rw [hw, ← hsplit Z y hi hy, smul_fibre_interp_int hinj]
    exact (dist_fibre_interp_int_le_sum p hinj _ _ 6).trans hδ
  have h4 := dist_triangle4 (σ • (Φ ⊞₂ target4)) (σ • weightCut) weightCut (Φ ⊞₂ target4)
  rw [_root_.dist_smul, dist_comm (Φ ⊞₂ target4)] at h4
  linarith

namespace EquivariantPartitions
open _root_.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
structure withinBounds (m : ℕ) [NeZero m] (lam η τ κ ℓ : ℝ) : Prop where
  lamNonneg : 0 ≤ lam
  hEtaNonneg4 : 0 ≤ η
  eta_pos_and_le_one : η ≤ 1
  conditionalEntropy_le_error_bound : EntropyBound (ZMod m) τ κ
  shiftOverlap : √(Real.log (Fintype.card (ZMod m))) ≤ ℓ

namespace withinBounds
variable {m : ℕ} [NeZero m] {τ κ ℓ : ℝ} (h : withinBounds m lam η τ κ ℓ)
include h
theorem coe_toNNReal_lam : (lam.toNNReal : ℝ) = lam := Real.coe_toNNReal _ h.lamNonneg

theorem coe_upperLevel : (cutScale η lam : ℝ) = lam * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.lamNonneg (by linarith [h.eta_pos_and_le_one]))

theorem coe_upperScaleNN : (hiNNReal η lam : ℝ) = lam * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg h.lamNonneg (by linarith [h.hEtaNonneg4]))

theorem kappa_nonneg : 0 ≤ κ := le_trans (by positivity) h.conditionalEntropy_le_error_bound.2

theorem upperScaleNN_le_two_mul2 : (hiNNReal η lam : ℝ) ≤ 2 * lam := by
  rw [h.coe_upperScaleNN]; nlinarith [h.lamNonneg, h.eta_pos_and_le_one]

theorem upperLevel_le_two_mul2 : (cutScale η lam : ℝ) ≤ 2 * lam := by
  rw [h.coe_upperLevel]; nlinarith [h.lamNonneg, h.hEtaNonneg4]

theorem upperLevel_add_upperScaleNN : cutScale η lam + hiNNReal η lam = 3 * lam.toNNReal :=
  NNReal.eq (by push_cast; rw [h.coe_upperLevel, h.coe_upperScaleNN, h.coe_toNNReal_lam]; ring)

end withinBounds

variable {τ κ ℓ : ℝ} (ok : withinBounds (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
include ok hp hj
theorem dist_smul_box_cut_at_six_le {r : (SampleDomain → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {A₁ A₂ D : SampleDomain → ZMod (p ^ n)} (hA : Uniform2 (pair2 A₁ A₂)) {Z : SampleDomain → Δ}
    (hi : Indep (pair2 A₁ A₂) Z) (hD : Uniform2 D) (hDetermined19 : determinedBy D Z) {c : Fin 3 → W.M.F}
    (hc : ∀ v, Invariant2 Z (c v)) (σ : RenamingGroup) {δ π : ℝ}
    (flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D)
    (move : ∀ v, dist (σ • (lam.toNNReal • r (scaledCombination A₁ A₂ (interpolationNodes v)) ⊞₂ c v))
      (lam.toNNReal • r (scaledCombination A₁ A₂ (interpolationNodes v)) ⊞₂ c v) ≤ δ)
    {target4 : W.M.F} (hBoundE2 : target4 = cutInterpAtSix (cutScale η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : norm2 (fixedProj target4) ≤ π) :
    dist (σ • ((T.q j (scaledCombination A₁ A₂ 6) ⊞₂ hiNNReal η lam • T.G j A₂) ⊞₂ target4))
      ((T.q j (scaledCombination A₁ A₂ 6) ⊞₂ hiNNReal η lam • T.G j A₂) ⊞₂ target4) ≤ 3 * δ + 2 * √(20 * lam * ℓ * π) := by
  have hG := T.equivariantG j hj.le
  have hrn := equivariant_polar_and_le_partition_element hj hr
  have hFixed52 := fixed_smul ((hG.eqv.perm_apply_eq_of_fixes_torsion hD).mono hDetermined19) lam.toNNReal
  have key := renaming_bound_of_nondegenerate_pair (δ := 3 * δ) hp hj hr hA hi (fun v => fixed_box (hc v) hFixed52) σ
  dsimp only at key
  subst hBoundE2
  have hℓ : 0 ≤ ℓ := (Real.sqrt_nonneg _).trans ok.shiftOverlap
  have hsum : ∀ a : ℝ, ∑ _v : Fin 3, a = 3 * a := fun a => by simp
  obtain ⟨-, hNondegSnd, -⟩ := nondegenerate_pair_iff.1 hA
  refine (key ((Finset.sum_le_sum fun v _ => ?_).trans (hsum δ).le)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two))
  · obtain ⟨hNondeg32, -, hIndep⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA (interpolationNodes v))
    rw [box_interchange_of_indep hIndep (indep_pair_linear_combo hi _) ((hrn.1.outputNode _ hNondeg32).smul _) (fixed_smul (hrn.1.eqv.perm_apply_eq_of_fixes_torsion hNondeg32) _)
      ((hG.outputNode _ hNondegSnd).smul _) (fixed_smul (hG.eqv.perm_apply_eq_of_fixes_torsion hNondegSnd) _) (hc v) hFixed52, smul_box2]
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [← smul_box, smul_comm σ lam.toNNReal (T.G j A₂ ⊞₂ T.G j D), flat, dist_self, zero_add]
    exact move v
  have hnx : ∀ L E, Uniform2 L → Uniform2 E →
      norm2 (lam.toNNReal • r L ⊞₂ lam.toNNReal • T.G j E) ≤ 2 * lam * ℓ := fun L E hNondeg32 hE2 => by
    have a1 := mul_le_mul_of_nonneg_left ((norm_le_sqrt_log_card hrn.1 hrn.2 hNondeg32).trans ok.shiftOverlap) ok.lamNonneg
    have a2 := mul_le_mul_of_nonneg_left ((norm_le_sqrt_log_card hG (T.lePartition j hj.le) hE2).trans ok.shiftOverlap)
      ok.lamNonneg
    refine (norm_box_le_add _ _).trans ?_
    rw [normOf_smul, normOf_smul, ok.coe_toNNReal_lam]
    linarith
  have hS := (Finset.sum_le_sum fun (v : Fin 3) _ =>
    hnx _ _ (nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA (interpolationNodes v))).1 hNondegSnd).trans (hsum _).le
  have hc0 : (Fintype.card (ZMod (p ^ n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hH : √(H (pair2 A₁ A₂)) ≤ 3 / 2 * ℓ := Real.sqrt_le_iff.2 ⟨by linarith, by
    rw [Uniform2.H hA, Fintype.card_prod, Nat.cast_mul, Real.log_mul hc0 hc0]
    nlinarith [(Real.sqrt_le_iff.1 ok.shiftOverlap).2]⟩
  have hθ := mul_le_mul ok.upperLevel_le_two_mul2 hH (Real.sqrt_nonneg _) (by linarith [ok.lamNonneg])
  have hPiNonneg := (normOf_nonneg _).trans hπ
  have hProductBound := mul_le_mul (add_le_add hS hθ) hπ (normOf_nonneg _) (by nlinarith [ok.lamNonneg])
  nlinarith [ok.lamNonneg, mul_nonneg (mul_nonneg ok.lamNonneg hℓ) hPiNonneg]

theorem approx_shift_invariant_stabilizer_proj_cut {r : (SampleDomain → ZMod (p ^ n)) → W.M.F} (hr : r = T.f j ∨ r = T.G (j + 1))
    {V D : SampleDomain → ZMod (p ^ n)} {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hD : Uniform2 D) (hDetermined19 : determinedBy D Z)
    (hVDeterminedByZ : determinedBy V Z) {c : Fin 3 → W.M.F} (hc : ∀ v, Invariant2 Z (c v)) {δ π : ℝ}
    (move : ∀ (v : Fin 3) L, Uniform2 L → Indep L Z →
      dist (lam.toNNReal • r (fun ω => L ω + scaledCombination V D (interpolationNodes v) ω) ⊞₂ c v) (lam.toNNReal • r L ⊞₂ c v)
        ≤ δ)
    {target4 : W.M.F} (hBoundE2 : target4 = cutInterpAtSix (cutScale η lam) fun v => c v ⊞₂ lam.toNNReal • T.G j D)
    (hπ : norm2 (fixedProj target4) ≤ π) {C : SampleDomain → Γ} (hC : determinedBy C Z) {f : Γ → ZMod (p ^ n)}
    (hf : prob (fun ω => scaledCombination V D 6 ω ≠ f (C ω)) ≤ τ) :
    ApproxShiftInvariant (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) C f (stabilizerProj C target4) := by
  have hG := T.equivariantG j hj.le
  have hIndexData := T.equivariantQ j hj
  obtain ⟨A, hNondegA, hIndepA⟩ := exists_nondegenerate_indep (ZMod (p ^ n) × ZMod (p ^ n)) hDataZ
  set A₁ := fun ω => (A ω).1
  set A₂ := fun ω => (A ω).2
  have hA : Uniform2 (pair2 A₁ A₂) := hNondegA
  have hi : Indep (pair2 A₁ A₂) Z := hIndepA
  obtain ⟨σ, h₁, h₂, hSigmaCompat⟩ := exists_rename_add_independent_pair hA hi hVDeterminedByZ hDetermined19
  have hL : ∀ s, rename2 σ (scaledCombination A₁ A₂ s) = fun ω => scaledCombination A₁ A₂ s ω + scaledCombination V D s ω := fun s => by
    rw [rename_linear_combo, h₁, h₂, linear_combo_add]
  have hFixed52 := fixed_smul ((hG.eqv.perm_apply_eq_of_fixes_torsion hD).mono hDetermined19) lam.toNNReal
  have hCutFixed : Invariant2 Z target4 := hBoundE2 ▸ fixed_by_stabilizer_cut_interp_at_six hp hDataZ (fun v => fixed_box (hc v) hFixed52) _
  obtain ⟨-, hNondegASecond, -⟩ := nondegenerate_pair_iff.1 hA
  have flat : σ • (T.G j A₂ ⊞₂ T.G j D) = T.G j A₂ ⊞₂ T.G j D := by
    rw [smul_box2, hG.eqv σ A₂ hNondegASecond, hG.eqv σ D hD, h₂, rename_eq_of_factors_through hSigmaCompat hDetermined19]
    exact T.leSelf j hj.le A₂ D (nondegenerate_pair_iff.2 ⟨hNondegASecond, hD, hi.mono (snd_factors_through_pair _ _) hDetermined19⟩)
  have hW := dist_smul_box_cut_at_six_le ok hp hj hr hA hi hD hDetermined19 hc σ flat (fun v => by
    obtain ⟨hNondeg32, -, -⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA (interpolationNodes v))
    rw [smul_box2, smul_comm σ lam.toNNReal, (equivariant_polar_and_le_partition_element hj hr).1.eqv σ _ hNondeg32, hL, hc v σ hSigmaCompat]
    exact move v _ hNondeg32 ((indep_pair_linear_combo hi _).mono (fst_factors_through_pair _ _) (factors_through_self Z))) hBoundE2 hπ
  obtain ⟨hNondegLeft4, hNondegRight2, hIndep64⟩ := nondegenerate_pair_iff.1 (nondegenerate_line_point_pair hA 6)
  have iZ := (indep_pair_linear_combo hi 6).mono (fst_factors_through_pair _ _) (factors_through_self Z)
  have hAtSix := linear_combo_determined_by hVDeterminedByZ hDetermined19 6
  set P := pair2 (scaledCombination A₁ A₂ 6) Z
  have hMutualDetermination : determinedBy (rename2 σ P) P ∧ determinedBy P (rename2 σ P) := by
    change determinedBy (pair2 (rename2 σ (scaledCombination A₁ A₂ 6)) (rename2 σ Z)) P ∧
      determinedBy P (pair2 (rename2 σ (scaledCombination A₁ A₂ 6)) (rename2 σ Z))
    rw [hL, hSigmaCompat]
    refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> simp only [P, pair2, Prod.mk.injEq] at e ⊢
    · rw [e.1, hAtSix ω ω' e.2]; exact ⟨rfl, e.2⟩
    · rw [hAtSix ω ω' e.2] at e; exact ⟨add_right_cancel e.1, e.2⟩
  have hFiberBound := (dist_smul_proj_le_of_same_fibers hMutualDetermination.1 hMutualDetermination.2 _).trans hW
  have hProjCutEq : stabilizerProj Z target4 = target4 := proj_eq_self ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) hCutFixed
  rw [proj_pair_box_of_indep hIndep64 (indep_pair_linear_combo hi 6) (factors_through_self Z) (hIndexData.outputNode _ hNondegLeft4) (hIndexData.eqv.perm_apply_eq_of_fixes_torsion hNondegLeft4)
    ((hG.outputNode _ hNondegRight2).smul _) (fixed_smul (hG.eqv.perm_apply_eq_of_fixes_torsion hNondegRight2) _) hCutFixed, hProjCutEq, smul_box2,
    hIndexData.eqv σ _ hNondegLeft4, hL, hCutFixed σ hSigmaCompat] at hFiberBound
  obtain ⟨τ', e₁, e₂⟩ :=
    exists_rename_add_independent (f := fun ω => f (C ω)) hNondegLeft4 iZ fun ω ω' e => congrArg f (hC ω ω' e)
  have u1 : Uniform2 fun ω => scaledCombination A₁ A₂ 6 ω + f (C ω) := e₁ ▸ hNondegLeft4.rename2 τ'
  have hIndepShiftedCombo : Indep (fun ω => scaledCombination A₁ A₂ 6 ω + f (C ω)) Z := by
    have := iZ.rename2 τ'; rwa [e₁, e₂] at this
  have hRenameBound := ok.conditionalEntropy_le_error_bound.dist_le_of_le hIndexData.eqv (T.leScaled j hj) (hL 6 ▸ hNondegLeft4.rename2 σ) u1
    (by simpa only [ne_eq, add_right_inj] using hf)
  refine approx_shift_of_one_input hIndexData.eqv (fixed_proj C target4) hNondegLeft4 (iZ.mono (factors_through_self _) hC) ?_
  rw [← pair_proj_box_of_indep hIndepShiftedCombo hC (hIndexData.outputNode _ u1) (hIndexData.eqv.perm_apply_eq_of_fixes_torsion u1) hCutFixed,
    ← pair_proj_box_of_indep iZ hC (hIndexData.outputNode _ hNondegLeft4) (hIndexData.eqv.perm_apply_eq_of_fixes_torsion hNondegLeft4) hCutFixed,
    stabilizer_proj_eq_of_mutual_dep (Z' := pair2 (scaledCombination A₁ A₂ 6) C) (fun ω ω' e => by
      simp only [pair2, Prod.mk.injEq] at e ⊢; exact ⟨by rw [e.1, e.2], e.2⟩) (fun ω ω' e => by
      simp only [pair2, Prod.mk.injEq] at e ⊢; obtain ⟨e1, e2⟩ := e; rw [e2] at e1
      exact ⟨add_right_cancel e1, e2⟩)]
  refine (dist_proj_le2 _ _ _).trans ((dist_triangle _ (T.q j (fun ω => scaledCombination A₁ A₂ 6 ω + scaledCombination V D 6 ω) ⊞₂ target4)
    _).trans ?_)
  have := (dist_box_le_left _ _ target4).trans hRenameBound
  rw [dist_comm] at this
  nlinarith [ok.upperScaleNN_le_two_mul2, ok.kappa_nonneg]

end EquivariantPartitions
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
