/- Reading edition
Uses independent random variables and stabilizer projections to derive entropy bounds on
distances between equivariant filtration values at nearly equal uniform inputs.
-/

module

public import P.PrimeCoordinates.E.EquivariantWeightCutsAndProjections
public import P.PrimeCoordinates.I.IndependentShiftsAndUniformCouplings

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace TowerApproximation

variable {Γ Δ Θ Λ : Type}
theorem dist_proj_le_of_stabilizer_bound {K : Type} [Field K] {W : EquivariantModel K} (Z : SampleDomain → Γ) (x : W.M.F) {δ : ℝ}
    (h : ∀ g : RenamingGroup, rename2 g Z = Z → dist (g • x) x ≤ δ) :
    dist x (stabilizerProj Z x) ≤ δ := by
  have : IsIsometricSMul (diagonal_equalizer_stable (Setoid.ker Z)) W.M.F := ⟨fun g => isometry_smul W.M.F g.1⟩
  obtain ⟨y, hy, hd⟩ := exists_fixedPoint_of_bounded_orbit (G := diagonal_equalizer_stable (Setoid.ker Z)) x δ fun g => h g.1 (rename_eq_self_iff.2 g.2)
  have fix : Invariant2 Z y := fun g hg => hy ⟨g, rename_eq_self_iff.1 hg⟩
  exact (dist_proj_le ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) x fix).trans (dist_comm x y ▸ hd)

namespace EquivariantPartitions
theorem rename_eq_of_factors_through {g : RenamingGroup} {Z : SampleDomain → Γ} {V : SampleDomain → Δ} (h : rename2 g Z = Z) (hV : determinedBy V Z) : rename2 g V = V :=
  funext fun ω => hV _ _ (congrFun h ω)
theorem rename_inv_cancel (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g (rename2 g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem inv_rename_cancel (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g⁻¹ (rename2 g Z) = Z := rename_inv_cancel g⁻¹ Z
theorem exists_rename_add_independent [Fintype Γ] [AddCommGroup Γ] {E f : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (h : Indep E Z)
    (hf : determinedBy f Z) : ∃ g : RenamingGroup, rename2 g E = (fun ω => E ω + f ω) ∧ rename2 g Z = Z := by
  obtain ⟨κ, hκ⟩ := exists_factor_of_determined_by hf
  simpa only [Equiv.coe_addRight, ← hκ] using exists_renaming_conditional_perm hE h fun z => Equiv.addRight (κ z)
theorem exists_rename_add_independent_pair [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 (pair2 E₁ E₂))
    (h : Indep (pair2 E₁ E₂) Z) (h₁ : determinedBy f₁ Z) (h₂ : determinedBy f₂ Z) : ∃ g : RenamingGroup,
      rename2 g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ rename2 g E₂ = (fun ω => E₂ ω + f₂ ω) ∧ rename2 g Z = Z := by
  obtain ⟨g, hg, hRenamePair⟩ := exists_rename_add_independent hE h (pair_determinedBy_restrict_union h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω), hRenamePair⟩
theorem exists_renaming_of_fiberCount_eq [Fintype Γ] {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') : ∃ g : RenamingGroup, rename2 g E = E' :=
  conj' h.1 h'.1 (same_law_of_nondegenerate h h')
theorem nondegenerate_pair_add_left [Fintype Γ] [AddCommGroup Γ] {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) :
    Uniform2 fun ω => E ω + E' ω :=
  (shift (nondegenerate_pair_iff.1 h).1 (nondegenerate_pair_iff.1 h).2.2 (factors_through_self _)).1
theorem indep_pair_of_pair_indep {A : SampleDomain → Γ} {B : SampleDomain → Δ} {Z : SampleDomain → Θ} (hAB : Indep A B) (h : Indep (pair2 A B) Z) :
    Indep A (pair2 B Z) :=
  indep_of_determined_right (h.symm.box_assoc2 hAB).2 (pair_determinedBy_restrict_union (snd_factors_through_pair _ _) (fst_factors_through_pair _ _))

variable {K : Type} [Field K] {W : EquivariantModel K}
theorem eqv_smul [Fintype Γ] {x : (SampleDomain → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem fixed_box {Z : SampleDomain → Γ} {x y : W.M.F} (hx : Invariant2 Z x) (hy : Invariant2 Z y) : Invariant2 Z (x ⊞₂ y) :=
  (stabilizer_fixed_closed_subcone Z).1.box _ hx _ hy
theorem fixed_smul {Z : SampleDomain → Γ} {x : W.M.F} (hx : Invariant2 Z x) (c : ℝ≥0) : Invariant2 Z (c • x) := (stabilizer_fixed_closed_subcone Z).1.smul c _ hx
theorem fixed_proj (Z : SampleDomain → Γ) (u : W.M.F) : Invariant2 Z (stabilizerProj Z u) := proj_mem ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) u
theorem dist_proj_le2 (Z : SampleDomain → Γ) (u u' : W.M.F) : dist (stabilizerProj Z u) (stabilizerProj Z u') ≤ dist u u' := by
  simpa [stabilizerProj] using (lipschitz_proj ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2)).dist_le_mul u u'
theorem norm_global_proj_le_add_dist (u u' : W.M.F) : norm2 (fixedProj u) ≤ norm2 (fixedProj u') + dist u u' := by
  have hFixedProjDistLe : dist (fixedProj u) (fixedProj u') ≤ dist u u' := by
    simpa [fixedProj] using (lipschitz_proj (globally_fixed_closed_subcone.1.closed_convex_nonempty globally_fixed_closed_subcone.2)).dist_le_mul u u'
  rw [norm2, norm2]
  linarith [dist_triangle (fixedProj u) (fixedProj u') 0]
theorem dist_box_le_left (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using dist_box_eq_of_compatible x y x' y
theorem dist_box_le_right (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using dist_box_eq_of_compatible x y x y'
theorem norm_box_le_add (x y : W.M.F) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by simpa [norm2] using dist_box_eq_of_compatible x y 0 0
theorem dist_smul_proj_le_of_same_fibers {g : RenamingGroup} {Z : SampleDomain → Γ} (h : determinedBy (rename2 g Z) Z) (h' : determinedBy Z (rename2 g Z)) (u : W.M.F) :
    dist (g • stabilizerProj Z u) (stabilizerProj Z u) ≤ dist (g • u) u := by
  rw [smul_stabilizer_proj, stabilizer_proj_eq_of_mutual_dep h h']
  exact dist_proj_le2 Z _ _
theorem proj_eq_of_indep_factor {Z : SampleDomain → Γ} {V : SampleDomain → Δ} {E : SampleDomain → Θ} (h : Indep V Z) (hE : determinedBy E Z) {u : W.M.F}
    (hu : Invariant2 (pair2 V E) u) : stabilizerProj Z u = stabilizerProj E u := stabilizer_proj_eq_of_cond_indep (conditional_indep_of_determined_by h hE) hE hu

section Order
variable [Fintype Γ]
theorem dist_eq_of_eqv {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : SampleDomain → Γ} (hE : Uniform2 E) (hRenamed : Uniform2 E') :
    dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq hE hRenamed
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem approx_le_of_one_uniform_pair {δ : ℝ} {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : SampleDomain → Γ}
    (hE : Uniform2 (pair2 E E')) (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : ApproxLe δ x y := by
  intro E₁ E₁' hFiberCountEq
  obtain ⟨g, hg⟩ := exists_renaming_of_fiberCount_eq hE hFiberCountEq
  obtain rfl : rename2 g E = E₁ := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : rename2 g E' = E₁' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨u, u', -⟩ := nondegenerate_pair_iff.1 hE
  have sum : g • x (fun ω => E ω + E' ω) = x fun ω => rename2 g E ω + rename2 g E' ω := hx g _ (nondegenerate_pair_add_left hE)
  rwa [← sum, ← hx g E u, ← hy g E' u', ← smul_box2, ← smul_box2, _root_.dist_smul]
theorem shift_bound_rename {δ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {Z : SampleDomain → Δ} {f : Δ → Γ} {y : W.M.F}
    (h : ApproxShiftInvariant δ x Z f y) (g : RenamingGroup) : ApproxShiftInvariant δ x (rename2 g Z) f (g • y) := by
  intro E hE hi
  have hRenamed := hE.rename2 g⁻¹
  have hi' : Indep (rename2 g⁻¹ E) Z := inv_rename_cancel g Z ▸ hi.rename2 g⁻¹
  have sum : g • x (fun ω => rename2 g⁻¹ E ω + f (Z ω)) = x fun ω => rename2 g (rename2 g⁻¹ E) ω + f (rename2 g Z ω) :=
    hx g _ (shift (f := f ∘ Z) hRenamed hi' fun _ _ e => congrArg f e).1
  have := h _ hRenamed hi'
  rwa [← _root_.dist_smul g, smul_box2, smul_box2, sum, hx g _ hRenamed, rename_inv_cancel] at this

variable [W.IsDense]
theorem dist_le_entropy_of_approx_le {δ τ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : ApproxLe δ x fun E => ϱ • partitionValue W E) {E E' : SampleDomain → Γ} (hE : Uniform2 E) (hRenamed : Uniform2 E')
    (hτ : prob (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have loc : Loc fun ω => E ω - E' ω := (hE.1.pair2 hRenamed.1).of_determined (by prove_determined_by)
  have hLocNeZero := entropy_le_fano_const loc 0
  simp only [sub_ne_zero] at hLocNeZero
  have h0 := prob_nonneg fun ω => E ω ≠ E' ω
  have mono : Real.binEntropy (prob fun ω => E ω ≠ E' ω) ≤ Real.binEntropy τ :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  refine (AsympMonotone hx h hE hRenamed).trans ?_
  have := Real.log_natCast_nonneg (Fintype.card Γ)
  gcongr
  refine hLocNeZero.trans ?_
  gcongr
theorem norm_le_sqrt_log_card {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (h : Le x (partitionValue W)) {E : SampleDomain → Γ} (hE : Uniform2 E) :
    norm2 (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := norm_le_of_approx_le hx.eqv partition_equivariant_polar (app_le_app_iff.1 h) hE
  rw [(fixed_polar_iff_fixed_proj_eq_zero _).1 (hx.outputNode E hE), normOf_zero, add_zero, add_zero] at this
  rwa [← hE.H, ← normFromZero_partitionElement_sq (W := W) hE.1, Real.sqrt_sq (normOf_nonneg _)]
end Order

def EntropyBound (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ

variable [W.IsDense]
theorem EntropyBound.controlled_approx_of_same_point [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : EntropyBound Γ τ κ) {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : ApproxLe δ x fun E => ϱ • partitionValue W E) {E E' : SampleDomain → Γ} (hE : Uniform2 E) (hRenamed : Uniform2 E')
    (hτ : prob (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  refine (dist_le_entropy_of_approx_le hx h hE hRenamed hτ hF.1).trans ?_
  rw [mul_comm 4, mul_assoc]
  gcongr
  exact hF.2
theorem EntropyBound.dist_le_of_le [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : EntropyBound Γ τ κ) {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : Le x fun E => ϱ • partitionValue W E) {E E' : SampleDomain → Γ} (hE : Uniform2 E) (hRenamed : Uniform2 E')
    (hτ : prob (fun ω => E ω ≠ E' ω) ≤ τ) : dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.controlled_approx_of_same_point hx (app_le_app_iff.1 h) hE hRenamed hτ

theorem box_interchange_of_indep {A : SampleDomain → Γ} {B : SampleDomain → Δ} {Z : SampleDomain → Θ} (hAB : Indep A B) (h : Indep (pair2 A B) Z)
    {a b c d : W.M.F} (hInPolar : InFixedPolar a) (fa : Invariant2 A a) (nb : InFixedPolar b) (fb : Invariant2 B b) (hFixedC2 : Invariant2 Z c) (fd : Invariant2 Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have hBIndepAZ : Indep B (pair2 A Z) := indep_pair_of_pair_indep hAB.symm (indep_of_determined_left h (pair_determinedBy_restrict_union (snd_factors_through_pair _ _) (fst_factors_through_pair _ _)))
  have hPairAZProperty : Invariant2 (pair2 A Z) a := fa.mono (fst_factors_through_pair _ _)
  have up : ∀ {u : W.M.F}, Invariant2 Z u → Invariant2 (pair2 A Z) u := fun hu => hu.mono (snd_factors_through_pair _ _)
  calc (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = b ⊞₂ (a ⊞₂ (c ⊞₂ d)) := by
        rw [box_comm a b, (dist_box_and_assoc_of_indep hBIndepAZ nb fb hPairAZProperty (up (fixed_box hFixedC2 fd))).2]
    _ = b ⊞₂ (d ⊞₂ (a ⊞₂ c)) := by
        rw [(dist_box_and_assoc_of_indep (indep_of_determined_left h (fst_factors_through_pair _ _)) hInPolar fa hFixedC2 fd).2, box_comm _ d]
    _ = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := (dist_box_and_assoc_of_indep hBIndepAZ nb fb (up fd) (fixed_box hPairAZProperty (up hFixedC2))).2
theorem proj_pair_box_of_indep {A : SampleDomain → Γ} {B : SampleDomain → Δ} {Z : SampleDomain → Θ} {C : SampleDomain → Λ} (hAB : Indep A B) (h : Indep (pair2 A B) Z)
    (hC : determinedBy C Z) {a b u : W.M.F} (hInPolar : InFixedPolar a) (fa : Invariant2 A a) (nb : InFixedPolar b) (fb : Invariant2 B b) (hu : Invariant2 Z u) :
    stabilizerProj (pair2 A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ stabilizerProj C u := by
  have iA := indep_pair_of_pair_indep hAB h
  rw [← (dist_box_and_assoc_of_indep iA hInPolar fa (fb.mono (fst_factors_through_pair _ _)) (hu.mono (snd_factors_through_pair _ _))).2]
  exact pair_proj_nested_box_of_indep iA (indep_of_determined_left h (snd_factors_through_pair _ _)) hC hInPolar fa nb fb hu

end EquivariantPartitions
end AuxiliaryTheory.PrimeCoordinates
