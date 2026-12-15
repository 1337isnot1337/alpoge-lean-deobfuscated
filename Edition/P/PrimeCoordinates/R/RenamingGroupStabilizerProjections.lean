/- Reading edition
Develops renaming-group actions on random variables, projections onto stabilizer-fixed
cones, Lipschitz bounds for these projections, and an entropy-based bound on distances
between equivariant families evaluated at nearly equal uniform variables.
-/

module

public import P.PrimeCoordinates.C.CutOutWeightProjections
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence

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
  let S := diagonal_equalizer_stable (Setoid.ker Z)
  have : IsIsometricSMul S W.M.F := ⟨fun s => isometry_smul W.M.F s.1⟩
  obtain ⟨p, hp, hd⟩ := exists_fixedPoint_of_bounded_orbit (G := S) x δ fun g => h g.1 (rename_eq_self_iff.2 g.2)
  have cc := (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2
  exact (dist_proj_le cc x fun g hg => hp ⟨g, rename_eq_self_iff.1 hg⟩).trans (dist_comm x p ▸ hd)

namespace EquivariantPartitions
theorem rename_eq_of_factors_through {g : RenamingGroup} {Z : SampleDomain → Γ} {V : SampleDomain → Δ} (h : rename2 g Z = Z) (hV : determinedBy V Z) :
    rename2 g V = V := funext fun ω => hV _ _ (congrFun h ω)
theorem rename_inv_cancel (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g (rename2 g⁻¹ Z) = Z :=
  Locality.rename_rename_inv g Z
theorem inv_rename_cancel (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g⁻¹ (rename2 g Z) = Z := by
  simpa only [inv_inv] using rename_inv_cancel g⁻¹ Z
theorem exists_rename_add_independent [Fintype Γ] [AddCommGroup Γ] {E f : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E)
    (h : Indep E Z) (hf : determinedBy f Z) :
    ∃ g : RenamingGroup, rename2 g E = (fun ω => E ω + f ω) ∧ rename2 g Z = Z := by
  obtain ⟨κ, hκ⟩ := exists_factor_of_determined_by hf
  obtain ⟨g, hg, keep⟩ := exists_renaming_conditional_perm hE h fun z => Equiv.addRight (κ z)
  exact ⟨g, hg.trans (funext fun ω => by simp [hκ]), keep⟩
theorem exists_rename_add_independent_pair [Fintype Γ] [AddCommGroup Γ] {E₁ E₂ f₁ f₂ : SampleDomain → Γ} {Z : SampleDomain → Δ}
    (hE : Uniform2 (pair2 E₁ E₂)) (h : Indep (pair2 E₁ E₂) Z) (h₁ : determinedBy f₁ Z) (h₂ : determinedBy f₂ Z) :
    ∃ g : RenamingGroup, rename2 g E₁ = (fun ω => E₁ ω + f₁ ω) ∧ rename2 g E₂ = (fun ω => E₂ ω + f₂ ω) ∧
      rename2 g Z = Z := by
  obtain ⟨g, hg, keep⟩ := exists_rename_add_independent hE h (pair_determinedBy_restrict_union h₁ h₂)
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω), keep⟩
theorem exists_renaming_of_fiberCount_eq [Fintype Γ] {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') :
    ∃ g : RenamingGroup, rename2 g E = E' := conj' h.1 h'.1 (same_law_of_nondegenerate h h')
theorem nondegenerate_pair_add_left [Fintype Γ] [AddCommGroup Γ] {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) :
    Uniform2 fun ω => E ω + E' ω := by
  obtain ⟨-, u', i⟩ := nondegenerate_pair_iff.1 h
  simpa only [add_comm] using (shift u' i.symm (factors_through_self E)).1
theorem indep_pair_of_pair_indep {A : SampleDomain → Γ} {B : SampleDomain → Δ} {Z : SampleDomain → Θ} (hAB : Indep A B)
    (h : Indep (pair2 A B) Z) : Indep A (pair2 B Z) :=
  (h.symm.box_assoc2 hAB).2.mono (factors_through_self A) (pair_determinedBy_restrict_union (snd_factors_through_pair Z B) (fst_factors_through_pair Z B))

variable {K : Type} [Field K] {W : EquivariantModel K}
theorem eqv_smul [Fintype Γ] {x : (SampleDomain → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) :
    Eqv fun E => c • x E := fun g E hE => by rw [smul_comm, h g E hE]
theorem fixed_box {Z : SampleDomain → Γ} {x y : W.M.F} (hx : Invariant2 Z x) (hy : Invariant2 Z y) : Invariant2 Z (x ⊞₂ y) :=
  (stabilizer_fixed_closed_subcone Z).1.box _ hx _ hy
theorem fixed_smul {Z : SampleDomain → Γ} {x : W.M.F} (hx : Invariant2 Z x) (c : ℝ≥0) : Invariant2 Z (c • x) :=
  (stabilizer_fixed_closed_subcone Z).1.smul c _ hx
theorem fixed_proj (Z : SampleDomain → Γ) (u : W.M.F) : Invariant2 Z (stabilizerProj Z u) :=
  proj_mem ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) u
theorem dist_proj_le2 (Z : SampleDomain → Γ) (u u' : W.M.F) : dist (stabilizerProj Z u) (stabilizerProj Z u') ≤ dist u u' := by
  have := (lipschitz_proj ((stabilizer_fixed_closed_subcone (X := W.M.F) Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2)).dist_le_mul u u'
  rwa [NNReal.coe_one, one_mul] at this
theorem norm_global_proj_le_add_dist (u u' : W.M.F) : norm2 (fixedProj u) ≤ norm2 (fixedProj u') + dist u u' := by
  have hLipschitz := (lipschitz_proj ((globally_fixed_closed_subcone (X := W.M.F)).1.closed_convex_nonempty globally_fixed_closed_subcone.2)).dist_le_mul u u'
  rw [NNReal.coe_one, one_mul] at hLipschitz
  have hTriangle := dist_triangle (fixedProj u) (fixedProj u') 0
  change norm2 (fixedProj u) ≤ dist (fixedProj u) (fixedProj u') + norm2 (fixedProj u') at hTriangle
  change dist (fixedProj u) (fixedProj u') ≤ _ at hLipschitz
  linarith
theorem dist_box_le_left (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using dist_box_eq_of_compatible x y x' y
theorem dist_box_le_right (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using dist_box_eq_of_compatible x y x y'
theorem norm_box_le_add (x y : W.M.F) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have := dist_box_eq_of_compatible x y 0 0
  rwa [box_zero] at this
theorem dist_smul_proj_le_of_same_fibers {g : RenamingGroup} {Z : SampleDomain → Γ} (h : determinedBy (rename2 g Z) Z) (h' : determinedBy Z (rename2 g Z))
    (u : W.M.F) : dist (g • stabilizerProj Z u) (stabilizerProj Z u) ≤ dist (g • u) u := by
  rw [smul_stabilizer_proj, stabilizer_proj_eq_of_mutual_dep h h']; exact dist_proj_le2 Z _ _
theorem proj_eq_of_indep_factor {Z : SampleDomain → Γ} {V : SampleDomain → Δ} {E : SampleDomain → Θ} (h : Indep V Z) (hE : determinedBy E Z)
    {u : W.M.F} (hu : Invariant2 (pair2 V E) u) : stabilizerProj Z u = stabilizerProj E u := stabilizer_proj_eq_of_cond_indep (conditional_indep_of_determined_by h hE) hE hu

section Order
variable [Fintype Γ]
theorem dist_eq_of_eqv {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : SampleDomain → Γ}
    (hE : Uniform2 E) (hRenamed : Uniform2 E') : dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := exists_renaming_of_fiberCount_eq hE hRenamed
  rw [← hx g E hE, ← hy g E hE, _root_.dist_smul]
variable [AddCommGroup Γ]
theorem approx_le_of_one_uniform_pair {δ : ℝ} {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : SampleDomain → Γ}
    (hE : Uniform2 (pair2 E E'))
    (h : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : ApproxLe δ x y := by
  intro F F' hF
  obtain ⟨g, hg⟩ := exists_renaming_of_fiberCount_eq hE hF
  obtain ⟨u, u', -⟩ := nondegenerate_pair_iff.1 hE
  have e₁ : F = rename2 g E := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  have e₂ : F' = rename2 g E' := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  subst e₁ e₂
  rwa [show (fun ω => rename2 g E ω + rename2 g E' ω) = rename2 g fun ω => E ω + E' ω from rfl,
    ← hx g _ (nondegenerate_pair_add_left hE), ← hx g E u, ← hy g E' u', ← smul_box2, ← smul_box2, _root_.dist_smul]
theorem shift_bound_rename {δ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {Z : SampleDomain → Δ} {f : Δ → Γ}
    {y : W.M.F} (h : ApproxShiftInvariant δ x Z f y) (g : RenamingGroup) : ApproxShiftInvariant δ x (rename2 g Z) f (g • y) := by
  intro E hE hi
  have u := hE.rename2 g⁻¹
  have i := hi.rename2 g⁻¹
  rw [inv_rename_cancel] at i
  have e : rename2 g (fun ω => rename2 g⁻¹ E ω + f (Z ω)) = fun ω => E ω + f (rename2 g Z ω) :=
    funext fun ω => congrArg (· + f (rename2 g Z ω)) (congrFun (rename_inv_cancel g E) ω)
  have := h _ u i
  have s := (shift u i fun _ _ e => congrArg f e).1
  rwa [← _root_.dist_smul g, smul_box2, smul_box2, hx g _ u,
    hx g (fun ω => rename2 g⁻¹ E ω + f (Z ω)) s, e, rename_inv_cancel] at this
variable [W.IsDense]
theorem dist_le_entropy_of_approx_le {δ τ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : ApproxLe δ x fun E => ϱ • partitionValue W E) {E E' : SampleDomain → Γ} (hE : Uniform2 E) (hRenamed : Uniform2 E')
    (hτ : prob (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤
      2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) := by
  have hApply := entropy_le_fano_const ((hE.1.pair2 hRenamed.1).comp fun p : Γ × Γ => p.1 - p.2) 0
  have hProbEq : (prob fun ω => ((fun p : Γ × Γ => p.1 - p.2) ∘ pair2 E E') ω ≠ 0) =
      prob fun ω => E ω ≠ E' ω := prob_congr fun ω => sub_ne_zero
  rw [hProbEq] at hApply
  have p0 := Locality.prob_nonneg fun ω => E ω ≠ E' ω
  have mono := Real.binEntropy_strictMonoOn.monotoneOn ⟨p0, by linarith⟩
    ⟨p0.trans hτ, by linarith⟩ hτ
  have log := Real.log_natCast_nonneg (Fintype.card Γ)
  have bound : √(H fun ω => E ω - E' ω) ≤
      √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
    Real.sqrt_le_sqrt (hApply.trans (by nlinarith))
  have := AsympMonotone hx h hE hRenamed
  nlinarith [ϱ.2]
theorem norm_le_sqrt_log_card {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (h : Le x (partitionValue W)) {E : SampleDomain → Γ}
    (hE : Uniform2 E) : norm2 (x E) ≤ √(Real.log (Fintype.card Γ)) := by
  have := norm_le_of_approx_le hx.eqv (partition_equivariant_polar (W := W)) (app_le_app_iff.1 h) hE
  rw [(fixed_polar_iff_fixed_proj_eq_zero (x E)).1 (hx.outputNode E hE), normOf_zero, add_zero, add_zero] at this
  rwa [← hE.H, ← normFromZero_partitionElement_sq (W := W) hE.1, Real.sqrt_sq (normOf_nonneg _)]
end Order
def EntropyBound (Γ : Type) [Fintype Γ] (τ κ : ℝ) : Prop :=
  τ ≤ 1 / 2 ∧ 4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) ≤ κ
variable [W.IsDense]
theorem EntropyBound.controlled_approx_of_same_point [Fintype Γ] [AddCommGroup Γ] {τ κ δ : ℝ} (hF : EntropyBound Γ τ κ)
    {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : ApproxLe δ x fun E => ϱ • partitionValue W E)
    {E E' : SampleDomain → Γ} (hE : Uniform2 E) (hRenamed : Uniform2 E') (hτ : prob (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ 2 * δ + ϱ * κ := by
  linarith [dist_le_entropy_of_approx_le hx h hE hRenamed hτ hF.1, mul_le_mul_of_nonneg_left hF.2 ϱ.coe_nonneg]
theorem EntropyBound.dist_le_of_le [Fintype Γ] [AddCommGroup Γ] {τ κ : ℝ} (hF : EntropyBound Γ τ κ)
    {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • partitionValue W E)
    {E E' : SampleDomain → Γ} (hE : Uniform2 E) (hRenamed : Uniform2 E') (hτ : prob (fun ω => E ω ≠ E' ω) ≤ τ) :
    dist (x E) (x E') ≤ ϱ * κ := by
  simpa using hF.controlled_approx_of_same_point hx (app_le_app_iff.1 h) hE hRenamed hτ

theorem box_interchange_of_indep {A : SampleDomain → Γ} {B : SampleDomain → Δ} {Z : SampleDomain → Θ} (hAB : Indep A B)
    (h : Indep (pair2 A B) Z) {a b c d : W.M.F} (hInPolar : InFixedPolar a) (fa : Invariant2 A a) (nb : InFixedPolar b)
    (fb : Invariant2 B b) (hcFixed : Invariant2 Z c) (fd : Invariant2 Z d) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (b ⊞₂ d) ⊞₂ (a ⊞₂ c) := by
  have iA := indep_pair_of_pair_indep hAB h
  have gb := fb.mono (fst_factors_through_pair B Z)
  have gc := hcFixed.mono (snd_factors_through_pair B Z)
  have hMono := fd.mono (snd_factors_through_pair B Z)
  rw [← (dist_box_and_assoc_of_indep iA hInPolar fa gb (fixed_box gc hMono)).2, box_comm (b ⊞₂ d),
    ← (dist_box_and_assoc_of_indep iA hInPolar fa gc (fixed_box gb hMono)).2, box_comm c d,
    (dist_box_and_assoc_of_indep (indep_of_determined_left h (snd_factors_through_pair A B)) nb fb fd hcFixed).2, box_comm _ c]
theorem proj_pair_box_of_indep {A : SampleDomain → Γ} {B : SampleDomain → Δ} {Z : SampleDomain → Θ} {C : SampleDomain → Λ}
    (hAB : Indep A B) (h : Indep (pair2 A B) Z) (hC : determinedBy C Z) {a b u : W.M.F} (hInPolar : InFixedPolar a)
    (fa : Invariant2 A a) (nb : InFixedPolar b) (fb : Invariant2 B b) (hu : Invariant2 Z u) :
    stabilizerProj (pair2 A C) ((a ⊞₂ b) ⊞₂ u) = a ⊞₂ stabilizerProj C u := by
  have iA := indep_pair_of_pair_indep hAB h
  rw [← (dist_box_and_assoc_of_indep iA hInPolar fa (fb.mono (fst_factors_through_pair B Z)) (hu.mono (snd_factors_through_pair B Z))).2]
  exact pair_proj_nested_box_of_indep iA (indep_of_determined_left h (snd_factors_through_pair A B)) hC hInPolar fa nb fb hu
end EquivariantPartitions
end AuxiliaryTheory.PrimeCoordinates
