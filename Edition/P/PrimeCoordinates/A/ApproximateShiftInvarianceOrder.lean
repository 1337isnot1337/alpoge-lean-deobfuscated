/- Reading edition
Defines approximate shift invariance and approximate ordering of equivariant families
indexed by random variables, proves projection estimates for independent box sums, and
derives distance and Gram bounds from scaled partition elements.
-/

module

public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

import P.PrimeCoordinates.F.FixedPointProjectionStabilizer

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace EquivariantIndependence

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ Θ Γ' Δ' : Type}

def ApproxShiftInvariant [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x : (SampleDomain → Γ) → W.M.F) (Z : SampleDomain → Δ) (f : Δ → Γ)
    (y : W.M.F) : Prop :=
  ∀ E, Uniform2 E → Indep E Z → dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ

def ApproxLe [Fintype Γ] [AddCommGroup Γ] (δ : ℝ) (x y : (SampleDomain → Γ) → W.M.F) : Prop :=
  ∀ E E', Uniform2 (pair2 E E') → dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ

def Le [Fintype Γ] [AddCommGroup Γ] (x y : (SampleDomain → Γ) → W.M.F) : Prop :=
  ∀ E E', Uniform2 (pair2 E E') → x (fun ω => E ω + E' ω) ⊞₂ y E' = x E ⊞₂ y E'

structure EquivariantPolarFamily [Fintype Γ] (x : (SampleDomain → Γ) → W.M.F) : Prop where
  eqv : Eqv x
  outputNode : ∀ E, Uniform2 E → InFixedPolar (x E)

private theorem gram_box_ge_sum (x y x' y' : W.M.F) :
    pairing2 x x' + pairing2 x y' + (pairing2 y x' + pairing2 y y') ≤ pairing2 (x ⊞₂ y) (x' ⊞₂ y') := by
  have h1 := inner_box_left_of_compatible (x ⊞₂ y) x' y'
  have h2 := inner_box_left_of_compatible x' x y
  have h3 := inner_box_left_of_compatible y' x y
  rw [inner_comm (x ⊞₂ y) x', inner_comm (x ⊞₂ y) y'] at h1
  linarith [inner_comm x' x, inner_comm x' y, inner_comm y' x, inner_comm y' y]

private theorem zero_mem_fixed_polar : InFixedPolar (0 : W.M.F) := fun p _ => by simp [pairing2, norm2, dist_comm]

private theorem renaming_fixes_of_disjoint {Γ : Type} {Z : SampleDomain → Γ} {I I' : Finset CoordSlot} {g : RenamingGroup}
    (hDataZ : DependsOn Z ↑I) (hg : Renaming (↑g) I') (hDisjoint21 : Disjoint I I') : rename2 g Z = Z := by
  funext ω
  refine hDataZ fun i hi => ?_
  have h := hg.1 ((g : Equiv.Perm SampleDomain).symm ω)
  simp only [Equiv.apply_symm_apply] at h
  exact (congrFun h ⟨i, Finset.disjoint_left.mp hDisjoint21 hi⟩).symm

private theorem stabilizer_proj_pythagoras {Γ : Type} (Z : SampleDomain → Γ) (y : W.M.F) : Invariant2 Z (stabilizerProj Z y) ∧ pairing2 y
    (stabilizerProj Z y) = norm2 (stabilizerProj Z y) ^ 2 ∧ norm2 y ^ 2 = norm2 (stabilizerProj Z y) ^ 2 + dist y (stabilizerProj Z y) ^ 2 :=
  have h := subcone_projection_estimates (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1 (stabilizer_fixed_closed_subcone Z).2 y
  ⟨h.1, h.2.1, EquivariantIndependence.norm_sq_eq_proj_sq_add_dist_sq (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 y⟩

private theorem closed_convex_set_fixed_by_stabilizer2 {Γ : Type} (Z : SampleDomain → Γ) : CompleteCATZeroSpace.ClosedConvexSet {p : W.M.F | Invariant2 Z p} :=
  IsBoxCone.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2

private theorem determined_by_of_factor {α β : Type} {X : SampleDomain → α} {Y : SampleDomain → β} (F : β → α)
    (h : ∀ ω, X ω = F (Y ω)) : determinedBy X Y := fun ω ω' e => by rw [h, h, e]

private theorem box_reassoc_of_indep2 [W.IsDense] [Fintype Γ] {x y : (SampleDomain → Γ) → W.M.F}
    (hx : Eqv x) (hy : EquivariantPolarFamily y)
    {A D : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : EquivariantIndependence.GridBoundary A D Z) {z : W.M.F} (hz : Invariant2 Z z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = x A ⊞₂ (y D ⊞₂ z) := by
  have hind := (Indep.box_assoc2 h.indA h.indepDZ).2
  have hxA := Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion hx h.nondegA) (EquivariantIndependence.fst_factors_through_pair A Z)
  have hZFixedByPair := Invariant2.mono hz (EquivariantIndependence.snd_factors_through_pair A Z)
  have c := fun {u v : W.M.F} (hu : Invariant2 (pair2 A Z) u) (hWitness : Invariant2 (pair2 A Z) v) =>
    (dist_box_and_assoc_of_indep hind (hy.outputNode D h.nondegD) (Eqv.perm_apply_eq_of_fixes_torsion hy.eqv h.nondegD) hu hWitness).2
  exact ⟨by rw [c hxA hZFixedByPair, box_comm (y D)], by rw [box_comm (x A) z, c hZFixedByPair hxA, box_comm _ (x A)]⟩

private theorem shift_invariant_of_approx_le [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {a b : ℝ}
    {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y) (hxy : ApproxLe a x y) {Z : SampleDomain → Δ} {f : Δ → Γ}
    {z : W.M.F} (hz : Invariant2 Z z) (hyz : ApproxShiftInvariant b y Z f z) : ApproxShiftInvariant (2 * a + 2 * b) x Z f z := by
  intro E hE hIndepPairZ
  obtain ⟨D, hD⟩ := EquivariantIndependence.exists_gridBoundary hE hIndepPairZ
  have hYZAtD := hyz D hD.nondegD hD.indepDZ
  have hm := EquivariantIndependence.GridBoundary.left hD fun p => -p.1
  have hp := EquivariantIndependence.GridBoundary.left hD fun p => f p.2
  dsimp only at hm hp
  have hm' := EquivariantIndependence.GridBoundary.right hm f
  have hp' := EquivariantIndependence.GridBoundary.right hp f
  have s1 := hxy _ D (EquivariantIndependence.GridBoundary.exists_uniform_multiplier_of_lifts hm)
  have hXYAtPair := hxy _ _ (EquivariantIndependence.GridBoundary.exists_uniform_multiplier_of_lifts hm')
  simp only [add_assoc, neg_add_cancel, add_zero, neg_add_cancel_left] at s1 hXYAtPair
  set eMinusD : SampleDomain → Γ := fun ω => E ω + -D ω
  set VarsInRange : SampleDomain → Γ := fun ω => E ω + f (Z ω)
  set D' : SampleDomain → Γ := fun ω => D ω + f (Z ω)
  have reg := fun {A D''} (h : EquivariantIndependence.GridBoundary A D'' Z) => box_reassoc_of_indep2 hx hy h hz
  have d1 := dist_box_eq_of_compatible (x VarsInRange) (y D ⊞₂ z) (x VarsInRange) (y D' ⊞₂ z)
  have d2 := dist_box_eq_of_compatible (x VarsInRange ⊞₂ y D') z (x eMinusD ⊞₂ y D') z
  have d3 := dist_box_eq_of_compatible (x eMinusD) (y D' ⊞₂ z) (x eMinusD) (y D ⊞₂ z)
  have hPairComparison := dist_box_eq_of_compatible (x eMinusD ⊞₂ y D) z (x E ⊞₂ y D) z
  rw [← (reg hp).2, ← (reg hp').2] at d1
  rw [← (reg hp').1, ← (reg hm').1] at d2
  rw [← (reg hm').2, ← (reg hm).2] at d3
  rw [← (reg hm).1, ← (reg hD).1] at hPairComparison
  simp only [dist_self, add_zero, zero_add] at d1 d2 d3 hPairComparison
  have hZFixedByEZ := Invariant2.mono hz (EquivariantIndependence.snd_factors_through_pair E Z)
  have hxE := Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion hx hE) (EquivariantIndependence.fst_factors_through_pair E Z)
  have hxF := Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion hx hp.nondegA)
    (EquivariantIndependence.determined_comp (fun p : Γ × Δ => p.1 + f p.2) (pair2 E Z))
  rw [← (dist_box_and_assoc_of_indep (Indep.box_assoc2 hD.indA hD.indepDZ).2 (hy.outputNode D hD.nondegD)
    (Eqv.perm_apply_eq_of_fixes_torsion hy.eqv hD.nondegD) (fun g hg => by rw [smul_box2, hxF g hg, hZFixedByEZ g hg])
    (fun g hg => by rw [smul_box2, hxE g hg, hZFixedByEZ g hg])).1]
  linarith [dist_triangle4 (y D' ⊞₂ (x VarsInRange ⊞₂ z)) (y D' ⊞₂ (x eMinusD ⊞₂ z)) (y D ⊞₂ (x eMinusD ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_triangle (y D ⊞₂ (x VarsInRange ⊞₂ z)) (y D' ⊞₂ (x VarsInRange ⊞₂ z))
    (y D ⊞₂ (x E ⊞₂ z)), dist_comm (y D ⊞₂ z) (y D' ⊞₂ z), dist_comm (x eMinusD ⊞₂ y D) (x E ⊞₂ y D)]

private theorem equivariant_polar_family_smul_partition [Fintype Γ] (ϱ : NNReal) : EquivariantPolarFamily fun E : SampleDomain → Γ => ϱ • partitionValue W E :=
  ⟨fun g E hE => by rw [smul_comm, partitionElement_equivariant g E hE], fun E hE p hp => by
    rw [inner_smul_left2]
    exact mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg (polar_partitionElement hE.1 p hp)⟩

private theorem partition_shift_invariant_zero [Fintype Γ] [AddCommGroup Γ] (ϱ : NNReal) {Z : SampleDomain → Δ} (κ : Δ → Γ) :
    ApproxShiftInvariant 0 (fun E : SampleDomain → Γ => ϱ • partitionValue W E) Z κ (ϱ • partitionValue W Z) := by
  intro D hD hDAux
  have hShearDetermined := EquivariantIndependence.determined_comp (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (pair2 D Z)
  have hInvShearDetermined := EquivariantIndependence.determined_comp (fun p : Γ × Δ => (p.1 - κ p.2, p.2))
    (pair2 (fun ω => D ω + κ (Z ω)) Z)
  simp only [add_sub_cancel_right] at hShearDetermined hInvShearDetermined
  rw [← MetricCone.smul_box, ← MetricCone.smul_box, ← (partitionElement_pair_of_indep (EquivariantIndependence.shift hD hDAux κ).2).1,
    ← (partitionElement_pair_of_indep hDAux).1, partitionElement_eq_of_refines (W := W) hShearDetermined hInvShearDetermined, dist_self]

variable [W.IsDense]

theorem dist_pair_proj_sq_le_of_disjoint {I I' : Finset CoordSlot} (hd : Disjoint I I') {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
    (hDataZ : DependsOn Z (I : Set CoordSlot)) (hZ' : DependsOn Z' (I' : Set CoordSlot)) {x y : W.M.F}
    (hx : SupportedOn I x) (hy : SupportedOn I' y) (hN : InFixedPolar x) (hN₀ : InFixedPolar (stabilizerProj Z x)) :
    dist (stabilizerProj (pair2 Z Z') (x ⊞₂ y)) (stabilizerProj Z x ⊞₂ stabilizerProj Z' y) ^ 2 ≤
      2 * dist x (stabilizerProj Z x) * norm2 (fixedProj (stabilizerProj Z' y)) := by
  obtain ⟨hxF, hxProj, hxn⟩ := stabilizer_proj_pythagoras Z x
  obtain ⟨yComponent, hyProj, -⟩ := stabilizer_proj_pythagoras Z' y
  set x₀ := stabilizerProj Z x
  set y₀ := stabilizerProj Z' y
  set p := stabilizerProj (pair2 Z Z') (x ⊞₂ y₀)
  have hSupportedXZero : SupportedOn I x₀ := stabilizer_proj_supported_on hDataZ x
  have hSupportedYZero : SupportedOn I' y₀ := stabilizer_proj_supported_on hZ' y
  have e1 : pairing2 x y₀ = 0 := gram_eq_zero_of_disjoint_support hd hN hx hSupportedYZero
  have e2 : pairing2 x₀ y₀ = 0 := gram_eq_zero_of_disjoint_support hd hN₀ hSupportedXZero hSupportedYZero
  have hGramYProjZero : pairing2 y x₀ = 0 := by rw [inner_comm]; exact gram_eq_zero_of_disjoint_support hd hN₀ hSupportedXZero hy
  obtain ⟨hc, hPairSubcone⟩ := stabilizer_fixed_closed_subcone (X := W.M.F) (pair2 Z Z')
  have hu : Invariant2 (pair2 Z Z') (x₀ ⊞₂ y₀) := hc.box _ (Invariant2.mono hxF fun _ _ h => congrArg Prod.fst h) _
    (Invariant2.mono yComponent fun _ _ h => congrArg Prod.snd h)
  have hA : norm2 (stabilizerProj (pair2 Z Z') (x ⊞₂ y)) ≤ norm2 p :=
    EquivariantIndependence.norm_proj_le hc hPairSubcone fun v hWitness => EquivariantIndependence.gram_box_le_stabilizerProj hd hZ' hN hx hy
      fun g J hg' hg hStabilizesPair => hWitness g (by
        show (fun ω => (rename2 g Z ω, rename2 g Z' ω)) = pair2 Z Z'
        rw [renaming_fixes_of_disjoint hDataZ hg hStabilizesPair.symm, hg'])
  have hC : dist x x₀ - norm2 (fixedProj y₀) ≤ dist (x ⊞₂ y₀) p := by
    obtain ⟨hIndexProperty, hSupportWitness⟩ := supported_on_closed_subcone (X := W.M.F) I
    have h1 : dist (supportProj I (x ⊞₂ y₀)) (supportProj I p) ≤ dist (x ⊞₂ y₀) p := by
      simpa [supportProj] using (CompleteCATZeroSpace.lipschitz_proj (IsBoxCone.closed_convex_nonempty hIndexProperty hSupportWitness)).dist_le_mul _ p
    have hPFixedByPair : Invariant2 (pair2 Z Z') p := (subcone_projection_estimates hc hPairSubcone _).1
    rw [EquivariantIndependence.supportProj_box_eq_box_fixedProj hd hN hx hSupportedYZero, support_proj_eq_stabilizer_proj hd hDataZ hZ' hPFixedByPair] at h1
    obtain ⟨hFixedClosed, hStabilizerWitness⟩ := stabilizer_fixed_closed_subcone (X := W.M.F) Z
    have hProjDistSqLe : dist x x₀ ^ 2 + dist x₀ (stabilizerProj Z p) ^ 2 ≤ dist x (stabilizerProj Z p) ^ 2 :=
      (CompleteCATZeroSpace.proj_mem_and_pythagorean (IsBoxCone.closed_convex_nonempty hFixedClosed hStabilizerWitness) x).2 _ (stabilizer_proj_pythagoras Z p).1
    have hDistTriangle3 := dist_triangle x (x ⊞₂ fixedProj y₀) (stabilizerProj Z p)
    rw [MetricCone.dist_self_box] at hDistTriangle3
    nlinarith [sq_nonneg (dist x₀ (stabilizerProj Z p)), dist_nonneg (x := x) (y := x₀),
      dist_nonneg (x := x) (y := stabilizerProj Z p)]
  have hB : norm2 p ^ 2 ≤ norm2 x₀ ^ 2 + norm2 y₀ ^ 2 + 2 * dist x x₀ * norm2 (fixedProj y₀) := by
    have hw : norm2 (x ⊞₂ y₀) ^ 2 = norm2 p ^ 2 + dist (x ⊞₂ y₀) p ^ 2 :=
      EquivariantIndependence.norm_sq_eq_proj_sq_add_dist_sq hc hPairSubcone _
    rw [normOf_box_sq, e1, hxn] at hw
    rcases le_total (dist x x₀) (norm2 (fixedProj y₀)) with h | h <;>
      nlinarith [dist_nonneg (x := x) (y := x₀), normOf_nonneg (fixedProj y₀),
        dist_nonneg (x := x ⊞₂ y₀) (y := p)]
  have hz : dist (x₀ ⊞₂ y₀) (stabilizerProj (pair2 Z Z') (x ⊞₂ y)) ^ 2 ≤ norm2 (stabilizerProj (pair2 Z Z') (x ⊞₂ y)) ^ 2 -
      (2 * pairing2 (x ⊞₂ y) (x₀ ⊞₂ y₀) - norm2 (x₀ ⊞₂ y₀) ^ 2) :=
    (subcone_projection_estimates hc hPairSubcone (x ⊞₂ y)).2.2.2.2 _ hu
  have hip := gram_box_ge_sum x y x₀ y₀
  rw [hxProj, e1, hGramYProjZero, hyProj] at hip
  have hNormSumSq : norm2 (x₀ ⊞₂ y₀) ^ 2 = norm2 x₀ ^ 2 + norm2 y₀ ^ 2 := by rw [normOf_box_sq, e2]; ring
  have hA2 := pow_le_pow_left₀ (normOf_nonneg _) hA 2
  rw [dist_comm]
  nlinarith

theorem dist_pair_proj_sq_le_of_indep {Z₁ : SampleDomain → Γ'} {Z₂ : SampleDomain → Δ'} (h : Indep Z₁ Z₂) {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
    (hDataZ : determinedBy Z Z₁) (hZ' : determinedBy Z' Z₂) {x y : W.M.F} (hx : Invariant2 Z₁ x) (hy : Invariant2 Z₂ y) (hN : InFixedPolar x)
    (hN₀ : InFixedPolar (stabilizerProj Z x)) : dist (stabilizerProj (pair2 Z Z') (x ⊞₂ y)) (stabilizerProj Z x ⊞₂ stabilizerProj Z' y) ^ 2 ≤ 2 * dist x
    (stabilizerProj Z x) * norm2 (fixedProj (stabilizerProj Z' y)) := by
  obtain ⟨g, I, I', hDisjoint21, hI, hI'⟩ := EquivariantIndependence.exists_injective_variable_code h
  have e : ∀ {Γ : Type} (Z : SampleDomain → Γ) (u : W.M.F), stabilizerProj (rename2 g Z) (g • u) = g • stabilizerProj Z u :=
    fun Z u => (smul_stabilizer_proj g Z u).symm
  have h := dist_pair_proj_sq_le_of_disjoint (Z := rename2 g Z) (Z' := rename2 g Z') hDisjoint21
    (EquivariantIndependence.dependsOn_of_determinedBy hI fun _ _ h => hDataZ _ _ h)
    (EquivariantIndependence.dependsOn_of_determinedBy hI' fun _ _ h => hZ' _ _ h)
    ((Invariant2.smul hx g).supported_on_of_depends_on hI) ((Invariant2.smul hy g).supported_on_of_depends_on hI')
    (hN.g g) (e Z x ▸ hN₀.g g)
  rw [← smul_box2, show pair2 (rename2 g Z) (rename2 g Z') = rename2 g (pair2 Z Z') from rfl, e, e, e, ← smul_box2,
    (fixed_proj_invariant_and_fixed _ _).1] at h
  simpa only [_root_.dist_smul] using h

theorem pair_proj_box_of_indep {Z₁ : SampleDomain → Γ} {Z₃ : SampleDomain → Θ} {Z : SampleDomain → Γ'} (h : Indep Z₁ Z₃)
    (hDataZ : determinedBy Z Z₃) {x₁ u : W.M.F}
    (n₁ : InFixedPolar x₁) (f₁ : Invariant2 Z₁ x₁) (hu : Invariant2 Z₃ u) : stabilizerProj (pair2 Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ stabilizerProj Z u := by
  have hProjFixesX : stabilizerProj Z₁ x₁ = x₁ := CompleteCATZeroSpace.proj_eq_self
      (IsBoxCone.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z₁).1 (stabilizer_fixed_closed_subcone Z₁).2) f₁
  have h := dist_pair_proj_sq_le_of_indep h (fun _ _ h => h) hDataZ f₁ hu n₁ (by rw [hProjFixesX]; exact n₁)
  rw [hProjFixesX, dist_self, mul_zero, zero_mul] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

theorem proj_box_eq_of_indep {Z₂ : SampleDomain → Δ} {Z₃ : SampleDomain → Θ} {Z : SampleDomain → Γ'} (h : Indep Z₂ Z₃) (hDataZ : determinedBy Z Z₃)
    {x₂ u : W.M.F} (n₂ : InFixedPolar x₂) (f₂ : Invariant2 Z₂ x₂) (hu : Invariant2 Z₃ u) : stabilizerProj Z (x₂ ⊞₂ u) = stabilizerProj Z u := by
  refine proj_eq_of_inner_eq_on_subcone (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 fun v hWitness => ?_
  have h' := (indep_product_formulas h n₂ zero_mem_fixed_polar (by rw [box_zero]; exact n₂) f₂ (fun g _ => action_zero g) hu
    (Invariant2.mono hWitness hDataZ)).2.1
  rwa [zero_box, show pairing2 x₂ (0 : W.M.F) = 0 by simp [pairing2, norm2], zero_add] at h'

theorem pair_proj_nested_box_of_indep {Z₁ : SampleDomain → Γ} {Z₂ : SampleDomain → Δ} {Z₃ : SampleDomain → Θ} {Z : SampleDomain → Γ'}
    (h₁ : Indep Z₁ (pair2 Z₂ Z₃)) (h₂ : Indep Z₂ Z₃) (hDataZ : determinedBy Z Z₃) {x₁ x₂ u : W.M.F}
    (n₁ : InFixedPolar x₁) (f₁ : Invariant2 Z₁ x₁) (n₂ : InFixedPolar x₂) (f₂ : Invariant2 Z₂ x₂) (hu : Invariant2 Z₃ u) : stabilizerProj (pair2 Z₁ Z)
    (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ stabilizerProj Z u := by
  have hfix : Invariant2 (pair2 Z₂ Z₃) (x₂ ⊞₂ u) :=
    (stabilizer_fixed_closed_subcone (pair2 Z₂ Z₃)).1.box _ (Invariant2.mono f₂ fun _ _ h => congrArg Prod.fst h) _
      (Invariant2.mono hu fun _ _ h => congrArg Prod.snd h)
  rw [pair_proj_box_of_indep h₁ (fun _ _ h => hDataZ _ _ (congrArg Prod.snd h)) n₁ f₁ hfix,
    proj_box_eq_of_indep h₂ hDataZ n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]

omit [W.IsDense] in
theorem app_le_app_iff {x y : (SampleDomain → Γ) → W.M.F} : Le x y ↔ ApproxLe 0 x y := by
  unfold Le ApproxLe; simp only [dist_le_zero]

omit [W.IsDense] in
theorem approx_le_iff_shift_invariant {δ : ℝ} {x y : (SampleDomain → Γ) → W.M.F} : ApproxLe δ x y ↔ ∀ E', Uniform2 E' → ApproxShiftInvariant δ x E'
    id (y E') := by
  exact ⟨fun h E' hRenamed E hE hind => h E E' (nondegenerate_pair_iff.2 ⟨hE, hRenamed, hind⟩), fun h E E' hPairNondegenerate =>
    have ⟨hE, hRenamed, hind⟩ := nondegenerate_pair_iff.1 hPairNondegenerate
    h E' hRenamed E hE hind⟩

omit [W.IsDense] in
theorem approx_shift_of_one_input {δ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {Z : SampleDomain → Δ} {f : Δ → Γ}
    {y : W.M.F} (hy : Invariant2 Z y) {E : SampleDomain → Γ} (hE : Uniform2 E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : ApproxShiftInvariant δ x Z f y := by
  intro E' hRenamed hIndepPrime
  obtain ⟨g, rfl, hTransformSpec⟩ := EquivariantIndependence.exists_renaming_of_fiberCount_eq hE hRenamed hi hIndepPrime
  have hWitness : rename2 g (fun ω => E ω + f (Z ω)) = fun ω => rename2 g E ω + f (Z ω) := by
    conv_rhs => rw [← hTransformSpec]
    rfl
  rwa [← hWitness, ← hx g _ (EquivariantIndependence.shift hE hi f).1, ← hx g E hE, ← hy g hTransformSpec,
    ← smul_box2, ← smul_box2, _root_.dist_smul]

omit [W.IsDense] in
theorem Le.smul {x y : (SampleDomain → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le
    (fun E => c • x E) fun E => c • y E := by
  intro E E' hu
  show (c • x _) ⊞₂ (c • y E') = (c • x E) ⊞₂ (c • y E')
  rw [← MetricCone.smul_box, ← MetricCone.smul_box, h E E' hu]

omit [W.IsDense] in
theorem partition_element_le_self : Le (partitionValue W : (SampleDomain → Γ) → W.M.F) (partitionValue W) := by
  intro E E' hu
  obtain ⟨hE, -, hEEPrimeIndep⟩ := nondegenerate_pair_iff.1 hu
  have hs : Indep (fun ω => E ω + E' ω) E' := (EquivariantIndependence.shift hE hEEPrimeIndep id).2
  rw [← (partitionElement_pair_of_indep hs).1, ← (partitionElement_pair_of_indep hEEPrimeIndep).1]
  refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;> simp only [pair2, Prod.mk.injEq] at h ⊢
  · exact ⟨by rw [h.1, h.2], h.2⟩
  · exact ⟨add_right_cancel (b := E' ω) (by rw [h.1, h.2]), h.2⟩

set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem partition_equivariant_polar : EquivariantPolarFamily (partitionValue W : (SampleDomain → Γ) → W.M.F) := by
  exact ⟨partitionElement_equivariant, fun _ hE => polar_partitionElement hE.1⟩

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.shift_nsmul {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ)
    {E E' : SampleDomain → Γ}
    (hE : Uniform2 (pair2 E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hE, hRenamed, hEEPrimeIndep⟩ := nondegenerate_pair_iff.1 hE
    have hs := EquivariantIndependence.shift hE hEEPrimeIndep fun e => m • e
    rw [← ih, ← h (fun ω => E ω + m • E' ω) E' (nondegenerate_pair_iff.2 ⟨hs.1, hRenamed, hs.2⟩)]
    simp only [succ_nsmul, add_assoc]

theorem ApproxShiftInvariant.box {δ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) {Z : SampleDomain → Δ} {f : Δ → Γ}
    {y y' : W.M.F}
    (hy : Invariant2 Z y) (hy' : Invariant2 Z y') (h : ApproxShiftInvariant δ x Z f y) : ApproxShiftInvariant δ x Z f (y ⊞₂ y') := by
  intro E hE hIndepPairZ
  have hs := EquivariantIndependence.shift hE hIndepPairZ f
  rw [(dist_box_and_assoc_of_indep hs.2 (hx.outputNode _ hs.1) (Eqv.perm_apply_eq_of_fixes_torsion hx.eqv hs.1) hy hy').2,
    (dist_box_and_assoc_of_indep hIndepPairZ (hx.outputNode E hE) (Eqv.perm_apply_eq_of_fixes_torsion hx.eqv hE) hy hy').2]
  exact (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE hIndepPairZ)

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.mono_partition_scale {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ secondWeight : ℝ≥0} (h : Le x fun E => ϱ • partitionValue W E)
    (hGammaLe10 : ϱ ≤ secondWeight) : Le x fun E => secondWeight • partitionValue W E := by
  intro E E' hu
  obtain ⟨t, rfl⟩ : ∃ t, secondWeight = ϱ + t := ⟨secondWeight - ϱ, (add_tsub_cancel_of_le hGammaLe10).symm⟩
  rw [← box_smul_assoc, ← box_smul_assoc]
  exact congrArg (· ⊞₂ (t • partitionValue W E')) (h E E' hu)

theorem gram_nonneg_of_le_self {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (hf : Le x x) {E : SampleDomain → Γ}
    (hE : Uniform2 E) {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) : 0 ≤ pairing2 (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, hDIndep⟩ := exists_nondegenerate_indep Γ (Loc.pair2 hE.1 (Locality.loc_restrict I))
  have hs := EquivariantIndependence.shift hD hDIndep fun p => p.1
  have hle := hf E D (nondegenerate_pair_iff.2 ⟨hE, hD, Indep.symm (EquivariantIndependence.indep_fst_of_indep_pair hDIndep)⟩)
  rw [show (fun ω => E ω + D ω) = fun ω => D ω + E ω from funext fun ω => add_comm _ _] at hle
  have hTranslateComparison := MetricCone.inner_box_left_of_compatible u (x fun ω => D ω + E ω) (x D)
  rw [MetricCone.inner_comm u, MetricCone.inner_comm u, gram_eq_zero_of_indep (EquivariantIndependence.indep_snd_of_indep_pair hs.2)
      (hx.outputNode _ hs.1) (Eqv.perm_apply_eq_of_fixes_torsion hx.eqv hs.1) hI, gram_eq_zero_of_indep
      (EquivariantIndependence.indep_snd_of_indep_pair hDIndep) (hx.outputNode D hD) (Eqv.perm_apply_eq_of_fixes_torsion hx.eqv hD) hI, hle,
    MetricCone.box_comm] at hTranslateComparison
  have hProductSqBound := (indep_product_formulas hDIndep (hx.outputNode D hD) zero_mem_fixed_polar
    (by rw [MetricCone.box_zero]; exact hx.outputNode D hD) (Eqv.perm_apply_eq_of_fixes_torsion hx.eqv hD)
    (fun g _ => action_zero g)
    (Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion hx.eqv hE) (EquivariantIndependence.fst_factors_through_pair E (restrictTo I)))
    (Invariant2.mono hI (EquivariantIndependence.snd_factors_through_pair E (restrictTo I)))).2.1
  rw [MetricCone.zero_box, MetricCone.inner_zero_right2, zero_add, MetricCone.inner_comm] at hProductSqBound
  linarith [MetricCone.inner_comm ((x D) ⊞₂ (x E)) u]

theorem approx_shift_le_twice_error {δ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : ApproxLe δ x fun E => ϱ • partitionValue W E)
    {Z : SampleDomain → Δ} (hDataZ : Loc Z) (κ : Δ → Γ) : ApproxShiftInvariant (2 * δ) x Z κ (ϱ • partitionValue W Z) := by
  simpa using shift_invariant_of_approx_le hx (equivariant_polar_family_smul_partition ϱ) h
    (fun g hg => by rw [smul_comm, partitionElement_fixedByStabilizer hDataZ g hg]) (partition_shift_invariant_zero ϱ κ)

theorem shift_eq_of_le_partition {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • partitionValue W E)
    {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (hi : Indep E Z) (κ : Δ → Γ) : x
    (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • partitionValue W Z = x E ⊞₂ ϱ • partitionValue W Z := by
  simpa using approx_shift_le_twice_error hx (app_le_app_iff.1 h) hi.2.1 κ E hE hi

set_option linter.unusedVariables false in
theorem shift_invariant_of_le {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y) (h : Le x y) {Z : SampleDomain → Δ} (hDataZ : Loc Z)
    {f : Δ → Γ} {z : W.M.F} (hz : Invariant2 Z z) (h' : ApproxShiftInvariant 0 y Z f z) : ApproxShiftInvariant 0 x Z f z := by
  simpa using shift_invariant_of_approx_le hx hy (app_le_app_iff.1 h) hz h'

theorem Le.trans {x y z : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y) (hz : Eqv z) (h : Le x y)
    (h' : Le y z) : Le x z := by
  refine app_le_app_iff.2 (approx_le_iff_shift_invariant.2 fun E hE => ?_)
  simpa using shift_invariant_of_approx_le hx hy (app_le_app_iff.1 h) (Eqv.perm_apply_eq_of_fixes_torsion hz hE) (approx_le_iff_shift_invariant.1 (app_le_app_iff.1 h') E hE)

theorem AsympMonotone {δ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : ApproxLe δ x fun E => ϱ • partitionValue W E)
    {E₁ E₂ : SampleDomain → Γ} (h₁ : Uniform2 E₁) (h₂ : Uniform2 E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  have : Nonempty Γ := ⟨0⟩
  have hPl : Loc (pair2 E₁ E₂) := Loc.pair2 h₁.1 h₂.1
  obtain ⟨A, hA, hAIndep⟩ := exists_nondegenerate_indep Γ hPl
  have hFirstDiffIndep := Indep.shearMatrix hA hAIndep fun p => Equiv.subLeft p.1
  have hFirstDiffNondegenerate : Uniform2 fun ω => E₁ ω - A ω := hFirstDiffIndep.1
  have hSecondDiffNondegenerate : Uniform2 fun ω => E₂ ω - A ω := (Indep.shearMatrix hA hAIndep fun p => Equiv.subLeft p.2).1
  have hIndepCase : ∀ {E : SampleDomain → Γ}, Uniform2 E → Indep A E →
      dist (x E ⊞₂ ϱ • partitionValue W fun ω => E ω - A ω) (x A ⊞₂ ϱ • partitionValue W fun ω => E ω - A ω) ≤ δ := by
    intro E hE hAEIndep
    have h := h A (fun ω => E ω - A ω) <| Uniform2.comp (nondegenerate_pair_iff.2
      ⟨hA, hE, hAEIndep⟩) (uniform_fibers_equiv ((Equiv.refl Γ).prodShear Equiv.subRight))
    rwa [show (fun ω => A ω + (E ω - A ω)) = E from funext fun ω => by abel] at h
  set c₁ := ϱ • partitionValue W fun ω => E₁ ω - A ω
  set c₂ := ϱ • partitionValue W fun ω => E₂ ω - A ω
  have hDistAddCancel : dist (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₁) = dist (x E₁) (x E₂) := by
    rw [box_comm (x E₁), box_comm (x E₂)]
    exact (dist_box_and_assoc_of_indep hFirstDiffIndep.2 ((equivariant_polar_family_smul_partition ϱ).outputNode _ hFirstDiffNondegenerate)
      (fun g hg => by rw [smul_comm, partitionElement_fixedByStabilizer hFirstDiffNondegenerate.1 g hg]) (Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion hx h₁)
      (EquivariantIndependence.fst_factors_through_pair E₁ E₂)) (Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion hx h₂) (EquivariantIndependence.snd_factors_through_pair E₁ E₂))).1
  have hVl : Loc fun ω => E₁ ω - E₂ ω := Loc.comp hPl fun p : Γ × Γ => p.1 - p.2
  have hbound : ∀ {Y : SampleDomain → Γ}, Loc Y →
      determinedBy (pair2 (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) (pair2 Y fun ω => E₁ ω - E₂ ω) →
      H (pair2 (fun ω => E₁ ω - A ω) fun ω => E₂ ω - A ω) ≤ H Y + H fun ω => E₁ ω - E₂ ω :=
    fun hY hf => (entropy_le_of_measurable (Loc.pair2 hY hVl) hf).trans (joint_entropy_le_add hY hVl)
  have hb₁ := hbound hSecondDiffNondegenerate.1 <| determined_by_of_factor (fun p => (p.1 + p.2, p.1)) fun ω =>
    Prod.ext (by dsimp only; abel) rfl
  have hb₂ := hbound hFirstDiffNondegenerate.1 <| determined_by_of_factor (fun p => (p.1, p.1 - p.2)) fun ω =>
    Prod.ext rfl (by dsimp only; abel)
  have hc : dist c₁ c₂ ≤ ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := by
    rw [dist_smul_smul2]
    refine mul_le_mul_of_nonneg_left ?_ ϱ.coe_nonneg
    linarith [dist_partition_element_le (W := W) hFirstDiffNondegenerate.1 hSecondDiffNondegenerate.1, Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₁),
      Real.sqrt_le_sqrt (sub_le_iff_le_add'.2 hb₂)]
  linarith [dist_triangle4 (x E₁ ⊞₂ c₁) (x A ⊞₂ c₁) (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_triangle (x E₁ ⊞₂ c₁) (x E₂ ⊞₂ c₂) (x E₂ ⊞₂ c₁), dist_comm (x A ⊞₂ c₂) (x E₂ ⊞₂ c₂),
    dist_comm c₂ c₁, dist_box_eq_of_compatible (x A) c₁ (x A) c₂, dist_box_eq_of_compatible (x E₂) c₂ (x E₂) c₁, dist_self (x A),
    dist_self (x E₂), hIndepCase h₁ (EquivariantIndependence.indep_fst_of_indep_pair hAIndep),
    hIndepCase h₂ (EquivariantIndependence.indep_snd_of_indep_pair hAIndep)]

theorem gram_lower_of_approx_shift {δ : ℝ} {q : (SampleDomain → Γ) → W.M.F} (hq : EquivariantPolarFamily q) {ϱ : ℝ≥0}
    (h : Le q fun E => ϱ • partitionValue W E) {Z : SampleDomain → Δ} (hDataZ : Loc Z) {f : Δ → Γ} (hf : Uniform2 (f ∘ Z))
    {y : W.M.F} (hy : Invariant2 Z y) (h' : ApproxShiftInvariant δ q Z f y) : norm2 (q (f ∘ Z)) ^ 2 - δ * norm2
    (q (f ∘ Z)) ≤ pairing2 (q (f ∘ Z)) y := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨I, hI⟩ := hDataZ
  obtain ⟨E, J, hIJ, hE, hB⟩ := exists_disjoint_uniform_copy Γ I
  have hBLoc := Locality.dependsOn_of_copySupport_is hB
  have hIndepPairZ : Indep E Z := indep_of_disjoint_supports hBLoc hI hIJ.symm
  have hS := EquivariantIndependence.shift hE hIndepPairZ f
  have hqV := Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion hq.eqv hf) (EquivariantIndependence.determined_comp f Z)
  have h₁ := (inner_sub_le_norm_mul_dist (q fun ω => E ω + f (Z ω)) _ _).trans
    (mul_le_mul_of_nonneg_left (h' E hE hIndepPairZ) (normOf_nonneg _))
  have h₂ := inner_box_left_of_compatible (q fun ω => E ω + f (Z ω)) (q fun ω => E ω + f (Z ω)) y
  rw [inner_self, gram_eq_zero_of_indep hS.2 (hq.outputNode _ hS.1) (Eqv.perm_apply_eq_of_fixes_torsion hq.eqv hS.1) hy, add_zero] at h₂
  have hCompIndepE : Indep (f ∘ Z) E := Indep.symm (Indep.mono hIndepPairZ
    (EquivariantIndependence.factors_through_self E) (EquivariantIndependence.determined_comp f Z))
  have hshift := h (f ∘ Z) E (nondegenerate_pair_iff.2 ⟨hf, hE, hCompIndepE⟩)
  simp only [Function.comp_apply, add_comm (f (Z _))] at hshift
  have hO := SignedDigitExpansion.of_equiv2 (W := W) (SignedDigitExpansion.copySupport J)
  have hDigitExpansion := SignedDigitExpansion.cancelsOnSteps_of_on (W := W) (B := SignedDigitExpansion.copySupport J) (show SupportedOn J ((1 : RenamingGroup)⁻¹ • q E)
    by rw [inv_one, one_smul]; exact (Eqv.perm_apply_eq_of_fixes_torsion hq.eqv hE).supported_on_of_depends_on hBLoc)
  have hFixedMemTop : ∀ {w : W.M.F}, Invariant2 Z w → (SignedDigitExpansion.top W (SignedDigitExpansion.copySupport J)).CancelsOnSteps
      (SignedDigitExpansion.neg2 W (SignedDigitExpansion.copySupport J)) w :=
    fun hw => SignedDigitExpansion.cancelsOnSteps_of_adapted (show StepsDisjointGenerated W J ((1 : RenamingGroup)⁻¹ • _) by
      rw [inv_one, one_smul]; exact SupportedOn.agreeOff (hw.supported_on_of_depends_on hI) hIJ.symm)
  have hSmulEstimate := (hO.smul ϱ).inner_box_left_of_compatible
    ((hO.smul ϱ).compatible_iff_params_ok.2 ((hO.compatible_iff_params_ok.1 (hFixedMemTop hqV)).smul_left2 ϱ))
    ((hO.smul ϱ).compatible_iff_params_ok.2 ((hO.compatible_iff_params_ok.1
        (hO.compatible_box hDigitExpansion (hFixedMemTop hy))).smul_left2 ϱ))
  rw [SignedDigitExpansion.Is.top hB] at hSmulEstimate
  have h₃ := inner_box_left_of_compatible (q E ⊞₂ y) (q fun ω => E ω + f (Z ω)) (ϱ • partitionValue W E)
  rw [hshift, hSmulEstimate] at h₃
  have hProductSqBound := (indep_product_formulas hIndepPairZ (hq.outputNode E hE) (fun p _ => by simp [pairing2, norm2, dist_comm])
    (by rw [box_zero]; exact hq.outputNode E hE) (Eqv.perm_apply_eq_of_fixes_torsion hq.eqv hE)
    (fixed_set_closed_subcone (X := W.M.F) {g | rename2 g E = E}).1.zero hy hqV).2.1
  rw [zero_box, show pairing2 (q E) (0 : W.M.F) = 0 by simp [pairing2, norm2]] at hProductSqBound
  rw [EquivariantIndependence.norm_eq_of_equivariant_nondegenerate hq.eqv hS.1 hf, inner_comm _ (q E ⊞₂ y)] at *
  rw [inner_comm (q (f ∘ Z))]
  linarith

theorem norm_le_of_approx_le {δ : ℝ} {y q : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (hq : EquivariantPolarFamily q) (h : ApproxLe δ y q)
    {E : SampleDomain → Γ} (hE : Uniform2 E) : norm2 (y E) ≤ norm2 (q E) + norm2 (fixedProj (y E)) + δ := by
  have : Nonempty Γ := ⟨0⟩
  obtain ⟨E', hRenamed, hEPrimeIndep⟩ := exists_nondegenerate_indep Γ hE.1
  have hEEPrimeIndep := Indep.symm hEPrimeIndep
  have hS := EquivariantIndependence.shift hE hEEPrimeIndep fun c => c
  have hS' : Indep (fun ω => E ω + E' ω) E := by
    simpa only [add_comm (E' _)] using (EquivariantIndependence.shift hRenamed hEPrimeIndep fun c => c).2
  have hd := h E E' (nondegenerate_pair_iff.2 ⟨hE, hRenamed, hEEPrimeIndep⟩)
  set F : SampleDomain → Γ := fun ω => E ω + E' ω
  have hQAtEPrime := hq.outputNode E' hRenamed
  have hQFixedAtEPrime := Eqv.perm_apply_eq_of_fixes_torsion hq.eqv hRenamed
  have hProjSumEqY : ∀ {G : SampleDomain → Γ}, Indep E' G → Invariant2 G (y G) → stabilizerProj G (y G ⊞₂ q E') = y G :=
    fun hG hYFixed => by
      rw [box_comm, proj_box_eq_of_indep hG (EquivariantIndependence.factors_through_self _) hQAtEPrime hQFixedAtEPrime hYFixed]
      exact CompleteCATZeroSpace.proj_eq_self (closed_convex_set_fixed_by_stabilizer2 _) hYFixed
  have hK₀ : IsBoxCone {p : W.M.F | GloballyFixed p} ∧ IsClosed {p : W.M.F | GloballyFixed p} := by
    simpa [GloballyFixed] using fixed_set_closed_subcone (X := W.M.F) Set.univ
  have hK₁ := fixed_set_closed_subcone (X := W.M.F) {g | rename2 g E = E}
  have hK₂ := fixed_set_closed_subcone (X := W.M.F) {g | rename2 g F = F}
  have hThreeWayEstimate := eq_zero_of_zsmul_eq_zero hK₀.1 hK₀.2 hK₁.1 hK₁.2 hK₂.1 hK₂.2 (fun v hWitness => by
      change stabilizerProj E v ∈ {p : W.M.F | GloballyFixed p}
      rw [stabilizer_proj_eq_fixed_of_indep (Z' := F) (Indep.symm hS') hWitness]
      exact CompleteCATZeroSpace.proj_mem (IsBoxCone.closed_convex_nonempty hK₀.1 hK₀.2) v) (y E ⊞₂ q E')
  change norm2 (stabilizerProj E (y E ⊞₂ q E')) ^ 2 + norm2 (stabilizerProj F (y E ⊞₂ q E')) ^ 2 ≤
    norm2 (y E ⊞₂ q E') ^ 2 + norm2 (fixedProj (y E ⊞₂ q E')) ^ 2 at hThreeWayEstimate
  have hp₀ : fixedProj (y E ⊞₂ q E') = fixedProj (y E) := by
    rw [box_comm]; exact (invariantPart_and_polar_box_of_indep hEPrimeIndep hQAtEPrime hQFixedAtEPrime (Eqv.perm_apply_eq_of_fixes_torsion hy hE)).1
  have hn : norm2 (y E ⊞₂ q E') ^ 2 = norm2 (y E) ^ 2 + norm2 (q E') ^ 2 := by
    rw [normOf_box_sq, inner_comm, gram_eq_zero_of_indep hEPrimeIndep hQAtEPrime hQFixedAtEPrime (Eqv.perm_apply_eq_of_fixes_torsion hy hE)]; ring
  rw [hProjSumEqY hEPrimeIndep (Eqv.perm_apply_eq_of_fixes_torsion hy hE), hp₀, hn, EquivariantIndependence.norm_eq_of_equivariant_nondegenerate hq.eqv hRenamed hE] at hThreeWayEstimate
  have hlip := (CompleteCATZeroSpace.lipschitz_proj (closed_convex_set_fixed_by_stabilizer2 (W := W) F)).dist_le_mul (y F ⊞₂ q E') (y E ⊞₂ q E')
  change dist (stabilizerProj F (y F ⊞₂ q E')) (stabilizerProj F (y E ⊞₂ q E')) ≤ 1 * _ at hlip
  rw [one_mul, hProjSumEqY (Indep.symm hS.2) (Eqv.perm_apply_eq_of_fixes_torsion hy hS.1)] at hlip
  have hDistTriangle3 : norm2 (y F) ≤ norm2 (stabilizerProj F (y E ⊞₂ q E')) + δ := by
    unfold norm2; linarith [dist_triangle (y F) (stabilizerProj F (y E ⊞₂ q E')) 0]
  rw [EquivariantIndependence.norm_eq_of_equivariant_nondegenerate hy hS.1 hE] at hDistTriangle3
  nlinarith [normOf_nonneg (stabilizerProj F (y E ⊞₂ q E')), normOf_nonneg (q E), normOf_nonneg (fixedProj (y E)),
    mul_nonneg (normOf_nonneg (q E)) (normOf_nonneg (fixedProj (y E)))]

end AuxiliaryTheory.PrimeCoordinates
