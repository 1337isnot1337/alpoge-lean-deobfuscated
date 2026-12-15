/- Reading edition
Defines exact and approximate shift relations for equivariant filtration families and
derives projection estimates, transitivity, entropy continuity, and bounds on Gram
pairings and norms.
-/

module

public import P.PrimeCoordinates.I.IndependentFiltrationsAndPolarCones
import P.PrimeCoordinates.S.StabilizerAndSupportProjections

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

variable [W.IsDense]
private theorem gram_box_eq_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x)
    (hy : Invariant2 Z' y) (hu : Invariant2 Z' u) : pairing2 (x ⊞₂ y) u = pairing2 y u := by
  have zero : InFixedPolar (0 : W.M.F) := fun p _ => (inner_zero_left2 p).le
  simpa using (indep_product_formulas h hN zero ((box_zero x).symm ▸ hN) hx (stabilizer_fixed_closed_subcone Z).1.zero hy hu).2.1

private theorem dist_proj_sub_fixed_norm_le {I I' : Finset CoordSlot} (hd : Disjoint I I') {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
    (hDataZ : DependsOn Z (I : Set CoordSlot)) (hZ' : DependsOn Z' (I' : Set CoordSlot)) {x y u : W.M.F} (hx : SupportedOn I x)
    (hy : SupportedOn I' y) (hN : InFixedPolar x) (hu : Invariant2 (pair2 Z Z') u) :
    dist x (stabilizerProj Z x) - norm2 (fixedProj y) ≤ dist (x ⊞₂ y) u := by
  have cc := (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2
  have profile_le_add_abs := (lipschitz_proj ((supported_on_closed_subcone (X := W.M.F) I).1.closed_convex_nonempty (supported_on_closed_subcone I).2)).dist_le_mul (x ⊞₂ y) u
  change dist (supportProj I _) (supportProj I _) ≤ _ at profile_le_add_abs
  rw [supportProj_box_eq_box_fixedProj hd hN hx hy, support_proj_eq_stabilizer_proj hd hDataZ hZ' hu, NNReal.coe_one, one_mul] at profile_le_add_abs
  have controlled_approx_of_same_point : dist x (stabilizerProj Z x) ≤ dist x (stabilizerProj Z u) := dist_proj_le cc x (proj_mem cc u)
  have degree_blockSum_ge := dist_triangle x (x ⊞₂ fixedProj y) (stabilizerProj Z u)
  rw [dist_self_box] at degree_blockSum_ge
  linarith

theorem dist_pair_proj_sq_le_of_disjoint {I I' : Finset CoordSlot} (hd : Disjoint I I') {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : DependsOn Z (I : Set CoordSlot))
    (hZ' : DependsOn Z' (I' : Set CoordSlot)) {x y : W.M.F} (hx : SupportedOn I x) (hy : SupportedOn I' y) (hN : InFixedPolar x)
    (hN₀ : InFixedPolar (stabilizerProj Z x)) : dist (stabilizerProj (pair2 Z Z') (x ⊞₂ y)) (stabilizerProj Z x ⊞₂ stabilizerProj Z' y) ^ 2 ≤
      2 * dist x (stabilizerProj Z x) * norm2 (fixedProj (stabilizerProj Z' y)) := by
  obtain ⟨cone, closed⟩ := stabilizer_fixed_closed_subcone (X := W.M.F) (pair2 Z Z')
  obtain ⟨fx, hStab2, -⟩ := subcone_projection_estimates (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 x
  obtain ⟨hFixE, hyPolar, -⟩ := subcone_projection_estimates (stabilizer_fixed_closed_subcone Z').1 (stabilizer_fixed_closed_subcone Z').2 y
  have projectiveNumerator := norm_sq_eq_proj_sq_add_dist_sq (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 x
  change Invariant2 Z (stabilizerProj Z x) at fx
  change Invariant2 Z' (stabilizerProj Z' y) at hFixE
  change pairing2 x (stabilizerProj Z x) = norm2 (stabilizerProj Z x) ^ 2 at hStab2
  change pairing2 y (stabilizerProj Z' y) = norm2 (stabilizerProj Z' y) ^ 2 at hyPolar
  change _ = norm2 (stabilizerProj Z x) ^ 2 + dist x (stabilizerProj Z x) ^ 2 at projectiveNumerator
  generalize hx₀ : stabilizerProj Z x = x₀ at *
  generalize hy₀ : stabilizerProj Z' y = y₀ at *
  have hDepX := fx.supported_on_of_depends_on hDataZ
  have hYFixed := hFixE.supported_on_of_depends_on hZ'
  have step₁ : norm2 (stabilizerProj (pair2 Z Z') (x ⊞₂ y)) ≤ norm2 (stabilizerProj (pair2 Z Z') (x ⊞₂ y₀)) :=
    norm_proj_le cone closed fun u hu => hy₀ ▸ gram_box_le_stabilizerProj hd hZ' hN hx hy fun g J hg r hIndexJ =>
      hu g (funext fun ω => Prod.ext (congrFun (Renaming.rename_eq_of_disjoint r hIndexJ hDataZ) ω) (congrFun hg ω))
  have eventually_low_gap_top := dist_proj_sub_fixed_norm_le hd hDataZ hZ' hx hYFixed hN (proj_mem (cone.closed_convex_nonempty closed) (x ⊞₂ y₀))
  have projectiveDenominator := norm_sq_eq_proj_sq_add_dist_sq cone closed (x ⊞₂ y₀)
  rw [hx₀] at eventually_low_gap_top
  rw [normOf_box_sq, gram_eq_zero_of_disjoint_support hd hN hx hYFixed] at projectiveDenominator
  have step₂ : norm2 (stabilizerProj (pair2 Z Z') (x ⊞₂ y₀)) ^ 2 ≤
      norm2 x₀ ^ 2 + norm2 y₀ ^ 2 + 2 * dist x x₀ * norm2 (fixedProj y₀) := by
    have a₀ : 0 ≤ dist x x₀ := dist_nonneg
    have b₀ := normOf_nonneg (fixedProj y₀)
    have d₀ : 0 ≤ dist (x ⊞₂ y₀) (proj {y | Invariant2 (pair2 Z Z') y} (x ⊞₂ y₀)) := dist_nonneg
    rw [stabilizerProj]
    rcases le_total (dist x x₀) (norm2 (fixedProj y₀)) with h | h <;> nlinarith
  have hGramBound2 : norm2 x₀ ^ 2 + norm2 y₀ ^ 2 ≤ pairing2 (x ⊞₂ y) (x₀ ⊞₂ y₀) := by
    have h₁ := inner_box_left_of_compatible (x ⊞₂ y) x₀ y₀
    have h₂ := inner_box_left_of_compatible x₀ x y
    have h₃ := inner_box_left_of_compatible y₀ x y
    rw [gram_eq_zero_of_disjoint_support hd hN₀ hDepX hy, inner_comm x₀, inner_comm x₀] at h₂
    rw [inner_comm y₀, inner_comm y₀, inner_comm y₀, gram_eq_zero_of_disjoint_support hd hN hx hYFixed] at h₃
    linarith
  have mem : x₀ ⊞₂ y₀ ∈ {v : W.M.F | Invariant2 (pair2 Z Z') v} :=
    cone.box _ (fx.mono (fst_factors_through_pair Z Z')) _ (hFixE.mono (snd_factors_through_pair Z Z'))
  have controlled_approx_of_same_point := (subcone_projection_estimates cone closed (x ⊞₂ y)).2.2.2.2 _ mem
  rw [normOf_box_sq, gram_eq_zero_of_disjoint_support hd hN₀ hDepX hYFixed, dist_comm] at controlled_approx_of_same_point
  have sq := pow_le_pow_left₀ (normOf_nonneg _) step₁ 2
  rw [stabilizerProj] at sq ⊢
  linarith
theorem dist_pair_proj_sq_le_of_indep {Z₁ : SampleDomain → Γ'} {Z₂ : SampleDomain → Δ'} (h : Indep Z₁ Z₂) {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : determinedBy Z Z₁)
    (hZ' : determinedBy Z' Z₂) {x y : W.M.F} (hx : Invariant2 Z₁ x) (hy : Invariant2 Z₂ y) (hN : InFixedPolar x) (hN₀ : InFixedPolar (stabilizerProj Z x)) :
    dist (stabilizerProj (pair2 Z Z') (x ⊞₂ y)) (stabilizerProj Z x ⊞₂ stabilizerProj Z' y) ^ 2 ≤
      2 * dist x (stabilizerProj Z x) * norm2 (fixedProj (stabilizerProj Z' y)) := by
  obtain ⟨g, I, I', hd, h₁, h₂⟩ := exists_injective_variable_code h
  have := dist_pair_proj_sq_le_of_disjoint hd (dependsOn_of_determinedBy h₁ (determinedBy_rename hDataZ g)) (dependsOn_of_determinedBy h₂ (determinedBy_rename hZ' g))
    ((hx.smul g).supported_on_of_depends_on h₁) ((hy.smul g).supported_on_of_depends_on h₂) (hN.g g) (smul_stabilizer_proj g Z x ▸ hN₀.g g)
  rwa [← smul_box2, ← smul_stabilizer_proj, ← smul_stabilizer_proj, ← smul_box2, (fixed_proj_invariant_and_fixed g _).1, _root_.dist_smul g,
    show pair2 (rename2 g Z) (rename2 g Z') = rename2 g (pair2 Z Z') from rfl, ← smul_stabilizer_proj, _root_.dist_smul g] at this
omit [W.IsDense] in
private theorem stabilizer_proj_eq_of_fixed {Z : SampleDomain → Γ} {x : W.M.F} (h : Invariant2 Z x) : stabilizerProj Z x = x :=
  proj_eq_self ((stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2) h
theorem pair_proj_box_of_indep {Z₁ : SampleDomain → Γ} {Z₃ : SampleDomain → Θ} {Z : SampleDomain → Γ'} (h : Indep Z₁ Z₃) (hDataZ : determinedBy Z Z₃) {x₁ u : W.M.F}
    (n₁ : InFixedPolar x₁) (f₁ : Invariant2 Z₁ x₁) (hu : Invariant2 Z₃ u) : stabilizerProj (pair2 Z₁ Z) (x₁ ⊞₂ u) = x₁ ⊞₂ stabilizerProj Z u := by
  have := dist_pair_proj_sq_le_of_indep h (factors_through_self Z₁) hDataZ f₁ hu n₁ ((stabilizer_proj_eq_of_fixed f₁).symm ▸ n₁)
  rw [stabilizer_proj_eq_of_fixed f₁, dist_self, mul_zero, zero_mul] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
theorem proj_box_eq_of_indep {Z₂ : SampleDomain → Δ} {Z₃ : SampleDomain → Θ} {Z : SampleDomain → Γ'} (h : Indep Z₂ Z₃) (hDataZ : determinedBy Z Z₃) {x₂ u : W.M.F}
    (n₂ : InFixedPolar x₂) (f₂ : Invariant2 Z₂ x₂) (hu : Invariant2 Z₃ u) : stabilizerProj Z (x₂ ⊞₂ u) = stabilizerProj Z u :=
  proj_eq_of_inner_eq_on_subcone (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 fun _ hWitness => gram_box_eq_of_indep h n₂ f₂ hu (Invariant2.mono hWitness hDataZ)
theorem pair_proj_nested_box_of_indep {Z₁ : SampleDomain → Γ} {Z₂ : SampleDomain → Δ} {Z₃ : SampleDomain → Θ} {Z : SampleDomain → Γ'} (h₁ : Indep Z₁ (pair2 Z₂ Z₃)) (h₂ : Indep Z₂ Z₃)
    (hDataZ : determinedBy Z Z₃) {x₁ x₂ u : W.M.F} (n₁ : InFixedPolar x₁) (f₁ : Invariant2 Z₁ x₁) (n₂ : InFixedPolar x₂) (f₂ : Invariant2 Z₂ x₂)
    (hu : Invariant2 Z₃ u) : stabilizerProj (pair2 Z₁ Z) (x₁ ⊞₂ (x₂ ⊞₂ u)) = x₁ ⊞₂ stabilizerProj Z u := by
  rw [pair_proj_box_of_indep h₁ (fun _ _ e => hDataZ _ _ (congrArg Prod.snd e)) n₁ f₁
    ((stabilizer_fixed_closed_subcone _).1.box _ (f₂.mono (fst_factors_through_pair Z₂ Z₃)) _ (hu.mono (snd_factors_through_pair Z₂ Z₃))), proj_box_eq_of_indep h₂ hDataZ n₂ f₂ hu]

variable [Fintype Γ] [AddCommGroup Γ]
omit [W.IsDense] in
theorem app_le_app_iff {x y : (SampleDomain → Γ) → W.M.F} : Le x y ↔ ApproxLe 0 x y := by simp only [Le, ApproxLe, dist_le_zero]
omit [W.IsDense] in
theorem approx_le_iff_shift_invariant {δ : ℝ} {x y : (SampleDomain → Γ) → W.M.F} : ApproxLe δ x y ↔ ∀ E', Uniform2 E' → ApproxShiftInvariant δ x E' id (y E') :=
  ⟨fun h E' hEPrime E hE hi => h E E' (nondegenerate_pair_iff.2 ⟨hE, hEPrime, hi⟩),
    fun h E E' hE => let ⟨a, b, c⟩ := nondegenerate_pair_iff.1 hE; h E' b E a c⟩
omit [W.IsDense] in
theorem approx_shift_of_one_input {δ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {Z : SampleDomain → Δ} {f : Δ → Γ} {y : W.M.F}
    (hy : Invariant2 Z y) {E : SampleDomain → Γ} (hE : Uniform2 E) (hi : Indep E Z)
    (h : dist (x (fun ω => E ω + f (Z ω)) ⊞₂ y) (x E ⊞₂ y) ≤ δ) : ApproxShiftInvariant δ x Z f y := by
  intro E' hEPrime hi'
  obtain ⟨g, rfl, keep⟩ := EquivariantIndependence.exists_renaming_of_fiberCount_eq hE hEPrime hi hi'
  rw [← _root_.dist_smul g, smul_box2, smul_box2, hy g keep, hx g E hE, hx g _ (shift hE hi f).1] at h
  have maskedPushforward : rename2 g (fun ω => E ω + f (Z ω)) = fun ω => rename2 g E ω + f (rename2 g Z ω) := rfl
  rwa [maskedPushforward, keep] at h
omit [W.IsDense] in
theorem Le.smul {x y : (SampleDomain → Γ) → W.M.F} (h : Le x y) (c : ℝ≥0) : Le (fun E => c • x E) fun E => c • y E :=
  fun E E' hE => by rw [← smul_box, ← smul_box, h E E' hE]
omit [W.IsDense] in
theorem partition_element_le_self : Le (partitionValue W : (SampleDomain → Γ) → W.M.F) (partitionValue W) := fun E E' hE => by
  obtain ⟨u, -, ind⟩ := nondegenerate_pair_iff.1 hE
  rw [← (partitionElement_pair_of_indep ind).1, ← (partitionElement_pair_of_indep (shift u ind fun c => c).2).1]
  exact partitionElement_eq_of_refines (determined_comp (fun p : Γ × Γ => (p.1 + p.2, p.2)) (pair2 E E')) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂
set_option linter.unusedSectionVars false in
omit [W.IsDense] in
theorem partition_equivariant_polar : EquivariantPolarFamily (partitionValue W : (SampleDomain → Γ) → W.M.F) := ⟨partitionElement_equivariant, fun _ hE => polar_partitionElement hE.1⟩
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.shift_nsmul {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) (h : Le x y) (m : ℕ) {E E' : SampleDomain → Γ}
    (hE : Uniform2 (pair2 E E')) : x (fun ω => E ω + m • E' ω) ⊞₂ y E' = x E ⊞₂ y E' := by
  obtain ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 hE
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨v, hIndep13⟩ := shift u ind (m • ·)
    simp only [succ_nsmul, ← add_assoc]
    exact (h _ E' (nondegenerate_pair_iff.2 ⟨v, u', hIndep13⟩)).trans ih
theorem ApproxShiftInvariant.box {δ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) {Z : SampleDomain → Δ} {f : Δ → Γ} {y y' : W.M.F}
    (hy : Invariant2 Z y) (hy' : Invariant2 Z y') (h : ApproxShiftInvariant δ x Z f y) : ApproxShiftInvariant δ x Z f (y ⊞₂ y') := by
  intro E hE hi
  obtain ⟨v, ind⟩ := shift hE hi f
  rw [(dist_box_and_assoc_of_indep hi (hx.outputNode E hE) (hx.eqv.perm_apply_eq_of_fixes_torsion hE) hy hy').2,
    (dist_box_and_assoc_of_indep ind (hx.outputNode _ v) (hx.eqv.perm_apply_eq_of_fixes_torsion v) hy hy').2]
  exact (dist_box_eq_of_compatible _ _ _ _).trans (by rw [dist_self, add_zero]; exact h E hE hi)
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
theorem Le.mono_partition_scale {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ rhoPrime : ℝ≥0} (h : Le x fun E => ϱ • partitionValue W E) (hRhoBound : ϱ ≤ rhoPrime) :
    Le x fun E => rhoPrime • partitionValue W E := fun E E' hE => by
  obtain ⟨c, rfl⟩ := exists_add_of_le hRhoBound
  rw [← box_smul_assoc, ← box_smul_assoc, h E E' hE]
theorem gram_nonneg_of_le_self {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (hf : Le x x) {E : SampleDomain → Γ} (hE : Uniform2 E) {u : W.M.F}
    (hu : FixedByFiniteCoordStabilizer u) : 0 ≤ pairing2 (x E) u := by
  obtain ⟨I, hI⟩ := hu
  obtain ⟨D, hD, ind⟩ := exists_nondegenerate_indep Γ (hE.1.pair2 (coordinate_restriction_nondegenerate I).1)
  obtain ⟨v, hIndep13⟩ := shift hD ind Prod.fst
  have hFixed7 := hI.mono (snd_factors_through_pair E (restrictTo I))
  have sum : (fun ω => D ω + E ω) = fun ω => E ω + D ω := funext fun _ => add_comm _ _
  have flat := hf E D (nondegenerate_pair_iff.2 ⟨hE, hD, (indep_fst_of_indep_pair ind).symm⟩)
  have low := inner_box_left_of_compatible u (x fun ω => D ω + E ω) (x D)
  rw [inner_comm u, inner_comm u, inner_comm u, gram_eq_zero_of_indep hIndep13 (hx.outputNode _ v) (hx.eqv.perm_apply_eq_of_fixes_torsion v) hFixed7,
    gram_eq_zero_of_indep ind (hx.outputNode _ hD) (hx.eqv.perm_apply_eq_of_fixes_torsion hD) hFixed7, sum, flat, box_comm,
    gram_box_eq_of_indep ind (hx.outputNode _ hD) (hx.eqv.perm_apply_eq_of_fixes_torsion hD) ((hx.eqv.perm_apply_eq_of_fixes_torsion hE).mono (fst_factors_through_pair E _)) hFixed7] at low
  simpa using low

omit [W.IsDense] [Fintype Γ] [AddCommGroup Γ] in
private theorem fixed_smul_partition {Z : SampleDomain → Δ} (hDataZ : Loc Z) (ϱ : ℝ≥0) : Invariant2 Z (ϱ • partitionValue W Z) :=
  (stabilizer_fixed_closed_subcone Z).1.smul ϱ _ (partitionElement_fixedByStabilizer hDataZ)
omit [Fintype Γ] [AddCommGroup Γ] in
private theorem box_pair_partition_decompose {D : SampleDomain → Γ} {T : SampleDomain → Θ} {Z : SampleDomain → Δ} (h : Indep D T) (hDataZ : determinedBy Z T) {a : W.M.F}
    (ha : Invariant2 T a) (ϱ : ℝ≥0) : a ⊞₂ ϱ • partitionValue W (pair2 D Z) = (a ⊞₂ ϱ • partitionValue W D) ⊞₂ ϱ • partitionValue W Z ∧
      a ⊞₂ ϱ • partitionValue W (pair2 D Z) = ϱ • partitionValue W D ⊞₂ (a ⊞₂ ϱ • partitionValue W Z) := by
  have n := (polar_partitionElement (W := W) h.1).smul ϱ
  have hFixedPair := (fixed_smul_partition (W := W) (h.2.1.of_determined hDataZ) ϱ).mono hDataZ
  have e₁ := (dist_box_and_assoc_of_indep h n (fixed_smul_partition h.1 ϱ) ha hFixedPair).2
  have e₂ := (dist_box_and_assoc_of_indep h n (fixed_smul_partition h.1 ϱ) hFixedPair ha).2
  rw [← smul_box, ← (partitionElement_pair_of_indep (h.mono (factors_through_self D) hDataZ)).1, box_comm _ a, box_comm _ a] at e₂
  exact ⟨by rw [← e₂, e₁, box_comm _ a], e₂.symm⟩
private theorem grid_shift_dist_le {δ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : ApproxLe δ x fun E => ϱ • partitionValue W E) {A D : SampleDomain → Γ} {Z : SampleDomain → Δ} (t : GridBoundary A D Z) :
    dist (x (fun ω => A ω + D ω) ⊞₂ ϱ • partitionValue W (pair2 D Z)) (x A ⊞₂ ϱ • partitionValue W (pair2 D Z)) ≤ δ := by
  have t' := t.left Prod.fst
  rw [(box_pair_partition_decompose t.indep_right_pair (snd_factors_through_pair _ Z) ((hx.perm_apply_eq_of_fixes_torsion t.nondegA).mono (fst_factors_through_pair _ Z)) ϱ).1,
    (box_pair_partition_decompose t'.indep_right_pair (snd_factors_through_pair _ Z) ((hx.perm_apply_eq_of_fixes_torsion t'.nondegA).mono (fst_factors_through_pair _ Z)) ϱ).1]
  exact (dist_box_eq_of_compatible _ _ _ _).trans (by rw [dist_self, add_zero]; exact h A D t.exists_uniform_multiplier_of_lifts)
theorem approx_shift_le_twice_error {δ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : ApproxLe δ x fun E => ϱ • partitionValue W E)
    {Z : SampleDomain → Δ} (hDataZ : Loc Z) (κ : Δ → Γ) : ApproxShiftInvariant (2 * δ) x Z κ (ϱ • partitionValue W Z) := by
  intro E hE hi
  obtain ⟨D, t⟩ := exists_gridBoundary hE hi
  have hShiftEq := grid_shift_dist_le hx h t
  have move₂ := grid_shift_dist_le hx h ((t.left fun p => κ p.2).right fun z => -κ z)
  have target_matches : partitionValue W (pair2 (fun ω => D ω + -κ (Z ω)) Z) = partitionValue W (pair2 D Z) :=
    partitionElement_eq_of_refines (determined_comp (fun p : Γ × Δ => (p.1 + -κ p.2, p.2)) (pair2 D Z)) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (add_right_cancel (e₁.trans (congrArg (fun z => D ω' + -κ z) e₂.symm))) e₂
  have sum : (fun ω => E ω + κ (Z ω) + (D ω + -κ (Z ω))) = fun ω => E ω + D ω := funext fun _ => by abel
  rw [target_matches, sum] at move₂
  have f₁ : Invariant2 (pair2 E Z) (x fun ω => E ω + κ (Z ω)) :=
    (hx.perm_apply_eq_of_fixes_torsion (shift hE hi κ).1).mono (determined_comp (fun p : Γ × Δ => p.1 + κ p.2) (pair2 E Z))
  have f₂ : Invariant2 (pair2 E Z) (x E) := (hx.perm_apply_eq_of_fixes_torsion hE).mono (fst_factors_through_pair E Z)
  have hFixedPair := (fixed_smul_partition (W := W) hDataZ ϱ).mono (snd_factors_through_pair E Z)
  rw [← (dist_box_and_assoc_of_indep t.indep_right_pair ((polar_partitionElement t.nondegD.1).smul ϱ) (fixed_smul_partition t.nondegD.1 ϱ)
      ((stabilizer_fixed_closed_subcone _).1.box _ f₁ _ hFixedPair) ((stabilizer_fixed_closed_subcone _).1.box _ f₂ _ hFixedPair)).1,
    ← (box_pair_partition_decompose t.indep_right_pair (snd_factors_through_pair E Z) f₁ ϱ).2, ← (box_pair_partition_decompose t.indep_right_pair (snd_factors_through_pair E Z) f₂ ϱ).2]
  exact (dist_triangle_left _ _ _).trans (by linarith)
theorem shift_eq_of_le_partition {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : Le x fun E => ϱ • partitionValue W E) {E : SampleDomain → Γ}
    {Z : SampleDomain → Δ} (hE : Uniform2 E) (hi : Indep E Z) (κ : Δ → Γ) :
    x (fun ω => E ω + κ (Z ω)) ⊞₂ ϱ • partitionValue W Z = x E ⊞₂ ϱ • partitionValue W Z :=
  dist_le_zero.1 ((approx_shift_le_twice_error hx (app_le_app_iff.1 h) hi.2.1 κ E hE hi).trans_eq (mul_zero 2))

omit [AddCommGroup Γ] in
private theorem grid_box_reassociate {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y) {A D : SampleDomain → Γ} {Z : SampleDomain → Δ}
    {z : W.M.F} (hz : Invariant2 Z z) (t : GridBoundary A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.perm_apply_eq_of_fixes_torsion t.nondegA).mono (fst_factors_through_pair A Z)
  have hFixedPair := hz.mono (snd_factors_through_pair A Z)
  have n := hy.outputNode D t.nondegD
  have hFixE := hy.eqv.perm_apply_eq_of_fixes_torsion t.nondegD
  exact ⟨by rw [(dist_box_and_assoc_of_indep t.indep_right_pair n hFixE fx hFixedPair).2, box_comm (y D)],
    by rw [box_comm (x A), (dist_box_and_assoc_of_indep t.indep_right_pair n hFixE hFixedPair fx).2]⟩
set_option linter.unusedVariables false in
theorem shift_invariant_of_le {x y : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y) (h : Le x y) {Z : SampleDomain → Δ} (hDataZ : Loc Z) {f : Δ → Γ}
    {z : W.M.F} (hz : Invariant2 Z z) (h' : ApproxShiftInvariant 0 y Z f z) : ApproxShiftInvariant 0 x Z f z := by
  have hShiftEq : ∀ {A D : SampleDomain → Γ}, GridBoundary A D Z →
      y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(grid_box_reassociate hx hy hz t).1, (grid_box_reassociate hx hy hz (t.left Prod.fst)).1, h _ _ t.exists_uniform_multiplier_of_lifts]
  have move₂ : ∀ {A D : SampleDomain → Γ}, GridBoundary A D Z →
      y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z) = y D ⊞₂ (x A ⊞₂ z) := fun t => by
    rw [(grid_box_reassociate hx hy hz t).2, (grid_box_reassociate hx hy hz (t.right f)).2, dist_le_zero.1 (h' _ t.nondegD t.indZ)]
  intro E hE hi
  obtain ⟨D, t⟩ := exists_gridBoundary hE hi
  have sum : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have comm : y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z) = y D ⊞₂ (x E ⊞₂ z) := by
    rw [← hShiftEq (t.left fun p => f p.2), ← move₂ ((t.left fun p => f p.2).left Prod.fst), sum,
      hShiftEq (t.right f), move₂ t]
  have f₁ : Invariant2 (pair2 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.perm_apply_eq_of_fixes_torsion (shift hE hi f).1).mono (determined_comp (fun p : Γ × Δ => p.1 + f p.2) (pair2 E Z))
  have hFixedPair := hz.mono (snd_factors_through_pair E Z)
  rw [← (dist_box_and_assoc_of_indep t.indep_right_pair (hy.outputNode D t.nondegD) (hy.eqv.perm_apply_eq_of_fixes_torsion t.nondegD) ((stabilizer_fixed_closed_subcone _).1.box _ f₁ _ hFixedPair)
    ((stabilizer_fixed_closed_subcone _).1.box _ ((hx.perm_apply_eq_of_fixes_torsion hE).mono (fst_factors_through_pair E Z)) _ hFixedPair)).1, comm, dist_self]
theorem Le.trans {x y z : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y) (hz : Eqv z) (h : Le x y) (h' : Le y z) :
    Le x z := app_le_app_iff.2 (approx_le_iff_shift_invariant.2 fun E hE => shift_invariant_of_le hx hy h hE.1 (hz.perm_apply_eq_of_fixes_torsion hE) (approx_le_iff_shift_invariant.1 (app_le_app_iff.1 h') E hE))

omit [W.IsDense] in
private theorem dist_partition_add_le_entropy {D V : SampleDomain → Γ} (hD : Uniform2 D) (hV : Loc V) (hD' : Uniform2 fun ω => D ω + V ω) :
    dist (partitionValue W fun ω => D ω + V ω) (partitionValue W D) ≤ 2 * √(H V) := by
  have combinedPresentationMatrix : H (pair2 (fun ω => D ω + V ω) D) ≤ H D + H V :=
    (entropy_le_of_determined_aux (hD.1.pair2 hV) (determined_comp (fun p : Γ × Γ => (p.1 + p.2, p.1)) (pair2 D V))).trans (joint_entropy_le_add hD.1 hV)
  have target_matches : H (fun ω => D ω + V ω) = H D := hD'.H.trans hD.H.symm
  have root : √(H (pair2 (fun ω => D ω + V ω) D) - H D) ≤ √(H V) := Real.sqrt_le_sqrt (by linarith)
  have := dist_partitionElement_le (W := W) hD'.1 hD.1
  rw [target_matches] at this
  linarith
theorem AsympMonotone {δ : ℝ} {x : (SampleDomain → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0} (h : ApproxLe δ x fun E => ϱ • partitionValue W E)
    {E₁ E₂ : SampleDomain → Γ} (h₁ : Uniform2 E₁) (h₂ : Uniform2 E₂) :
    dist (x E₁) (x E₂) ≤ 2 * δ + 4 * ϱ * √(H fun ω => E₁ ω - E₂ ω) := by
  obtain ⟨D, hD, ind⟩ := exists_nondegenerate_indep Γ (h₁.1.pair2 h₂.1)
  obtain ⟨hD', hIndep13⟩ := shift hD ind fun p => p.1 - p.2
  have controlled_approx_of_same_point := dist_partition_add_le_entropy (W := W) hD ((h₁.1.pair2 h₂.1).comp fun p => p.1 - p.2) hD'
  have hShiftEq := h E₁ D (nondegenerate_pair_iff.2 ⟨h₁, hD, (indep_fst_of_indep_pair ind).symm⟩)
  have move₂ := h E₂ _ (nondegenerate_pair_iff.2 ⟨h₂, hD', (indep_snd_of_indep_pair hIndep13).symm⟩)
  have sum : (fun ω => E₂ ω + (D ω + (E₁ ω - E₂ ω))) = fun ω => E₁ ω + D ω := funext fun _ => by abel
  have swap : ∀ a : W.M.F, dist (a ⊞₂ ϱ • partitionValue W fun ω => D ω + (E₁ ω - E₂ ω)) (a ⊞₂ ϱ • partitionValue W D) ≤
      ϱ * (2 * √(H fun ω => E₁ ω - E₂ ω)) := fun a =>
    (dist_box_eq_of_compatible _ _ _ _).trans (by
      rw [dist_self, zero_add, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left controlled_approx_of_same_point ϱ.2)
  have cancel := (dist_box_and_assoc_of_indep ind ((polar_partitionElement (W := W) hD.1).smul ϱ) (fixed_smul_partition hD.1 ϱ)
    ((hx.perm_apply_eq_of_fixes_torsion h₁).mono (fst_factors_through_pair E₁ E₂)) ((hx.perm_apply_eq_of_fixes_torsion h₂).mono (snd_factors_through_pair E₁ E₂))).1
  rw [sum] at move₂
  rw [← cancel, box_comm _ (x E₁), box_comm _ (x E₂)]
  have hDistTri := dist_triangle_left (x E₁ ⊞₂ ϱ • partitionValue W D) (x E₂ ⊞₂ ϱ • partitionValue W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • partitionValue W D)
  have hDistFour := dist_triangle4 (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • partitionValue W D)
    (x (fun ω => E₁ ω + D ω) ⊞₂ ϱ • partitionValue W fun ω => D ω + (E₁ ω - E₂ ω))
    (x E₂ ⊞₂ ϱ • partitionValue W fun ω => D ω + (E₁ ω - E₂ ω)) (x E₂ ⊞₂ ϱ • partitionValue W D)
  have hSwapDist := (dist_comm _ _).trans_le (swap (x fun ω => E₁ ω + D ω))
  have swap₂ := swap (x E₂)
  linarith
theorem gram_lower_of_approx_shift {δ : ℝ} {q : (SampleDomain → Γ) → W.M.F} (hq : EquivariantPolarFamily q) {ϱ : ℝ≥0} (h : Le q fun E => ϱ • partitionValue W E) {Z : SampleDomain → Δ}
    (hDataZ : Loc Z) {f : Δ → Γ} (hf : Uniform2 (f ∘ Z)) {y : W.M.F} (hy : Invariant2 Z y) (h' : ApproxShiftInvariant δ q Z f y) :
    norm2 (q (f ∘ Z)) ^ 2 - δ * norm2 (q (f ∘ Z)) ≤ pairing2 (q (f ∘ Z)) y := by
  obtain ⟨E, hE, ind⟩ := exists_nondegenerate_indep Γ hDataZ
  obtain ⟨hS, hIndep13⟩ := shift hE ind f
  obtain ⟨B, hB, hB'⟩ := hE.exists_representative_of_blocks ind
  have hqFixed : Invariant2 Z (q (f ∘ Z)) := (hq.eqv.perm_apply_eq_of_fixes_torsion hf).mono (determined_comp f Z)
  have flat := h (f ∘ Z) E (nondegenerate_pair_iff.2 ⟨hf, hE, (ind.mono (factors_through_self E) (determined_comp f Z)).symm⟩)
  have sum : (fun ω => (f ∘ Z) ω + E ω) = fun ω => E ω + f (Z ω) := funext fun _ => add_comm _ _
  rw [sum] at flat
  beta_reduce at flat
  generalize hs : q (fun ω => E ω + f (Z ω)) = s at flat
  have norm : norm2 s = norm2 (q (f ∘ Z)) := hs ▸ norm_eq_of_equivariant_nondegenerate hq.eqv hS hf
  have low := inner_box_left_of_compatible s s y
  have trace_zero_on_real_span : pairing2 s y = 0 := hs ▸ gram_eq_zero_of_indep hIndep13 (hq.outputNode _ hS) (hq.eqv.perm_apply_eq_of_fixes_torsion hS) hy
  have profile_le_add_abs := (inner_sub_le_norm_mul_dist s (s ⊞₂ y) (q E ⊞₂ y)).trans
    (mul_le_mul_of_nonneg_left (hs ▸ h' E hE ind) (normOf_nonneg s))
  rw [inner_self, trace_zero_on_real_span, norm] at low
  rw [norm] at profile_le_add_abs
  have up := inner_box_left_of_compatible (q E ⊞₂ y) s (ϱ • partitionValue W E)
  have off : ∀ v : W.M.F, Invariant2 Z v → Orthogonal2 (B.top W) (B.neg2 W) v := fun v hWitness =>
    (B.of_equiv2.compatible_iff_inner_add_eq_zero v).1 (SignedDigitExpansion.cancelsOnSteps_of_adapted (hWitness.agreeOff hB'))
  have admissibleMultiplicityFamilies : Orthogonal2 (B.top W) (B.neg2 W) (q E ⊞₂ y) :=
    Orthogonal2.box B.of_equiv2 ((B.of_equiv2.compatible_iff_inner_add_eq_zero _).1 (SignedDigitExpansion.cancelsOnSteps_of_on ((hq.eqv.perm_apply_eq_of_fixes_torsion hE).on hB.ge))) (off y hy)
  rw [flat, ← hB.top, Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero B.of_equiv2 ϱ) ((off _ hqFixed).smul_left2 ϱ) (admissibleMultiplicityFamilies.smul_left2 ϱ),
    gram_box_eq_of_indep ind (hq.outputNode E hE) (hq.eqv.perm_apply_eq_of_fixes_torsion hE) hy hqFixed, inner_comm _ s, inner_comm y] at up
  linarith
theorem norm_le_of_approx_le {δ : ℝ} {y q : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (hq : EquivariantPolarFamily q) (h : ApproxLe δ y q) {E : SampleDomain → Γ} (hE : Uniform2 E) :
    norm2 (y E) ≤ norm2 (q E) + norm2 (fixedProj (y E)) + δ := by
  obtain ⟨E', hEPrime, ind⟩ := exists_nondegenerate_indep Γ hE.1
  obtain ⟨hS, hShiftIndep4⟩ := shift hE ind.symm fun c => c
  have hIndepAdd : Indep E fun ω => E ω + E' ω := by
    simpa only [add_comm] using (shift hEPrime ind fun c => c).2.symm
  have n := hq.outputNode E' hEPrime
  have hqFixed := hq.eqv.perm_apply_eq_of_fixes_torsion hEPrime
  have stabilizer_proj_eq_of_cond_indep : ∀ v : W.M.F, Invariant2 (fun ω => E ω + E' ω) v → GloballyFixed (stabilizerProj E v) := fun v hWitness => by
    rw [stabilizer_proj_eq_fixed_of_indep hIndepAdd hWitness]
    exact fun g => (fixed_proj_invariant_and_fixed g v).2
  have key := eq_zero_of_zsmul_eq_zero globally_fixed_closed_subcone.1 globally_fixed_closed_subcone.2 (stabilizer_fixed_closed_subcone E).1 (stabilizer_fixed_closed_subcone E).2 (stabilizer_fixed_closed_subcone fun ω => E ω + E' ω).1
    (stabilizer_fixed_closed_subcone _).2 stabilizer_proj_eq_of_cond_indep (q E' ⊞₂ y E)
  change norm2 (stabilizerProj E _) ^ 2 + norm2 (stabilizerProj _ _) ^ 2 ≤ _ + norm2 (fixedProj _) ^ 2 at key
  rw [proj_box_eq_of_indep ind (factors_through_self E) n hqFixed (hy.perm_apply_eq_of_fixes_torsion hE), stabilizer_proj_eq_of_fixed (hy.perm_apply_eq_of_fixes_torsion hE), (invariantPart_and_polar_box_of_indep ind n hqFixed (hy.perm_apply_eq_of_fixes_torsion hE)).1,
    normOf_box_sq, gram_eq_zero_of_indep ind n hqFixed (hy.perm_apply_eq_of_fixes_torsion hE), norm_eq_of_equivariant_nondegenerate hq.eqv hEPrime hE] at key
  have profile_le_add_abs := (lipschitz_proj ((stabilizer_fixed_closed_subcone (X := W.M.F) fun ω => E ω + E' ω).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2)).dist_le_mul
    (q E' ⊞₂ y fun ω => E ω + E' ω) (q E' ⊞₂ y E)
  change dist (stabilizerProj _ _) (stabilizerProj _ _) ≤ _ at profile_le_add_abs
  have controlled_approx_of_same_point := h E E' (nondegenerate_pair_iff.2 ⟨hE, hEPrime, ind.symm⟩)
  rw [box_comm _ (q E'), box_comm _ (q E')] at controlled_approx_of_same_point
  rw [proj_box_eq_of_indep hShiftIndep4.symm (factors_through_self _) n hqFixed (hy.perm_apply_eq_of_fixes_torsion hS), stabilizer_proj_eq_of_fixed (hy.perm_apply_eq_of_fixes_torsion hS), NNReal.coe_one, one_mul] at profile_le_add_abs
  have degree_blockSum_ge := dist_triangle (y fun ω => E ω + E' ω) (stabilizerProj (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) 0
  have target_matches := norm_eq_of_equivariant_nondegenerate hy hS hE
  have short : norm2 (stabilizerProj (fun ω => E ω + E' ω) (q E' ⊞₂ y E)) ≤ norm2 (q E) + norm2 (fixedProj (y E)) :=
    abs_le_of_sq_le_sq' (by nlinarith [mul_nonneg (normOf_nonneg (q E)) (normOf_nonneg (fixedProj (y E)))])
      (add_nonneg (normOf_nonneg _) (normOf_nonneg _)) |>.2
  change norm2 _ ≤ _ + norm2 _ at degree_blockSum_ge
  linarith

end AuxiliaryTheory.PrimeCoordinates
