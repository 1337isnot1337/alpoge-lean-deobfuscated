/- Reading edition
Gathers projection estimates onto stabilizer-fixed convex sets, including
nonexpansiveness, norm triangle inequalities, and an entropy-based bound controlling
distances between support points of nearby random variables.
-/

module

public import P.AuxiliaryBounds.E.EntropyContinuityAndBoxCutEstimates
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (entropy_le_of_measurable indep_product_formulas stabilizer_proj_eq_of_cond_indep entropy_pair_sub_le_fano globally_fixed_closed_subcone dist_partition_element_le)
export _root_.AuxiliaryTheory.PrimeCoordinates (dist_pair_proj_sq_le_of_indep prob_rename)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TowerApproximation
export _root_.AuxiliaryTheory.PrimeCoordinates.TowerApproximation (conditional_indep_of_determined_by fst_factors_through_pair pair_determinedBy_restrict_union snd_factors_through_pair event_measure_le_add_of_imp_or prob_ne_comm)
export _root_.AuxiliaryTheory.PrimeCoordinates.TowerApproximation (prob_nonneg)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TowerApproximation
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TowerApproximation
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.TowerApproximation
open MetricCone

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ Θ : Type}

theorem dist_box_le_left (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using dist_box_eq_of_compatible x y x y'
theorem dist_box_le_right (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using dist_box_eq_of_compatible x y x' y
theorem norm_box_le_add (x y : W.M.F) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  simpa [norm2] using dist_box_eq_of_compatible x y 0 0
theorem stabilizer_fixed_set_complete_convex (Z : SampleDomain → Γ) : CompleteCATZeroSpace.ClosedConvexSet {y : W.M.F | Invariant2 Z y} :=
  (stabilizer_fixed_closed_subcone Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2
theorem dist_proj_le2 (Z : SampleDomain → Γ) (u u' : W.M.F) : dist (stabilizerProj Z u) (stabilizerProj Z u') ≤ dist u u' := by
  simpa [stabilizerProj] using (CompleteCATZeroSpace.lipschitz_proj (stabilizer_fixed_set_complete_convex (W := W) Z)).dist_le_mul u u'
theorem fixed_proj (Z : SampleDomain → Γ) (u : W.M.F) : Invariant2 Z (stabilizerProj Z u) := CompleteCATZeroSpace.proj_mem (stabilizer_fixed_set_complete_convex Z) u
theorem stabilizer_proj_eq_self_of_fixed {Z : SampleDomain → Γ} {u : W.M.F} (h : Invariant2 Z u) : stabilizerProj Z u = u :=
  CompleteCATZeroSpace.proj_eq_self (stabilizer_fixed_set_complete_convex Z) h
theorem dist_stabilizer_proj_le_norm_from_zero (Z : SampleDomain → Γ) (u : W.M.F) : dist u (stabilizerProj Z u) ≤ norm2 u :=
  CompleteCATZeroSpace.dist_proj_le (stabilizer_fixed_set_complete_convex Z) u (stabilizer_fixed_closed_subcone Z).1.zero
theorem norm_global_proj_le_add_dist (u u' : W.M.F) : norm2 (fixedProj u) ≤ norm2 (fixedProj u') + dist u u' := by
  have hFixedProjDistLe : dist (fixedProj u) (fixedProj u') ≤ dist u u' := by
    simpa [fixedProj] using
      (CompleteCATZeroSpace.lipschitz_proj ((globally_fixed_closed_subcone (X := W.M.F)).1.closed_convex_nonempty globally_fixed_closed_subcone.2)).dist_le_mul u u'
  exact (dist_triangle _ (fixedProj u') 0).trans ((add_comm _ _).trans_le (add_le_add le_rfl hFixedProjDistLe))
theorem fixed_box {Z : SampleDomain → Γ} {x y : W.M.F} (hx : Invariant2 Z x) (hy : Invariant2 Z y) : Invariant2 Z (x ⊞₂ y) :=
  (stabilizer_fixed_closed_subcone Z).1.box x hx y hy
theorem fixed_smul {Z : SampleDomain → Γ} {x : W.M.F} (hx : Invariant2 Z x) (c : ℝ≥0) : Invariant2 Z (c • x) :=
  (stabilizer_fixed_closed_subcone Z).1.smul c x hx
theorem fixed_by_stabilizer_smul_of_determined_by [Fintype Γ] {x : (SampleDomain → Γ) → W.M.F} (h : Eqv x) {E : SampleDomain → Γ} (hE : Uniform2 E)
    {Z : SampleDomain → Δ} (hDataZ : determinedBy E Z) (c : ℝ≥0) : Invariant2 Z (c • x E) :=
  fixed_smul ((h.perm_apply_eq_of_fixes_torsion hE).mono hDataZ) c
theorem eqv_smul [Fintype Γ] {x : (SampleDomain → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) :
    Eqv fun E => c • x E := fun g E hE => by rw [smul_comm, h g E hE]
theorem approx_le_zero_of_le_partition_element [Fintype Γ] [AddCommGroup Γ] {x : (SampleDomain → Γ) → W.M.F} (h : Le x (partitionValue W)) :
    ApproxLe 0 x fun E => (1 : ℝ≥0) • partitionValue W E := fun E E' hE => by
  simp only [one_smul, h E E' hE, dist_self, le_refl]
theorem stabilizer_proj_eq_of_indep_determined_by {A : SampleDomain → Γ} {B : SampleDomain → Δ} {E : SampleDomain → Θ} (h : Indep B A) (hE : determinedBy E A)
    {u : W.M.F} (hu : Invariant2 (pair2 B E) u) : stabilizerProj A u = stabilizerProj E u := stabilizer_proj_eq_of_cond_indep (conditional_indep_of_determined_by h hE) hE hu

def entropyError (s : Sc) : ℝ := √(Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * s.J)
theorem entropy_error_nonneg (s : Sc) : 0 ≤ entropyError s := Real.sqrt_nonneg _
theorem inv_cube_le_half {s : Sc} (hIndexJ : 2 ≤ s.J) : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
  (pow_le_of_le_one (inv_nonneg.2 (by linarith)) ((inv_anti₀ two_pos hIndexJ).trans (by norm_num))
    (by norm_num)).trans ((inv_anti₀ two_pos hIndexJ).trans_eq (one_div 2).symm)

private theorem sqrt_bin_entropy_add_mul_le_error {s : Sc} (hIndexJ : 2 ≤ s.J) {q L : ℝ} (h0 : 0 ≤ q) (hq : q ≤ s.J⁻¹ ^ 3)
    (hLPos11 : 0 ≤ L) (hL : L ≤ s.J) : √(Real.binEntropy q + q * L) ≤ entropyError s := by
  have h2 := inv_cube_le_half hIndexJ
  refine Real.sqrt_le_sqrt (add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩
    ⟨h0.trans hq, by linarith⟩ hq) ?_)
  exact (mul_le_mul_of_nonneg_right hq hLPos11).trans (mul_le_mul_of_nonneg_left hL (h0.trans hq))
theorem dist_partition_elements_le_two_mul_error {s : Sc} (hIndexJ : 2 ≤ s.J) {Z Z' : SampleDomain → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) (hl : Real.log N ≤ s.J)
    (hpr : prob (fun ω => Z ω ≠ Z' ω) ≤ s.J⁻¹ ^ 3) : dist (partitionValue W Z) (partitionValue W Z') ≤ 2 * entropyError s := by
  have swap : H (pair2 Z Z') ≤ H (pair2 Z' Z) :=
    entropy_le_of_measurable (h'.pair2 h) (pair_determinedBy_restrict_union (snd_factors_through_pair _ _) (fst_factors_through_pair _ _))
  have f := entropy_pair_sub_le_fano h h' hN
  have f' := entropy_pair_sub_le_fano h' h hN'
  rw [prob_ne_comm] at f'
  have k := fun T (hT : T ≤ _) => (Real.sqrt_le_sqrt hT).trans (sqrt_bin_entropy_add_mul_le_error hIndexJ (prob_nonneg _) hpr
    (Real.log_natCast_nonneg N) hl)
  linarith [dist_partition_element_le (W := W) h h', k _ f, k (H (pair2 Z Z') - H Z) (by linarith)]
section Res
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ]
  {s : Sc} (hIndexJ : 2 ≤ s.J) (hl : Real.log (Fintype.card Γ) ≤ s.J) {δ : ℝ} {x : (SampleDomain → Γ) → W.M.F}
  (hx : Eqv x) {ϱ : ℝ≥0} (h : ApproxLe δ x fun E => ϱ • partitionValue W E)
include hIndexJ hl hx h
theorem controlled_approx_of_same_point {E E' : SampleDomain → Γ} (hE : Uniform2 E) (hRenamed : Uniform2 E')
    (hpr : prob (fun ω => E ω ≠ E' ω) ≤ s.J⁻¹ ^ 3) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * entropyError s := by
  refine (dist_le_of_disagreement_bound hx h hE hRenamed hpr (inv_cube_le_half hIndexJ)).trans ?_
  gcongr
  exact sqrt_bin_entropy_add_mul_le_error hIndexJ (pow_nonneg (inv_nonneg.2 (by linarith)) 3) le_rfl
    (Real.log_natCast_nonneg _) hl
theorem dist_stabilizer_proj_le_of_approximation {E f : SampleDomain → Γ} {V : SampleDomain → Δ} (hE : Uniform2 E) (hV : Loc V) (hf : determinedBy f V) {τ : ℝ}
    (hpr : prob (fun ω => E ω ≠ f ω) ≤ τ) (hτ : τ + τ ≤ s.J⁻¹ ^ 3) :
    dist (x E) (stabilizerProj V (x E)) ≤ 2 * δ + 4 * ϱ * entropyError s := by
  refine PrimeCoordinates.dist_proj_le_of_stabilizer_bound V (x E) fun g hg => ?_
  have loc : Loc fun ω => E ω ≠ f ω := (hE.1.pair2 (hV.of_determined hf)).of_determined (by prove_determined_by)
  have hErrorLeTau : prob (fun ω => rename2 g E ω ≠ f ω) ≤ τ := by
    rw [← show rename2 g f = f from funext fun ω => hf _ _ (congrFun hg ω)]
    exact (prob_rename g loc).le.trans hpr
  rw [hx g E hE]
  exact controlled_approx_of_same_point hIndexJ hl hx h (hE.rename2 g) hE ((event_measure_le_add_of_imp_or hErrorLeTau hpr fun ω h₁ h₂ h₃ =>
    h₃ ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans hτ)
end Res

variable [W.IsDense]
theorem box_interchange_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : InFixedPolar a)
    (ha : Invariant2 Z a) (hy : Invariant2 Z' y) (hb : Invariant2 Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  have zero : InFixedPolar (0 : W.M.F) := fun q _ => (gram_zero_left4 q).le
  simpa using ((indep_product_formulas h zero hN (by simpa using hN) (stabilizer_fixed_closed_subcone Z).1.zero ha hy hb).2.2).symm
theorem dist_stabilizer_proj_box_le_of_indep {Γ' : Type} {Z₁ : SampleDomain → Γ'} {Z₂ : SampleDomain → Θ} (h : Indep Z₁ Z₂) {Z : SampleDomain → Γ}
    {E : SampleDomain → Δ} (hDataZ : determinedBy Z Z₁) (hE : determinedBy E Z₂) {x y : W.M.F} (hx : Invariant2 Z₁ x) (hy : Invariant2 Z₂ y)
    (hN : InFixedPolar x) (hN₀ : InFixedPolar (stabilizerProj Z x)) {D ν : ℝ} (hD : norm2 x ≤ D) (hν : norm2 (fixedProj (stabilizerProj E y)) ≤ ν) :
    dist (stabilizerProj (pair2 Z E) (x ⊞₂ y)) (stabilizerProj Z x ⊞₂ stabilizerProj E y) ≤ √(2 * D * ν) := by
  have sq := dist_pair_proj_sq_le_of_indep h hDataZ hE hx hy hN hN₀
  refine (le_abs_self _).trans (Real.abs_le_sqrt (sq.trans ?_))
  nlinarith [dist_nonneg (x := x) (y := stabilizerProj Z x), normOf_nonneg (fixedProj (stabilizerProj E y)), dist_stabilizer_proj_le_norm_from_zero Z x]
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TowerApproximation
