/- Reading edition
Bounds fibreInterp distances by sums over N, proves equivariance and shift rules for
cancelling opposites or independent uniform partitions in dense models, shows fixed
sets and action limit graphs are fibre cones, and defines TransportedFamily.move.
-/

module

public import P.PrimeCoordinates.L.LogarithmicWindowsAndProjectiveWeights
public import P.PrimeCoordinates.A.ApproximateShiftOrderAndStabilizerProjection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime]

abbrev ResidueClosureModel (p : ℕ) [Fact p.Prime] := EquivariantModel (AlgebraicClosure (ZMod p))

namespace VectorHyperplaneConstruction
variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

private theorem inv_fun_prime_field_projective_embedding2 (v : OnePoint (ZMod p)) : Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 p v) = v :=
  Function.leftInverse_invFun (embed2 p).injective v

theorem dist_projective_op_le_sum2 (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (fibreInterp p N z s) (fibreInterp p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  simpa only [fibreInterp, Finset.sum_map, inv_fun_prime_field_projective_embedding2] using dist_supportFiberLimit_le p (N.map (embed2 p))
    (fun v => z (Function.invFun (embed2 p) v)) (fun v => z' (Function.invFun (embed2 p) v)) (embed2 p s)

theorem projective_op_congr (h : ∀ v ∈ N, z v = z' v) (s) : fibreInterp p N z s = fibreInterp p N z' s :=
  dist_le_zero.1 ((dist_projective_op_le_sum2 N z z' s).trans_eq (Finset.sum_eq_zero fun v hWitness => by rw [h v hWitness, dist_self]))

theorem projective_op_box_smul2 {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v)) (c : ℝ≥0) (s) :
    fibreInterp p N (fun v => z v ⊞₂ c • n) s = fibreInterp p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have hMappedPointSpec : ∀ v ∈ N.map (embed2 (K := PrimeFieldClosure p) p), Filtration2.CancelsOnSteps n n' (z (Function.invFun (embed2 p) v)) := fun v hWitness => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hWitness
    rw [inv_fun_prime_field_projective_embedding2]
    exact hk u hu
  simpa only [fibreInterp, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    support_fiber_add_smul p _ _ (embed2 p s) hn hMappedPointSpec fun _ => c
end VectorHyperplaneConstruction
open VectorHyperplaneConstruction

variable {W : ResidueClosureModel p}
theorem smul_projective_op (g : RenamingGroup) (N) (z : OnePoint (ZMod p) → W.M.F) (s) : g • fibreInterp p N z s = fibreInterp p N (fun v => g • z v) s :=
  (supportFiberLimit_map p _ _ _ (W.act.hom g) (W.hActDim g Unit)).symm
theorem fixed_set_closed_projective_op (S : Set RenamingGroup) : IsFibreClosedCone {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(fixed_set_closed_subcone S).1, (fixed_set_closed_subcone S).2, fun N z s hz g hg => by
    rw [smul_projective_op]
    exact projective_op_congr N (fun v hWitness => hz v hWitness g hg) s⟩
theorem stabilizer_fixed_closed_projective_op {Γ : Type} (Z : SampleDomain → Γ) : IsFibreClosedCone {y : W.M.F | Invariant2 Z y} := fixed_set_closed_projective_op {g | rename2 g Z = Z}
theorem projective_op_box_indep_partition [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : SampleDomain → Γ} {Z : SampleDomain → Δ} (hT : Uniform2 T) (h : Indep T Z) (N)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, Invariant2 Z (y v)) (c : ℝ≥0) (s) :
    fibreInterp p N (fun v => y v ⊞₂ c • partitionValue W T) s = fibreInterp p N y s ⊞₂ ((N.card : ℝ≥0) * c) • partitionValue W T := by
  obtain ⟨B, hB, hOffBlock⟩ := hT.exists_representative_of_blocks h
  rw [← hB.top]
  exact projective_op_box_smul2 N B.isOpposite_top_neg (fun v hWitness => CoordBlock.cancelsOnSteps_of_adapted ((hy v hWitness).isAdapted_of_localOffBlock hOffBlock)) c s

theorem VectorHyperplaneConstruction.action_limit_graph_closed (g : ℕ → RenamingGroup) :
    IsPairedFibreCone {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} where
  zero := by simpa only [Set.mem_ofPred_eq, action_zero] using tendsto_const_nhds
  smul c x x' h := by
    simpa only [Set.mem_ofPred_eq, smul_comm _ c, Function.comp_def] using
      (MetricCone.continuous_smul2.tendsto (c, x')).comp (tendsto_const_nhds.prodMk_nhds h)
  box x x' y y' h h' := by
    simpa only [Set.mem_ofPred_eq, smul_box2, Function.comp_def] using
      (continuous_box.tendsto (x', y')).comp (h.prodMk_nhds h')
  closed := isClosed_of_closure_subset fun q hq => Metric.tendsto_nhds.2 fun ε hε => by
    obtain ⟨r, hr, hDistLtThird⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 hr (ε / 3) (by positivity)] with n hn
    have h₁ : dist q.1 r.1 ≤ dist q r := le_max_left _ _
    have h₂ : dist q.2 r.2 ≤ dist q r := le_max_right _ _
    have := dist_triangle4 (g n • q.1) (g n • r.1) r.2 q.2
    rw [_root_.dist_smul, dist_comm r.2] at this
    linarith
  fib N z z' s h := by
    have sum : Tendsto (fun n => ∑ v ∈ N, dist (g n • z v) (z' v)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum N fun v hWitness => tendsto_iff_dist_tendsto_zero.1 (h v hWitness)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) sum)
    rw [smul_projective_op]
    exact dist_projective_op_le_sum2 N _ _ s

namespace TransportedFamily
variable (B : TransportedFamily p W.M) (g : RenamingGroup)
theorem dim_move_hom (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    FiniteRankModel.relativeDimension (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = FiniteRankModel.relativeDimension S := (W.hActDim g ι _).trans (B.size2 ι S)
def move : TransportedFamily p W.M := { B with φ := (W.act.hom g).comp B.φ, size2 := B.dim_move_hom g }
theorem move_F (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold F
  split_ifs
  exacts [rfl, (action_zero g).symm]
theorem move_H (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold H
  split_ifs
  exacts [rfl, (action_zero g).symm]
end TransportedFamily

end AuxiliaryTheory.PrimeCoordinates
