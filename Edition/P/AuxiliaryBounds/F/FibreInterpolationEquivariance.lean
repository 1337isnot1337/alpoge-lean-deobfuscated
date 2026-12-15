/- Reading edition
Shows fibre interpolation is Lipschitz in its inputs, commutes with the group action, and
preserves sets of points fixed by subgroups, so such fixed sets form fibre closed cones.
-/

module

public import P.AuxiliaryBounds.L.LogWindowEnergyDecomposition
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily
export _root_.AuxiliaryTheory.PrimeCoordinates.TransportedFamily (F H size2 φ)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (SignedDigitExpansion partitionValue IsFibreClosedCone IsPairedFibreCone Invariant2 Indep)
export _root_.AuxiliaryTheory.PrimeCoordinates (SampleDomain RenamingGroup Uniform2 fixed_set_closed_subcone smul_box2 action_zero)
export _root_.AuxiliaryTheory.PrimeCoordinates (supportFiberLimit_congr supportFiberLimit_map support_fiber_add_smul dist_supportFiberLimit_le embed2 rename2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (cancelsOnSteps_of_adapted of_equiv2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime]

abbrev ResidueClosureModel (p : ℕ) [Fact p.Prime] := EquivariantModel (AlgebraicClosure (ZMod p))

namespace Admissibility

variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F}

theorem dist_fibreInterp_le_sum2 (z z' : OnePoint (ZMod p) → M.F) (s) :
    dist (fibreInterp p N z s) (fibreInterp p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  refine (dist_supportFiberLimit_le p _ _ _ _).trans (le_of_eq ?_)
  rw [Finset.sum_map]
  simp only [Function.leftInverse_invFun (embed2 p).injective _]

theorem projective_op_congr (h : ∀ v ∈ N, z v = z' v) (s) : fibreInterp p N z s = fibreInterp p N z' s := by
  refine supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
  simp only [Function.leftInverse_invFun (embed2 p).injective w, h w hw]

theorem fibreInterp_box_add {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ N, Filtration2.CancelsOnSteps n n' (z v))
    (c : ℝ≥0) (s) :
    fibreInterp p N (fun v => z v ⊞₂ c • n) s = fibreInterp p N z s ⊞₂ ((N.card : ℝ≥0) * c) • n := by
  have hk' : ∀ v ∈ N.map (embed2 (K := PrimeFieldClosure p) p),
      Filtration2.CancelsOnSteps n n' (z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) := by
    rintro _ hWitness; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hWitness
    simpa [Function.leftInverse_invFun (embed2 p).injective w] using hk w hw
  unfold fibreInterp
  rw [support_fiber_add_smul p _ _ _ hn hk' fun _ => c]
  simp [Finset.sum_const, Finset.card_map, nsmul_eq_mul]

end Admissibility

open Admissibility

variable {W : ResidueClosureModel p}

theorem smul_fibre_interp (g : RenamingGroup) (N) (z : OnePoint (ZMod p) → W.M.F) (s) :
    g • fibreInterp p N z s = fibreInterp p N (fun v => g • z v) s :=
  (supportFiberLimit_map _ _ _ _ (W.act.hom g) (W.hActDim g Unit)).symm

theorem is_fibre_closed_subcone_fixed_set (S : Set RenamingGroup) : IsFibreClosedCone {y : W.M.F | ∀ g ∈ S, g • y = y} :=
  ⟨(fixed_set_closed_subcone S).1, (fixed_set_closed_subcone S).2, fun N z s hz g hg => by
    rw [smul_fibre_interp]; exact Admissibility.projective_op_congr N (fun v hWitness => hz v hWitness g hg) s⟩

theorem is_fibre_closed_subcone_fixed_by_stabilizer {Γ : Type} (Z : SampleDomain → Γ) : IsFibreClosedCone {y : W.M.F | Invariant2 Z y} :=
  is_fibre_closed_subcone_fixed_set {g | rename2 g Z = Z}

theorem fibre_interp_box_smul_partition_element [W.IsDense] {Γ Δ : Type} [Fintype Γ] {T : SampleDomain → Γ} {Z : SampleDomain → Δ} (hT : Uniform2 T)
    (h : Indep T Z) (N) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, Invariant2 Z (y v)) (c : ℝ≥0) (s) :
    fibreInterp p N (fun v => y v ⊞₂ c • partitionValue W T) s = fibreInterp p N y s ⊞₂ ((N.card : ℝ≥0) * c) • partitionValue W T := by
  obtain ⟨B, hB, hoff⟩ := hT.exists_representative_of_blocks h
  rw [← hB.top (W := W)]
  exact Admissibility.fibreInterp_box_add N (SignedDigitExpansion.of_equiv2 B) (fun v hWitness => SignedDigitExpansion.cancelsOnSteps_of_adapted ((hy v hWitness).agreeOff hoff)) c s

theorem Admissibility.is_paired_fibre_cone_tendsto_smul (g : ℕ → RenamingGroup) :
    IsPairedFibreCone {q : W.M.F × W.M.F | Tendsto (fun n => g n • q.1) atTop (𝓝 q.2)} := by
  refine ⟨?_, fun c x x' h => ?_, fun x x' y y' hx hy => ?_, ?_, fun N z z' s h => ?_⟩
  · simpa only [Set.mem_ofPred_eq, action_zero] using tendsto_const_nhds
  · simp only [Set.mem_ofPred_eq, smul_comm _ c x] at h ⊢
    exact ((MetricCone.continuous_smul2.comp (continuous_const.prodMk continuous_id)).tendsto x').comp h
  · rw [Set.mem_ofPred_eq, tendsto_iff_dist_tendsto_zero] at hx hy ⊢
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (by simpa using hx.add hy)
    rw [smul_box2]; exact MetricCone.dist_box_eq_of_compatible _ _ _ _
  · refine isClosed_of_closure_subset fun q hq => Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨q', hq', hd⟩ := Metric.mem_closure_iff.1 hq (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hq' (ε / 3) (by positivity)
    refine ⟨K, fun n hn => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hd
    have := dist_triangle4 (g n • q.1) (g n • q'.1) q'.2 q.2
    rw [_root_.dist_smul, dist_comm q'.2] at this
    linarith [hd.1, hd.2, hK n hn]
  · simp only [Set.mem_ofPred_eq] at h ⊢
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using tendsto_finsetSum N fun v hWitness => tendsto_iff_dist_tendsto_zero.1 (h v hWitness))
    rw [smul_fibre_interp]; exact Admissibility.dist_fibreInterp_le_sum2 N _ _ s

namespace TransportedFamily
open _root_.AuxiliaryTheory.PrimeCoordinates.TransportedFamily

variable (B : TransportedFamily p W.M) (g : RenamingGroup)

theorem dim_action_comp (ι : Type) [Fintype ι] (S : B.M₀.Sub ι) :
    FiniteRankModel.size2 (M := W.M) (((W.act.hom g).comp B.φ).app ι S) = FiniteRankModel.size2 S :=
  (W.hActDim g ι _).trans (B.size2 ι S)

def move : TransportedFamily p W.M := { B with φ := (W.act.hom g).comp B.φ, size2 := B.dim_action_comp g }

theorem move_F (γ d) : (B.move g).F γ d = g • B.F γ d := by
  unfold TransportedFamily.F; split_ifs; exacts [rfl, (action_zero g).symm]

theorem move_height_eq2 (γ φ) : (B.move g).H γ φ = g • B.H γ φ := by
  unfold TransportedFamily.H; split_ifs; exacts [rfl, (action_zero g).symm]

end TransportedFamily

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
