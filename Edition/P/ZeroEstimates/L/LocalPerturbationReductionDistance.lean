/- Reading edition
Bounds the distance between reductions of two good combined points by twice the
approximation error when their local coordinates approximate a prescribed perturbation.
-/

module
public import P.ZeroEstimates.S.SphereCapFiltrationAndPairingBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ScalarMembership
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}

theorem local_map_dist_le (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C p) (m : 𝓞 L) (hTauSmulMemF : D.transfer16.τ • m ∈ D.F)
    (hm0 : p.1.ι (D.transfer16.τ • m) = 0) (hh : Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2)
    (V₀ V₁ : SampleDomain → 𝓞 L) (hLoc20 : Loc V₀) (hV₁ : Loc V₁)
    (h₀ : prob (fun o => V₀ o ≠ D.transfer16.V none o) ≤ sc.τ / 4)
    (h₁ : prob (fun o => V₁ o ≠ D.transfer16.V none o + m * D.transfer16.V (some (.inr ())) o) ≤ sc.τ / 4) (x x' : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc D.transfer16.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (D.transfer16.U γ)) x)
    (hx' : w.IsGoodCombinedPoint sc D.transfer16.a (fun α => α.elim V₁ fun γ => w.galoisIntegerLift 1 (D.transfer16.U γ)) x') :
    dist (w.restrictValue p x') (w.restrictValue p x) ≤ 2 * D.hThirdOpposite := by
  have hz : p.1.ι (D.transfer16.τ • m) = p.1.ι (D.transfer16.τ • D.ul D.c₀) := by
    rw [hm0, D.ul_base_zero, _root_.smul_zero, map_zero]
  have hIotaTauEq : p.1.ι (D.transfer16.τ • (0 : 𝓞 L)) = p.1.ι (D.transfer16.τ • D.ul D.c₀) := by
    rw [D.ul_base_zero]
  have hum : ∀ v', D.transfer16.τ • m ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    exact D.cur.cN_not_mem v' (h ▸ hTauSmulMemF)
  have hu0 : ∀ v', D.transfer16.τ • (0 : 𝓞 L) ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    rw [_root_.smul_zero] at h
    have h1 := (D.cur.cN_bounds v').2
    have h2 : D.cur.cN v' = 0 := by exact_mod_cast h.symm
    omega
  have hLogHouseZeroLeTSq : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    have h0 : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
    rw [h0, add_zero, Real.log_one]
    positivity
  have e₁ := D.dist_generic_fiber_reduce_le_approx_error m hum hh D.c₀ hz V₁ hV₁ h₁ x' hx'
  have e₀ := D.dist_generic_fiber_reduce_le_approx_error 0 hu0 hLogHouseZeroLeTSq D.c₀ hIotaTauEq V₀ hLoc20 (by simpa using h₀) x hx
  calc dist (w.restrictValue p x') (w.restrictValue p x)
      ≤ dist (D.projectiveFiltration.eval2 (D.point2 D.c₀)) (w.restrictValue p x') + dist (D.projectiveFiltration.eval2 (D.point2 D.c₀)) (w.restrictValue p x) :=
        dist_triangle_left _ _ _
    _ ≤ D.hThirdOpposite + D.hThirdOpposite := add_le_add e₁ e₀
    _ = 2 * D.hThirdOpposite := by ring

end ZeroEstimates.Field.Quantitative2.LowerBound.ScalarMembership
