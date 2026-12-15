import RationalAbc.LocalEstimate.LocalShears

/-!
# Specializing a polynomial in a shear parameter

At a finite point c use the ring map specializeAt from LocalShears.
Suppose a shear acts by a polynomial in a regular parameter. If each
coefficient preserves S then its sum preserves regular vectors in S.
The value at c is computed term by term.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial TensorProduct
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

-- Project 11 · P.M28492 · lines 55–70
theorem regular_sum_action {s : OnePoint K} {S : Submodule K W} {r : RatFunc K}
    (hr : r ∈ regularAlgebra s) (N : ℕ)
    {T : ℕ → Module.End K W} (hT : ∀ l, ∀ x ∈ S, T l x ∈ S)
    {w} (hw : w ∈ regularVectors s S) :
    (∑ l ∈ Finset.range N, r ^ l • (T l).baseChange (RatFunc K)) w ∈ regularVectors s S := by
  rw [LinearMap.sum_apply]
  exact sum_mem fun l _ => regular_smul (pow_mem hr l) (regular_baseChange _ (hT l) hw)

-- Project 11 · P.M28492 · lines 77–87
theorem value_action {c : K} (r : localRingAt (c : OnePoint K)) (T : Module.End K W)
    {w} {x : W} (h : HasValue c w x) :
    HasValue c (r.1 • T.baseChange (RatFunc K) w) (specializeAt c r • T x) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨r', hr', eq⟩ := value_remainder r
  refine ⟨r' ⊗ₜ T x + r.1 • T.baseChange (RatFunc K) u,
    add_mem (regular_tensor hr' trivial) (regular_smul (s := (c : OnePoint K)) r.2
      (regular_baseChange T (fun _ _ => Submodule.mem_top) hu)), ?_⟩
  have first : r.1 • ((1 : RatFunc K) ⊗ₜ[K] T x) =
      1 ⊗ₜ (specializeAt c r • T x) + parameter c • (r' ⊗ₜ T x) := by
    rw [← smul_tmul, smul_tmul', smul_tmul', ← add_tmul, RatFunc.smul_eq_C_mul,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← eq]
  rw [map_add, map_smul, LinearMap.baseChange_tmul, smul_add, smul_add, first, smul_comm r.1, add_assoc]

-- Project 11 · P.M28492 · lines 88–98
theorem value_sum_action {c : K} (r : localRingAt (c : OnePoint K)) (N : ℕ)
    (T : ℕ → Module.End K W) {w} {x : W} (h : HasValue c w x) :
    HasValue c ((∑ l ∈ Finset.range N, r.1 ^ l • (T l).baseChange (RatFunc K)) w)
      ((∑ l ∈ Finset.range N, specializeAt c r ^ l • T l) x) := by
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine value_sum _ fun l _ => ?_
  have term := value_action (r ^ l) (T l) h
  rw [map_pow] at term
  exact term

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
