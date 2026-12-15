/- Reading edition
Computes the trace of right translation on left invariant functions using a projection and
fixed point counts to identify the induced trivial character.
-/

module

public import P.Zeta.R.RegularActionAndFixedSubspaces

@[expose] public section

namespace ZetaTheory.ZetaQuotients

private theorem mem_left_invariant_functions_iff {G : Type*} [Group G] (H : Subgroup G) (f : G → ℂ) :
    f ∈ inducedFunction H ↔ ∀ h ∈ H, ∀ y, f (h * y) = f y :=
  Iff.rfl

private theorem trace_fun_left_eq_fixed_point_sum {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : Y → Y) :
    LinearMap.trace ℂ (Y → ℂ) (LinearMap.funLeft ℂ ℂ σ) = ∑ y, if σ y = y then 1 else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Y), Matrix.trace]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    LinearMap.funLeft_apply, Pi.single_apply]

private theorem trace_restrict_eq_trace_comp_project {X : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (U : Submodule ℂ X) (f p : X →ₗ[ℂ] X) (hf : ∀ x ∈ U, f x ∈ U)
    (hp : ∀ x, p x ∈ U) (hpU : ∀ x ∈ U, p x = x) :
    LinearMap.trace ℂ U (f.restrict hf) = LinearMap.trace ℂ X (f ∘ₗ p) := by
  have h1 : f.restrict hf = p.codRestrict U hp ∘ₗ f ∘ₗ U.subtype :=
    LinearMap.ext fun x => Subtype.ext (by simp [hpU _ (hf x x.2)])
  have h2 : f ∘ₗ p = (f ∘ₗ U.subtype) ∘ₗ p.codRestrict U hp :=
    LinearMap.ext fun x => by simp
  rw [h1, h2, LinearMap.trace_comp_comm']

private theorem sum_subgroup_eq_indicator {G : Type*} [Group G] [DecidableEq G] (H : Subgroup G)
    [Fintype H] [DecidablePred (· ∈ H)] (c : G) :
    (∑ h : H, if (h : G) = c then (1 : ℂ) else 0) = if c ∈ H then 1 else 0 := by
  split_ifs with hc
  · rw [Finset.sum_eq_single ⟨c, hc⟩ (fun b _ hb => if_neg fun e => hb (Subtype.ext e))
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · exact Finset.sum_eq_zero fun h _ => if_neg fun (e : (h : G) = c) => hc (e ▸ h.2)


theorem invariant_trace_eq_induced_one {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    subspaceTrace (inducedFunction H) (rightRegularRepresentation g) = inducedFunction2 H (fun _ => 1) g := by
  classical
  have hH : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hR : ∀ (u : G → ℂ) y, rightRegularRepresentation g u y = u (y * g) := fun _ _ => rfl
  let p : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    (Nat.card H : ℂ)⁻¹ • ∑ h : H, LinearMap.funLeft ℂ ℂ (fun x => (h : G) * x)
  have hProjectionEq : ∀ (u : G → ℂ) y, p u y = (Nat.card H : ℂ)⁻¹ * ∑ h : H, u (h * y) := by
    intro u y
    simp [p, LinearMap.funLeft_apply, LinearMap.sum_apply, Finset.sum_apply]
  have hf : ∀ u ∈ inducedFunction H, rightRegularRepresentation g u ∈ inducedFunction H := by
    intro u hu
    rw [mem_left_invariant_functions_iff] at hu ⊢
    intro h hh y
    rw [hR, hR, mul_assoc]
    exact hu h hh _
  have hp : ∀ u, p u ∈ inducedFunction H := by
    intro u
    rw [mem_left_invariant_functions_iff]
    intro h' hh' y
    rw [hProjectionEq, hProjectionEq]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight (⟨h', hh'⟩ : H)) _ _ fun h => by simp [mul_assoc]
  have hpU : ∀ u ∈ inducedFunction H, p u = u := by
    intro u hu
    rw [mem_left_invariant_functions_iff] at hu
    funext y
    rw [hProjectionEq, Finset.sum_congr rfl fun (h : H) _ => hu h h.2 y, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card, inv_mul_cancel_left₀ hH]
  have hcomp : rightRegularRepresentation g ∘ₗ p =
      (Nat.card H : ℂ)⁻¹ • ∑ h : H, LinearMap.funLeft ℂ ℂ (fun x => (h : G) * (x * g)) := by
    refine LinearMap.ext fun u => funext fun y => ?_
    rw [LinearMap.comp_apply, hR, hProjectionEq]
    simp [LinearMap.funLeft_apply, LinearMap.sum_apply, Finset.sum_apply]
  unfold subspaceTrace
  rw [dif_pos hf, trace_restrict_eq_trace_comp_project _ _ p hf hp hpU, hcomp, map_smul, map_sum, smul_eq_mul,
    inducedFunction2]
  congr 1
  simp_rw [trace_fun_left_eq_fixed_point_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun x => ?_
  have hc : ∀ h : H, ((h : G) * (x * g) = x) ↔ ((h : G) = x * (x * g)⁻¹) :=
    fun h => eq_mul_inv_iff_mul_eq.symm
  have hxc : x * (x * g)⁻¹ = (x * g * x⁻¹)⁻¹ := by simp [mul_inv_rev, mul_assoc]
  simp_rw [hc, sum_subgroup_eq_indicator, hxc, H.inv_mem_iff]
  simp

end ZetaTheory.ZetaQuotients
