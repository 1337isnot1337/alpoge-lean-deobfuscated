/- Reading edition
Shows that a submodule of ℤ^d containing D times every standard basis vector is spanned by
d vectors whose entries all have absolute value at most D.
-/

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import P.ExplicitBounds.C.ComputabilityRulesAndIntegerEnumeration

namespace ArithBounds.NumberFieldHeights3

theorem exists_small_spanning_set_of_scaled_basis (d D : ℕ) (hD : D ≠ 0) (M : Submodule ℤ (Fin d → ℤ)) (h : ∀ i,
    Pi.single i (D : ℤ) ∈ M) :
    ∃ b : Fin d → Fin d → ℤ, (∀ i j, (b i j).natAbs ≤ D) ∧ Submodule.span ℤ (Set.range b) = M := by
  induction d with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, Subsingleton.elim _ _⟩
  | succ d ih =>
    let L : (Fin d → ℤ) →ₗ[ℤ] (Fin (d + 1) → ℤ) :=
      { toFun := fun y => Fin.cons 0 y
        map_add' := fun x y => by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
        map_smul' := fun x y => by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp }
    have hNonneg2 (y) : L y 0 = 0 := rfl
    have BoxOutputIndex (y) (i : Fin d) : L y i.succ = y i := rfl
    have L1 (i : Fin d) : L (Pi.single i (D : ℤ)) = Pi.single i.succ (D : ℤ) := by
      ext j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [hNonneg2, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm]
      · rw [BoxOutputIndex]; simp [Pi.single_apply]
    obtain ⟨b, hb, hbStep⟩ := ih (M.comap L) fun i => by
      rw [Submodule.mem_comap, L1]; exact h _
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal
      (M.map (LinearMap.proj 0 : (Fin (d + 1) → ℤ) →ₗ[ℤ] ℤ))).principal
    have coordWeight (y) (hy : y ∈ M) : ∃ t : ℤ, t * g = y 0 := by
      have : y 0 ∈ Submodule.span ℤ {g} := hg ▸ ⟨y, hy, rfl⟩
      exact Submodule.mem_span_singleton.1 this
    obtain ⟨x, hx, x0⟩ : g ∈ M.map (LinearMap.proj 0 : (Fin (d + 1) → ℤ) →ₗ[ℤ] ℤ) :=
      hg ▸ Submodule.mem_span_singleton_self g
    have x0 : x 0 = g := x0
    have D_one_pos : (D : ℤ) ≠ 0 := by exact_mod_cast hD
    let z : Fin (d + 1) → ℤ := x - L fun i => x i.succ / D * D
    have z0 : z 0 = g := by simp only [z, Pi.sub_apply, hNonneg2, x0, sub_zero]
    have hz : z ∈ M := by
      refine M.sub_mem hx ?_
      have : (fun i : Fin d => x i.succ / D * (D : ℤ)) =
          ∑ i : Fin d, (x i.succ / D) • (Pi.single i (D : ℤ) : Fin d → ℤ) := by
        ext j; simp [Pi.single_apply]
      rw [this, map_sum]
      exact M.sum_mem fun i _ => by rw [map_smul, L1]; exact M.smul_mem _ (h _)
    refine ⟨Fin.cons z fun i => L (b i), fun i j => ?_, le_antisymm ?_ fun y hy => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · obtain ⟨t, ht⟩ := coordWeight _ (h 0)
          rw [Pi.single_eq_same] at ht
          rw [Fin.cons_zero, z0]
          exact Nat.le_of_dvd (Nat.pos_of_ne_zero hD) (Int.natAbs_dvd_natAbs.2
            (Dvd.intro_left t ht))
        · have e : z j.succ = x j.succ % D := by
            simp only [z, Pi.sub_apply, BoxOutputIndex, Int.emod_def]; ring
          have := Int.emod_nonneg (x j.succ) D_one_pos
          have := Int.emod_lt_of_pos (x j.succ) (b := D) (by omega)
          rw [Fin.cons_zero, e]; omega
      · rw [Fin.cons_succ]
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [hNonneg2]; exact Nat.zero_le _
        · rw [BoxOutputIndex]; exact hb i j
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.cases hz (fun i => ?_) i
      have : b i ∈ M.comap L := hbStep ▸ Submodule.subset_span ⟨i, rfl⟩
      exact this
    · obtain ⟨t, ht⟩ := coordWeight y hy
      have e : y - t • z = L (Fin.tail (y - t • z)) := by
        ext j
        refine Fin.cases ?_ (fun j => rfl) j
        rw [hNonneg2, Pi.sub_apply, Pi.smul_apply, z0, smul_eq_mul, ht, sub_self]
      have m : Fin.tail (y - t • z) ∈ M.comap L := by
        rw [Submodule.mem_comap, ← e]; exact M.sub_mem hy (M.smul_mem _ hz)
      rw [← hbStep] at m
      have rho_inv_mul_rho := Submodule.mem_map_of_mem (f := L) m
      rw [Submodule.map_span, ← e] at rho_inv_mul_rho
      rw [← sub_add_cancel y (t • z)]
      refine Submodule.add_mem _ (Submodule.span_mono ?_ rho_inv_mul_rho)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.succ, rfl⟩

end ArithBounds.NumberFieldHeights3
