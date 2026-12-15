import RationalAbc.LocalEstimate.SignedShears
import RationalAbc.LocalEstimate.ResolutionFiltrations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The coefficients of a shear are divided powers

For two shears of the same triangular family only finitely many
intermediate weights enter a fixed block. Compute it in u(α)u(1)
and compare coefficients with the same block of u(α+1). This uses the
infinitude of the field but never divides by a factorial.
Consequently taking the images of all coefficients on a family of
weight spaces already gives a subspace stable under those coefficients.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.SignedShear

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M41085 · lines 14–20
theorem coefficient_zero [Infinite K] {V : Type*} [AddCommGroup V] [Module K V]
    {n : ℕ} {c : ℕ → V} (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0)
    {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have zero : (∑ j ∈ Finset.range n, Polynomial.monomial j (φ (c j))) = 0 := by
    refine Polynomial.zero_of_eval_zero _ fun α => ?_
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg φ (h α)
  simpa [Polynomial.coeff_monomial, hl] using congrArg (Polynomial.coeff · l) zero

variable {P : IntegerResolution M} {d : ℤ}
  {U : ℕ → M.toSubmoduleModel.endomorphismAlgebra}
  {u : K → M.toSubmoduleModel.endomorphismAlgebra} (H : SignedShear P d U u)
include H

-- Project 11 · P.M41085 · lines 100–120
theorem product_block (α β : K) (i : ℤ) (n : ℕ) :
    P.π i * (u α * u β) * P.π (i + d * n) =
      ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * P.π (i + d * n)) := by
  have inj : Function.Injective fun l : ℕ => i + d * l := fun a b e => by
    rcases H.sign with rfl | rfl <;> simp only at e <;> omega
  rw [← mul_assoc, mul_assoc, P.mul_eq_sum ((Finset.range (n + 1)).map ⟨_, inj⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have e : i + d * n = i + d * l + d * (n - l : ℕ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      ring
    calc P.π i * u α * P.π (i + d * l) * (u β * P.π (i + d * n))
        = α ^ l • (U l * (P.π (i + d * l) * u β * P.π (i + d * n))) := by
          rw [H.block, smul_mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [e, H.block, mul_smul_comm, smul_smul, mul_assoc]
  intro m hm
  rcases H.indices i m with neg | ⟨l, rfl⟩
  · rw [H.off _ _ _ neg, zero_mul]
  have past : n < l := by
    by_contra hl
    exact hm (Finset.mem_map.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
  rw [mul_assoc (P.π i * u α), ← mul_assoc (P.π (i + d * l)), H.off, mul_zero]
  rcases H.sign with rfl | rfl <;> omega

-- Project 11 · P.M41085 · lines 122–134
theorem divided_power [Infinite K] (l m : ℕ) :
    U l * U m = ((l + m).choose m : K) • U (l + m) := by
  refine P.ext_columns fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + d * (l + m : ℕ) := ⟨j - d * (l + m : ℕ), by ring⟩
  have key := coefficient_zero (K := K) (n := l + m + 1) (l := l)
    (c := fun k => U k * U (l + m - k) * P.π (i + d * (l + m : ℕ)) -
      ((l + m).choose k : K) • (U (l + m) * P.π (i + d * (l + m : ℕ)))) (fun α => ?_) (by omega)
  · rw [sub_eq_zero, Nat.add_sub_cancel_left, Nat.choose_symm_add] at key
    rw [key, smul_mul_assoc]
  have e := H.product_block α 1 i (l + m)
  rw [← H.add, H.block, add_pow, Finset.sum_smul] at e
  simp only [one_pow, mul_one] at e
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
  exact sub_eq_zero.2 e.symm

-- Project 11 · P.M41085 · lines 136–148
theorem generated (s : Set ℤ) :
    ⨆ i, ((operatorImage (P.projectOnto s)).mapEnd (u 1)).mapEnd (P.π i) =
      ⨆ l ∈ s, ⨆ m, operatorImage (U m * P.π l) := by
  simp only [← Sub.mapEnd_mul _ (u 1)]; simp only [P.mapEnd_image_projectOnto]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => iSup_le fun m => ?_)
  · rcases H.indices i l with neg | ⟨m, rfl⟩
    · rw [H.off _ _ _ neg, operatorImage, Sub.mapEnd_zero]
      exact bot_le
    rw [H.block, one_pow, one_smul]
    exact le_iSup₂_of_le _ hl (le_iSup (fun k => operatorImage (U k * P.π (i + d * m))) m)
  obtain ⟨i, rfl⟩ : ∃ i, l = i + d * m := ⟨l - d * m, by ring⟩
  refine le_iSup_of_le i (le_iSup₂_of_le _ hl (le_of_eq ?_))
  rw [H.block, one_pow, one_smul]

-- Project 11 · P.M41085 · lines 150–163
theorem generated_stable [Infinite K] (s : Set ℤ) :
    (∀ i, Stabilizes (P.π i) (⨆ l ∈ s, ⨆ m, operatorImage (U m * P.π l))) ∧
    ∀ k, Stabilizes (U k) (⨆ l ∈ s, ⨆ m, operatorImage (U m * P.π l)) := by
  have le : ∀ l ∈ s, ∀ m, operatorImage (U m * P.π l) ≤ ⨆ l ∈ s, ⨆ m, operatorImage (U m * P.π l) :=
    fun l hl m => le_iSup₂_of_le l hl (le_iSup (fun k => operatorImage (U k * P.π l)) m)
  simp only [Stabilizes, mapEnd_iSup (M := M), ← operatorImage_mul]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_, fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, H.degree, mul_assoc, P.proj_mul]
    split_ifs with e
    · rw [e]
      exact le l hl m
    rw [mul_zero, operatorImage, Sub.mapEnd_zero]
    exact bot_le
  rw [← mul_assoc, H.divided_power, smul_mul_assoc]
  exact (Sub.mapEnd_smul_le _ _ _).trans (le l hl _)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.SignedShear
