/- Reading edition
Completes the square for one-dimensional Gaussian sums, then inducts along a triangular
matrix to prove summability with matching upper and lower products over diagonal entries.
-/

module
public import P.Zeta.A.AntitoneSumIntegralComparison
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ZetaTheory.Filter.Variance

def latticeGaussianWeight {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) (z : Fin m → ℤ) : ℝ :=
  Real.exp (-(∑ k, (M *ᵥ fun l => (z l : ℝ)) k ^ 2) / (2 * s ^ 2))

theorem exp_affine_sq_eq (d c s b : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) =
      Real.exp (-(b - -c / d) ^ 2 / (2 * (s / |d|) ^ 2)) := by
  congr 1
  rw [div_pow, sq_abs]
  field_simp
  ring

theorem summable_exp_affine_approx (d c s : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Summable (fun b : ℤ => Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2))) ∧
      |∑' b : ℤ, Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) - s / |d| * Real.sqrt (2 * Real.pi)|
        ≤ 1 := by
  simp only [exp_affine_sq_eq d c s _ hd hs]
  exact summable_exp_sq_approx (s / |d|) (-c / d) (div_pos hs (abs_pos.mpr hd))

def snocEquiv2 (m : ℕ) : (Fin m → ℤ) × ℤ ≃ (Fin (m + 1) → ℤ) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last m))
  left_inv p := by simp
  right_inv z := by simp

theorem levelProduct_snoc {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hM : ∀ k l : Fin (m + 1), k < l → M k l = 0) (s : ℝ) (a : Fin m → ℤ) (b : ℤ) :
    latticeGaussianWeight M s (snocEquiv2 m (a, b)) =
      latticeGaussianWeight (fun i j => M i.castSucc j.castSucc) s a *
        Real.exp (-(M (Fin.last m) (Fin.last m) * b +
          ∑ j : Fin m, M (Fin.last m) j.castSucc * a j) ^ 2 / (2 * s ^ 2)) := by
  have hMulVec : ∀ i : Fin m,
      (M *ᵥ fun l => ((snocEquiv2 m (a, b) l : ℤ) : ℝ)) i.castSucc =
        ((fun i j => M i.castSucc j.castSucc : Matrix (Fin m) (Fin m) ℝ) *ᵥ fun l => (a l : ℝ)) i := by
    intro i
    simp [snocEquiv2, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      hM _ _ (Fin.castSucc_lt_last i)]
  have hlast : (M *ᵥ fun l => ((snocEquiv2 m (a, b) l : ℤ) : ℝ)) (Fin.last m) =
      M (Fin.last m) (Fin.last m) * b + ∑ j : Fin m, M (Fin.last m) j.castSucc * a j := by
    simp [snocEquiv2, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    ring
  unfold latticeGaussianWeight
  rw [← Real.exp_add, Fin.sum_univ_castSucc, hlast]
  simp only [hMulVec]
  ring_nf

theorem summable_levelProduct_bounds {s : ℝ} (hs : 0 < s) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) :
    Summable (latticeGaussianWeight M s) ∧
      ∑' z, latticeGaussianWeight M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) ∧
      ((∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) →
        ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑' z, latticeGaussianWeight M s z) := by
  induction m with
  | zero =>
    have hg : ∀ z, latticeGaussianWeight M s z = 1 := fun z => by simp [latticeGaussianWeight]
    refine ⟨Summable.of_finite, ?_, fun _ => ?_⟩ <;> simp [hg, tsum_fintype]
  | succ m ih =>
    let M' : Matrix (Fin m) (Fin m) ℝ := fun i j => M i.castSucc j.castSucc
    obtain ⟨hsum', hBoundAux, hAux⟩ := ih M'
      (fun k l h => hM _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)) (fun l => hd _)
    let d := M (Fin.last m) (Fin.last m)
    let c : (Fin m → ℤ) → ℝ := fun a => ∑ j : Fin m, M (Fin.last m) j.castSucc * a j
    let K := s / |d| * Real.sqrt (2 * Real.pi)
    let h : (Fin m → ℤ) → ℤ → ℝ := fun a b => Real.exp (-(d * b + c a) ^ 2 / (2 * s ^ 2))
    have hSAux : ∀ a, Summable (h a) ∧ |∑' b, h a b - K| ≤ 1 :=
      fun a => summable_exp_affine_approx d (c a) s (hd _) hs
    have hK0 : 0 ≤ K := mul_nonneg (div_nonneg hs.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    have hSumLe : ∀ a, ∑' b, h a b ≤ K + 1 := fun a => by
      have := (abs_le.mp (hSAux a).2).2; linarith
    have hSumGe : ∀ a, K - 1 ≤ ∑' b, h a b := fun a => by
      have := (abs_le.mp (hSAux a).2).1; linarith
    have hg0 : ∀ a, 0 ≤ latticeGaussianWeight M' s a := fun a => (Real.exp_pos _).le
    have hNonneg : ∀ a b, 0 ≤ h a b := fun a b => (Real.exp_pos _).le
    let F : (Fin m → ℤ) × ℤ → ℝ := fun p => latticeGaussianWeight M' s p.1 * h p.1 p.2
    have hF0 : 0 ≤ F := fun p => mul_nonneg (hg0 _) (hNonneg _ _)
    have hSummableFiber : ∀ a, Summable fun b => F (a, b) := fun a => (hSAux a).1.mul_left (latticeGaussianWeight M' s a)
    have hTsumFactor : ∀ a, ∑' b, F (a, b) = latticeGaussianWeight M' s a * ∑' b, h a b := fun a =>
      tsum_mul_left (f := h a) (a := latticeGaussianWeight M' s a)
    have hSummable : Summable F := by
      rw [summable_prod_of_nonneg hF0]
      refine ⟨hSummableFiber, Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (hsum'.mul_right (K + 1))⟩
      · rw [hTsumFactor]; exact mul_nonneg (hg0 a) (tsum_nonneg (hNonneg a))
      · rw [hTsumFactor]; exact mul_le_mul_of_nonneg_left (hSumLe a) (hg0 a)
    have hcomp : latticeGaussianWeight M s ∘ snocEquiv2 m = F := funext fun p => levelProduct_snoc M hM s p.1 p.2
    have hsum : Summable (latticeGaussianWeight M s) := by
      rw [← (snocEquiv2 m).summable_iff, hcomp]; exact hSummable
    have hTsumEq : ∑' z, latticeGaussianWeight M s z = ∑' a, latticeGaussianWeight M' s a * ∑' b, h a b := by
      rw [← (snocEquiv2 m).tsum_eq]
      change ∑' p, (latticeGaussianWeight M s ∘ snocEquiv2 m) p = _
      rw [hcomp, hSummable.tsum_prod' hSummableFiber]
      exact tsum_congr hTsumFactor
    have hGH : Summable fun a => latticeGaussianWeight M' s a * ∑' b, h a b := by
      simpa only [hTsumFactor] using ((summable_prod_of_nonneg hF0).mp hSummable).2
    refine ⟨hsum, ?_, fun h1 => ?_⟩
    · rw [hTsumEq, Fin.prod_univ_castSucc]
      calc ∑' a, latticeGaussianWeight M' s a * ∑' b, h a b ≤ ∑' a, latticeGaussianWeight M' s a * (K + 1) :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hSumLe a) (hg0 a)) hGH
              (hsum'.mul_right _)
        _ = (∑' a, latticeGaussianWeight M' s a) * (K + 1) := tsum_mul_right
        _ ≤ (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) + 1)) * (K + 1) :=
            mul_le_mul_of_nonneg_right hBoundAux (by linarith)
    · have hK1 : 1 ≤ K := h1 (Fin.last m)
      rw [hTsumEq, Fin.prod_univ_castSucc]
      calc (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) - 1)) * (K - 1)
            ≤ (∑' a, latticeGaussianWeight M' s a) * (K - 1) :=
            mul_le_mul_of_nonneg_right (hAux fun l => h1 l.castSucc) (by linarith)
        _ = ∑' a, latticeGaussianWeight M' s a * (K - 1) := tsum_mul_right.symm
        _ ≤ ∑' a, latticeGaussianWeight M' s a * ∑' b, h a b :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hSumGe a) (hg0 a))
              (hsum'.mul_right _) hGH

theorem sum_levelProduct_le_prod {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : ∀ k l : Fin m, k < l → M k l = 0)
    (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s) (t : Finset (Fin m → ℤ)) :
    ∑ z ∈ t, latticeGaussianWeight M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) := by
  obtain ⟨hsum, hTsumLe, -⟩ := summable_levelProduct_bounds hs M hM hd
  exact (hsum.sum_le_tsum t fun z _ => (Real.exp_pos _).le).trans hTsumLe

theorem exists_finset_levelProduct_ge {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s)
    (h1 : ∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (Fin m → ℤ),
      ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑ z ∈ t, latticeGaussianWeight M s z + δ := by
  obtain ⟨hsum, -, hDelta⟩ := summable_levelProduct_bounds hs M hM hd
  have hlt : ∑' z, latticeGaussianWeight M s z - δ < ∑' z, latticeGaussianWeight M s z := by linarith
  obtain ⟨t, ht⟩ := (hsum.hasSum.eventually (Ioi_mem_nhds hlt)).exists
  have ht' : ∑' z, latticeGaussianWeight M s z - δ < ∑ z ∈ t, latticeGaussianWeight M s z := ht
  exact ⟨t, by have := hDelta h1; linarith⟩

end ZetaTheory.Filter.Variance
