/- Reading edition
Using reversed ordered products of invertible 2×2 matrices linked by twisted commutation
relations, shows that scalar products force the sixth m-th power of adjugate(Y0)·T0 to be
scalar.
-/

module
public import P.Consequences.A.AutomorphyFactorQuotient

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

private def revProd {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) : M :=
  (List.ofFn fun i : Fin n => f (n - 1 - i)).prod

private lemma revProd_zero {M : Type*} [Monoid M] (f : ℕ → M) : revProd f 0 = 1 := by
  simp [revProd]

private lemma revProd_succ {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) :
    revProd f (n + 1) = f n * revProd f n := by
  unfold revProd
  rw [List.ofFn_succ, List.prod_cons]
  refine congrArg₂ (· * ·) (by simp) (congrArg List.prod (congrArg _ (funext fun i => congrArg f ?_)))
  simp only [Fin.val_succ]
  omega

private lemma revProd_succ_shift (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) :
    revProd T (i + 1) = revProd (fun j => T (j + 1)) i * T 0 := by
  induction i with
  | zero => simp [revProd_succ, revProd_zero]
  | succ i ih => rw [revProd_succ, ih, revProd_succ, Matrix.mul_assoc]

private lemma twisted_product_relation (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i < m → ∃ K : ZMod p, K • (Y i * revProd T i) = revProd (fun j => T (j + 1)) i * Y 0 := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [revProd_zero]⟩
  | succ i ih =>
    intro hi
    obtain ⟨K, hK⟩ := ih (by omega)
    refine ⟨K * k i, ?_⟩
    rw [revProd_succ (fun j => T (j + 1)), Matrix.mul_assoc, ← hK, Matrix.mul_smul,
      ← Matrix.mul_assoc, hrel i hi, revProd_succ, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma revProd_scalar_relation (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i)) :
    ∀ i, i ≤ m → ∃ c : ZMod p, c • revProd Y i = revProd T i * ((T 0).adjugate * Y 0) ^ i := by
  intro i
  induction i with
  | zero => intro _; exact ⟨1, by simp [revProd_zero]⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, hc⟩ := ih (by omega)
    obtain ⟨K, hK⟩ := twisted_product_relation m T Y k hrel i (by omega)
    refine ⟨(T 0).det * K * c, ?_⟩
    have hMulAdjugate : T 0 * ((T 0).adjugate * Y 0) = (T 0).det • Y 0 := by
      rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
    calc ((T 0).det * K * c) • revProd Y (i + 1)
        = (T 0).det • (K • (Y i * revProd T i)) * ((T 0).adjugate * Y 0) ^ i := by
          rw [revProd_succ, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, ← hc, Matrix.mul_smul,
            smul_smul, smul_smul]
      _ = revProd T (i + 1) * ((T 0).adjugate * Y 0) ^ (i + 1) := by
          rw [hK, revProd_succ_shift, pow_succ', Matrix.mul_assoc (revProd _ i) (T 0),
            ← Matrix.mul_assoc (T 0), hMulAdjugate]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private lemma commute_scalar_of_mul {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X * Z = s • 1) : Z * X = s • 1 := by
  have hu : IsUnit X.det := isUnit_iff_ne_zero.mpr hX
  have hZEq : Z = X⁻¹ * (s • 1) := by rw [← h, Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  rw [hZEq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu]

private lemma scalar_ne_zero_of_det {X : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p}
    (hX : X.det ≠ 0) (h : X = s • 1) : s ≠ 0 := by
  rintro rfl
  simp [h] at hX

private lemma scalar_pow_of_inverse {X Z : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (N : ℕ)
    (hDetNeZero32 : X.det ≠ 0) (hXZ : X * Z = s • 1) (hc : Commute X Z) (hX : IsScalarMatrix (X ^ N)) :
    IsScalarMatrix (Z ^ N) := by
  obtain ⟨b, hb⟩ := hX
  have hbNeZero : b ≠ 0 := scalar_ne_zero_of_det (by rw [Matrix.det_pow]; exact pow_ne_zero _ hDetNeZero32) hb
  have hScalarProduct : b • Z ^ N = s ^ N • 1 :=
    calc b • Z ^ N = X ^ N * Z ^ N := by rw [hb, Matrix.smul_mul, Matrix.one_mul]
      _ = (X * Z) ^ N := (hc.mul_pow N).symm
      _ = s ^ N • 1 := by rw [hXZ, smul_pow, one_pow]
  exact ⟨b⁻¹ * s ^ N, by rw [← smul_smul, ← hScalarProduct, smul_smul, inv_mul_cancel₀ hbNeZero, one_smul]⟩

private lemma revProd_det_ne_zero (T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p)) (hT : ∀ i, (T i).det ≠ 0)
    (n : ℕ) : (revProd T n).det ≠ 0 := by
  induction n with
  | zero => simp [revProd_zero]
  | succ n ih => rw [revProd_succ, Matrix.det_mul]; exact mul_ne_zero (hT n) ih

theorem adjugate_power_scalar (m : ℕ) (T Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p))
    (k : ℕ → ZMod p) (hT : ∀ i, (T i).det ≠ 0) (hY : ∀ i, (Y i).det ≠ 0)
    (hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = k i • (Y (i + 1) * T i))
    (hScalarProduct : IsScalarMatrix (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod)
    (hP : IsScalarMatrix ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6)) :
    IsScalarMatrix (((Y 0).adjugate * T 0) ^ (6 * m)) := by
  change IsScalarMatrix (revProd Y m) at hScalarProduct
  change IsScalarMatrix (revProd T m ^ 6) at hP
  set B := (T 0).adjugate * Y 0 with hBDef
  obtain ⟨a, ha⟩ := hScalarProduct
  obtain ⟨c, hc⟩ := revProd_scalar_relation m T Y k hrel m le_rfl
  have hProdScalar : revProd T m * B ^ m = (c * a) • 1 := by rw [← hc, ha, smul_smul]
  have hScalarPow := revProd_det_ne_zero T hT m
  have hPowSixScalar : IsScalarMatrix ((B ^ m) ^ 6) :=
    scalar_pow_of_inverse 6 hScalarPow hProdScalar
      (hProdScalar.trans (commute_scalar_of_mul hScalarPow hProdScalar).symm) hP
  have hDetBNeZero : B.det ≠ 0 := by
    rw [hBDef, Matrix.det_mul, Matrix.det_adjugate]
    exact mul_ne_zero (pow_ne_zero _ (hT 0)) (hY 0)
  have hBC : B * ((Y 0).adjugate * T 0) = ((Y 0).det * (T 0).det) • 1 := by
    rw [hBDef, Matrix.mul_assoc, ← Matrix.mul_assoc (Y 0), Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.adjugate_mul, smul_smul]
  exact scalar_pow_of_inverse (6 * m) hDetBNeZero hBC
    (hBC.trans (commute_scalar_of_mul hDetBNeZero hBC).symm) (by rw [pow_mul']; exact hPowSixScalar)

end ArithmeticResults.DegreeTheory
