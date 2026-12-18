/- Reading edition
Defines wittMatrixSubst on ι × Fin d coordinates. Over a field K, it preserves monomial
exactWeight for weights depending only on ι, composes with ev, and in characteristic p
acts on wittFrobeniusSubstitution (X q) via ((c q.2 a).coeff 0)^p^(n-1).
-/

import P.ExplicitBounds.I.IntegralCoordinateTransferDefinitions
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittAdditionPullbackVariables

section

noncomputable section

namespace ArithBounds.IntegralCoordinateTransfer

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def wittMatrixSubst (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) :
    CoordPolynomial K (fun _ : ι × Fin d => n) →ₐ[K] CoordPolynomial K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c q.2 a) *
      wittVariables p (fun _ : ι × Fin d => n) K (q.1, a))

section FiltrationTheory

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {σ : Type} {dep : σ → ℕ}

private def scaledWeightFiltration (ω : σ → ℝ) (s : ℝ) : WittAuxiliary.Filtration2 (CoordPolynomial K dep) where
  F γ := (exactWeight p dep K ω (s * γ)).toAddSubgroup
  one := by simpa using weightedHomog_pow_mem (zero_mem (exactWeight p dep K ω 0)) 0
  mul ha hb := by simpa [mul_add] using weightedHomog_mul_mem ha hb

variable {p}

private theorem X_mem_of_coordinate_weight (ω : σ → ℝ) (v : CoordIndex dep) :
    (X v : CoordPolynomial K dep) ∈ exactWeight p dep K ω (ω v.1.1 * coordWeight p v) := by
  simp [mem_exactWeight_iff, support_X, indexWeight, Finsupp.weight_single]

private theorem C_mem_exact_weight_zero (ω : σ → ℝ) (x : K) : (C x : CoordPolynomial K dep) ∈ exactWeight p dep K ω 0 := by
  rw [mem_exactWeight_iff]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, map_zero]

private theorem mem_scaled_weight_filtration_iff {ω : σ → ℝ} {s : ℝ} {γ : ℤ} {x : CoordPolynomial K dep} :
    x ∈ (scaledWeightFiltration p ω s).F γ ↔ x ∈ exactWeight p dep K ω (s * γ) := Iff.rfl

end FiltrationTheory

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {d n : ℕ}

private theorem witt_matrix_subst_X_exact_weight (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ)
    (v : CoordIndex fun _ : ι × Fin d => n) :
    wittMatrixSubst p K ι d n c (X v) ∈
      exactWeight p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (ω v.1.1.1 * coordWeight p v) := by
  let Φ := scaledWeightFiltration p (dep := fun _ : ι × Fin d => n) (K := K) (fun q => ω q.1)
    (ω v.1.1.1 * (p / p ^ n))
  have hScaledPowEq (j : ℕ) : ω v.1.1.1 * (p / p ^ n) * ((1 * (p : ℤ) ^ j : ℤ) : ℝ) =
      ω v.1.1.1 * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
    push_cast
    ring
  have huni (a : Fin d) : WittAuxiliary.HasWittDegreeBound Φ 1 v.1.2 (wittVariables p (fun _ : ι × Fin d => n) K (v.1.1.1, a)) := by
    intro j _
    rw [mem_scaled_weight_filtration_iff, hScaledPowEq]
    simp only [wittVariables, WittVector.coeff_mk]
    split_ifs with h
    · exact X_mem_of_coordinate_weight (dep := fun _ : ι × Fin d => n) _ ⟨((v.1.1.1, a), j), h⟩
    · exact zero_mem _
  have hC (x : K) : algebraMap K (CoordPolynomial K fun _ : ι × Fin d => n) x ∈ Φ.F 0 := by
    rw [mem_scaled_weight_filtration_iff, Int.cast_zero, mul_zero, algebraMap_eq]
    exact C_mem_exact_weight_zero _ x
  have hUniformBound := WittAuxiliary.HasWittDegreeBound.act2 hC c huni v.1.1.2 v.1.2 le_rfl
  rw [mem_scaled_weight_filtration_iff, hScaledPowEq] at hUniformBound
  rw [wittMatrixSubst, ev_X]
  exact hUniformBound

theorem witt_matrix_subst_monomial_weight (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (a : WittMultiIndex (fun _ : ι × Fin d => n)) :
    wittMatrixSubst p K ι d n c (monomial a 1) ∈
      exactWeight p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (indexWeight p (fun q => ω q.1) a) := by
  induction a using Finsupp.induction with
  | zero => simpa [indexWeight] using C_mem_exact_weight_zero (p := p) (dep := fun _ : ι × Fin d => n) _ (1 : K)
  | single_add v k a _ _ ih =>
    rw [← one_mul (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow, multiIndexWeight_add]
    convert weightedHomog_mul_mem (weightedHomog_pow_mem (witt_matrix_subst_X_exact_weight c ω v) k) ih using 2
    simp [indexWeight, Finsupp.weight_single]

theorem eval_comp_witt_matrix_subst (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (S : Type) [CommRing S] [Algebra K S]
    (z : CoordinateFamily p (ι × Fin d) S) :
    (ev K (fun _ : ι × Fin d => n) z).comp (wittMatrixSubst p K ι d n c) =
      ev K (fun _ : ι × Fin d => n)
        (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) := by
  rw [wittMatrixSubst]
  have hEvalIdentity (Q : CoordPolynomial K (fun _ : ι × Fin d => n)) := ev_map_eq (ev K (fun _ : ι × Fin d => n) z)
    (fun q => ∑ a : Fin d, WittVector.map (C : K →+* CoordPolynomial K (fun _ : ι × Fin d => n)) (c q.2 a) *
      wittVariables p (fun _ : ι × Fin d => n) K (q.1, a)) Q
  refine (AlgHom.ext hEvalIdentity).trans (ev_eq_of_truncate_eq fun q => ?_)
  simp only [CoordinateFamily.map, map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => congr_arg₂ (· * ·) ?_
    (truncate_map_ev_genericWitt (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a))
  congr 1
  ext i
  simp [WittVector.map_coeff]

theorem witt_matrix_subst_frobenius_X (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type)
    (d n : ℕ) (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d) :
    wittMatrixSubst p K ι d n c (wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) K (X q)) =
      wittFrobeniusSubstitution p (fun _ : ι × Fin d => n) K
        (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a)) := by
  have hConstCoeffEq : wittMatrixSubst p K ι d n c ((wittVariables p (fun _ : ι × Fin d => n) K q).coeff 0) =
      ∑ a : Fin d, C ((c q.2 a).coeff 0) * (wittVariables p (fun _ : ι × Fin d => n) K (q.1, a)).coeff 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [wittVariables]
    · rw [AdditionPullback.wittVariables_coeff hn, wittMatrixSubst, ev_X]
      dsimp only [AdditionPullback.mkCoord]
      rw [← WittVector.constantCoeff_apply, map_sum]
      simp only [map_mul, WittVector.constantCoeff_apply, WittVector.map_coeff]
  simp only [wittFrobeniusSubstitution, aeval_X, map_pow, hConstCoeffEq, sum_pow_char_pow, map_sum, map_mul, mul_pow, aeval_C,
    algebraMap_eq]

end ArithBounds.IntegralCoordinateTransfer
