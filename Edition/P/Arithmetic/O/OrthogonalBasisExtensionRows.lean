/- Reading edition
Proves coefficient rearrangement and supremum splitting identities, then constructs
Galois-fixed row vectors spanning a partial basis whose norms are orthogonal in the
ultrametric sense.
-/

import P.Arithmetic.U.UltrametricNormsOnSubspaces

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.UltrametricNorms

open ArithmeticCore.ValuedFunctionFields
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem algEquiv_apply_of_mem {N : FiniteIntermediateField L t} (σ : Ω ≃ₐ[N.1] Ω) {a : Ω} (ha : a ∈ N.1) : σ a = a :=
  σ.commutes ⟨a, ha⟩

theorem sub_sum_smul_combine {k r : ℕ} (e : Fin r → V) (g : Fin k → Fin r → Ω) (p : Fin r → Ω) (a : Fin k → Ω) :
    ∑ j, p j • e j - ∑ i, a i • ∑ j, g i j • e j = ∑ j, (p j - ∑ i, a i * g i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem sup_fin_succ_eq_max2 {k : ℕ} (f : Fin (k + 1) → ℝ≥0) :
    Finset.univ.sup f = max (Finset.univ.sup fun i => f (Fin.castSucc i)) (f (Fin.last k)) := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (max_le ?_ (Finset.le_sup (Finset.mem_univ _)))
  · refine Fin.lastCases (le_max_right _ _) (fun i => ?_) i
    exact le_max_of_le_left (Finset.le_sup (f := fun i => f (Fin.castSucc i)) (Finset.mem_univ i))
  · exact Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _)

theorem exists_orthogonal_basis2 (N : FiniteIntermediateField L t) (b : NormalizedPlace L t) (μ : V → ℝ≥0) {r : ℕ} (e : Fin r → V)
    (hU : IsUltrametricNorm2 b.1 μ (Submodule.span Ω (Set.range e)))
    (hBestApprox : ∀ U : Submodule Ω V, U ≤ Submodule.span Ω (Set.range e) →
      ∀ y ∈ Submodule.span Ω (Set.range e), ∃ u ∈ U, ∀ u' ∈ U, μ (y - u) ≤ μ (y - u'))
    (hli : LinearIndependent Ω e)
    (hinv : ∀ γ : Ω ≃ₐ[N.1] Ω, b.IsPullbackBy γ b → ∀ a : Fin r → Ω, μ (∑ i, a i • e i) = μ (∑ i, γ (a i) • e i))
    (hNatCastOne : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1)
    (happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.IsPullbackBy γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε) :
    ∀ k ≤ r, ∃ g : Fin k → Fin r → Ω, (∀ i j, g i j ∈ N.1) ∧ (∀ i (j : Fin r), k ≤ j.1 → g i j = 0) ∧
      (∀ i, ∑ j, g i j • e j ≠ 0) ∧
      ∀ a : Fin k → Ω, μ (∑ i, a i • ∑ j, g i j • e j) =
        Finset.univ.sup fun i => b.1 (a i) * μ (∑ j, g i j • e j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun a => ?_⟩
    simp [hU.apply_zero2]
  | succ k ih =>
    intro hk
    obtain ⟨g, hgEq, hg0, hgne, hgSpec⟩ := ih (Nat.le_of_succ_le hk)
    set W := Submodule.span Ω (Set.range e)
    have hSpanW : ∀ c : Fin r → Ω, ∑ j, c j • e j ∈ W := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    set x : Fin k → V := fun i => ∑ j, g i j • e j
    set U := Submodule.span Ω (Set.range x)
    have hUW : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hSpanW _)
    have hSpanU : ∀ a : Fin k → Ω, ∑ i, a i • x i ∈ U := fun a =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    set indexK : Fin r := ⟨k, hk⟩
    set p : Fin r → Ω := Pi.single indexK 1
    have hpMem : ∀ j, p j ∈ N.1 := by
      intro j
      by_cases h : j = indexK
      · subst h; simp [p]
      · simp [p, h]
    have hD : ∀ a : Fin k → Ω, ∑ j, p j • e j - ∑ i, a i • x i = ∑ j, (p j - ∑ i, a i * g i j) • e j :=
      fun a => sub_sum_smul_combine e g p a
    obtain ⟨u, hu, hbu⟩ := hBestApprox U hUW _ (hSpanW p)
    obtain ⟨a0, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
    set d := μ (∑ j, p j • e j - ∑ i, a0 i • x i) with hd
    have hdPos : 0 < d := by
      refine pos_iff_ne_zero.mpr fun h0 => ?_
      have hz := hU.eq_zero _ (W.sub_mem (hSpanW p) (hUW (hSpanU a0))) h0
      rw [hD] at hz
      have := Fintype.linearIndependent_iff.mp hli _ hz indexK
      simp [p, hg0 _ indexK le_rfl] at this
    obtain ⟨K, n, γ, hn, hsK, hGammaMap, hGammaMem, hGammaBound, hApprox⟩ := happ (Finset.univ.image a0)
    have ha0Mem : ∀ i, a0 i ∈ K := fun i => hsK _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hGammaPowMem2 : ∀ m : ℕ, ∀ a ∈ K, (γ ^ m) a ∈ K := by
      intro m
      induction m with
      | zero => intro a ha; simpa using ha
      | succ m ih => intro a ha; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (hGammaMem a ha)
    have hGammaPowSymm : ∀ m : ℕ, b.IsPullbackBy (⇑(γ ^ m)) b := by
      intro m
      induction m with
      | zero => intro a; simp
      | succ m ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ← ih (γ a)]; exact hGammaMap a
    have hdm : ∀ m : ℕ, μ (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) = d := by
      intro m
      rw [hd, hD, hD, hinv (γ ^ m) (hGammaPowSymm m) (fun j => p j - ∑ i, a0 i * g i j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [map_sub, map_sum, algEquiv_apply_of_mem _ (hpMem j)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, algEquiv_apply_of_mem _ (hgEq i j)]
    have hnNeZero : (n : Ω) ≠ 0 := by
      intro h
      have h1 := hNatCastOne n hn.ne'
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    set avgCoeff : Fin k → Ω := fun i => (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (γ ^ m) (a0 i)
    have hAvgMem : ∀ i, avgCoeff i ∈ K := fun i =>
      mul_mem (inv_mem (natCast_mem K n)) (sum_mem fun m _ => hGammaPowMem2 m _ (ha0Mem i))
    have hAvgFixed : ∀ i, γ (avgCoeff i) = avgCoeff i := by
      intro i
      simp only [avgCoeff, map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      have h1 : ∀ m : ℕ, γ ((γ ^ m) (a0 i)) = (γ ^ (m + 1)) (a0 i) := by
        intro m; rw [pow_succ', AlgEquiv.mul_apply]
      simp_rw [h1]
      have e1 := Finset.sum_range_succ' (fun m => (γ ^ m) (a0 i)) n
      have e2 := Finset.sum_range_succ (fun m => (γ ^ m) (a0 i)) n
      simp only [pow_zero, AlgEquiv.one_apply, hGammaBound _ (ha0Mem i)] at e1 e2
      linear_combination e2 - e1
    have hAvgBound2 : μ (∑ j, p j • e j - ∑ i, avgCoeff i • x i) ≤ d := by
      have hAvgEq : ∀ j, p j - ∑ i, avgCoeff i * g i j =
          (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (p j - ∑ i, (γ ^ m) (a0 i) * g i j) := by
        intro j
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hnNeZero, one_mul, Finset.sum_comm, Finset.mul_sum]
        simp only [avgCoeff, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have hsum : ∑ j, p j • e j - ∑ i, avgCoeff i • x i =
          (n : Ω)⁻¹ • ∑ m ∈ Finset.range n, (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) := by
        simp only [hD, hAvgEq, mul_smul, Finset.sum_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
      rw [hsum, hU.smul _ _ (Submodule.sum_mem _ fun m _ => W.sub_mem (hSpanW p) (hUW (hSpanU _))),
        map_inv₀, hNatCastOne n hn.ne', inv_one, one_mul]
      refine (hU.apply_sum_le_sup2 _ _ fun m => W.sub_mem (hSpanW p) (hUW (hSpanU _))).trans (Finset.sup_le fun m _ => ?_)
      rw [hdm m]
    set C := Finset.univ.sup fun i => μ (x i)
    set ε := d / (C + 1) with hε
    have hEpsPos : 0 < ε := div_pos hdPos (by positivity)
    choose a' hFixedPolar hApproxLt using fun i => hApprox (avgCoeff i) (hAvgMem i) (hAvgFixed i) ε hEpsPos
    set residual : Fin r → Ω := fun j => p j - ∑ i, a' i * g i j
    have hCoeffMem29 : ∀ j, residual j ∈ N.1 := fun j =>
      sub_mem (hpMem j) (sum_mem fun i _ => mul_mem (hFixedPolar i) (hgEq i j))
    have hCoeffTailZero : ∀ j : Fin r, k + 1 ≤ j.1 → residual j = 0 := by
      intro j hj
      have hjk : j ≠ indexK := fun h => by rw [h] at hj; simp [indexK] at hj
      simp [residual, p, hjk, fun i => hg0 i j (by omega)]
    set residualVec := ∑ j, residual j • e j
    have hResidualEq : residualVec = ∑ j, p j • e j - ∑ i, a' i • x i := (hD a').symm
    have hResidualMem : residualVec ∈ W := hSpanW residual
    have hDistLower2 : ∀ u ∈ U, d ≤ μ (residualVec + u) := by
      intro u hu
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
      have h1 := hbu (∑ i, (a' i - c i) • x i) (hSpanU _)
      have h2 : ∑ j, p j • e j - ∑ i, (a' i - c i) • x i = residualVec + ∑ i, c i • x i := by
        rw [hResidualEq]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h2] at h1
      exact h1
    have hResidualLe : μ residualVec ≤ d := by
      have h1 : residualVec = (∑ j, p j • e j - ∑ i, avgCoeff i • x i) + ∑ i, (avgCoeff i - a' i) • x i := by
        rw [hResidualEq]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h1]
      refine (hU.add_le _ (W.sub_mem (hSpanW p) (hUW (hSpanU _))) _ (hUW (hSpanU _))).trans (max_le hAvgBound2 ?_)
      rw [hgSpec]
      refine Finset.sup_le fun i _ => ?_
      calc b.1 (avgCoeff i - a' i) * μ (∑ j, g i j • e j) ≤ ε * C :=
            mul_le_mul' (hApproxLt i).le (Finset.le_sup (f := fun i => μ (x i)) (Finset.mem_univ i))
        _ ≤ d := by
          rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_right le_self_add d
    have hResidualMin : ∀ u ∈ U, μ residualVec ≤ μ (residualVec + u) := fun u hu => hResidualLe.trans (hDistLower2 u hu)
    have hResidualNe : residualVec ≠ 0 := by
      intro h0
      have h1 := hDistLower2 0 U.zero_mem
      rw [h0, add_zero, hU.apply_zero2] at h1
      exact (not_le.mpr hdPos) h1
    refine ⟨Fin.snoc g residual, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hCoeffMem29 j
      · simpa using hgEq i j
    · intro i j hj
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hCoeffTailZero j hj
      · simpa using hg0 i j (by omega)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hResidualNe
      · simpa using hgne i
    · intro a
      rw [Fin.sum_univ_castSucc, sup_fin_succ_eq_max2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← hgSpec fun i => a (Fin.castSucc i)]
      set c := a (Fin.last k)
      change μ (∑ i, a (Fin.castSucc i) • x i + c • residualVec) = max (μ (∑ i, a (Fin.castSucc i) • x i)) (b.1 c * μ residualVec)
      by_cases hc0 : c = 0
      · rw [hc0, zero_smul, add_zero, map_zero, zero_mul, max_eq_left (by positivity)]
      have hcs : c • ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i = ∑ i, a (Fin.castSucc i) • x i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      have hrw : ∑ i, a (Fin.castSucc i) • x i + c • residualVec =
          c • (residualVec + ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) := by
        rw [smul_add, hcs, add_comm]
      have hScaleEq : b.1 c * μ (∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) = μ (∑ i, a (Fin.castSucc i) • x i) := by
        rw [← hU.smul c _ (hUW (hSpanU _)), hcs]
      rw [hrw, hU.smul c _ (W.add_mem hResidualMem (hUW (hSpanU _))), hU.add_eq_max_of_dist_min hUW hResidualMem hResidualMin (hSpanU _),
        mul_max_of_nonneg _ _ (by positivity), hScaleEq, max_comm]

end ArithmeticCore.ValuedFunctionFields.UltrametricNorms
