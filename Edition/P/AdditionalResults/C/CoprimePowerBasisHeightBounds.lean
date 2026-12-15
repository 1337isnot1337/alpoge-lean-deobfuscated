/- Reading edition
Shows products Pᵃ Qⁿ⁻¹⁻ᵃ Xᵇ of a coprime pair form a linearly independent family in degree
below n², bounds the height of their evaluations, and deduces the low-height point
property.
-/

import P.AdditionalResults.D.DynamicalUniformBoundednessFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.M
open Polynomial Height Module

section Indep
variable {L : Type} [Field L]

theorem coeffs_eq_zero_of_weighted_sum (P Q : L[X]) (hP : P ≠ 0) (hcop : IsCoprime P Q) :
    ∀ (k : ℕ) (B : Fin (k + 1) → L[X]), (∀ a, (B a).degree < P.degree) →
      ∑ a : Fin (k + 1), B a * P ^ (a : ℕ) * Q ^ (k - a) = 0 → ∀ a, B a = 0 := by
  intro k
  induction k with
  | zero =>
    intro B _ h a
    fin_cases a
    simpa using h
  | succ k ih =>
    intro B hB h
    have hSuccTerms : ∀ j : Fin (k + 1), B j.succ * P ^ ((j.succ : ℕ)) * Q ^ (k + 1 - (j.succ : ℕ))
        = P * (B j.succ * P ^ (j : ℕ) * Q ^ (k - j)) := by
      intro j
      rw [Fin.val_succ, Nat.add_sub_add_right, pow_succ]
      ring
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl (fun j _ => hSuccTerms j), ← Finset.mul_sum] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero] at h
    have hdvd : P ∣ B 0 * Q ^ (k + 1) := by
      have e : B 0 * Q ^ (k + 1) = -(P * ∑ j : Fin (k + 1), B j.succ * P ^ (j : ℕ) * Q ^ (k - j)) :=
        eq_neg_of_add_eq_zero_left h
      rw [e]
      exact (dvd_mul_right _ _).neg_right
    have h0 : B 0 = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt (hcop.pow_right.dvd_of_dvd_mul_right hdvd) (hB 0)
    have hs : ∑ j : Fin (k + 1), B j.succ * P ^ (j : ℕ) * Q ^ (k - j) = 0 := by
      rw [h0, zero_mul, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left hP
    have hsucc := ih (fun j => B j.succ) (fun j => hB _) hs
    intro a
    exact Fin.cases h0 (fun j => hsucc j) a

def weightedColumnBlocks (P Q : L[X]) (n : ℕ) (selectedCoordinates : Fin n × Fin n) : L[X] :=
  P ^ (selectedCoordinates.1 : ℕ) * Q ^ (n - 1 - selectedCoordinates.1) * X ^ (selectedCoordinates.2 : ℕ)

theorem blockBasis_linearIndependent (P Q : L[X]) (n : ℕ) (hn : 1 ≤ n) (hcop : IsCoprime P Q)
    (hPDegLe : P.natDegree ≤ n) (hQDegLe2 : Q.natDegree ≤ n) (htop : P.coeff n ≠ 0 ∨ Q.coeff n ≠ 0) :
    LinearIndependent L (weightedColumnBlocks P Q n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hRowDegreeLt : ∀ a : Fin (k + 1),
      (∑ b : Fin (k + 1), C (c (a, b)) * X ^ (b : ℕ)).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
    intro a
    rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [mem_degreeLT]
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact_mod_cast b.isLt
  have hsum : ∑ a : Fin (k + 1), (∑ b : Fin (k + 1), C (c (a, b)) * X ^ (b : ℕ)) * P ^ (a : ℕ) *
      Q ^ (k - a) = 0 := by
    rw [← hc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [weightedColumnBlocks, smul_eq_C_mul, Nat.add_sub_cancel]
    ring
  have hB0 : ∀ a : Fin (k + 1), ∑ b : Fin (k + 1), C (c (a, b)) * X ^ (b : ℕ) = 0 := by
    rcases htop with h | h
    · have hPNatDegree : P.natDegree = k + 1 := le_antisymm hPDegLe (le_natDegree_of_ne_zero h)
      have hP : P ≠ 0 := fun h' => h (by simp [h'])
      have hPdeg : P.degree = ((k + 1 : ℕ) : WithBot ℕ) := by rw [degree_eq_natDegree hP, hPNatDegree]
      exact coeffs_eq_zero_of_weighted_sum P Q hP hcop k _ (fun a => hPdeg ▸ hRowDegreeLt a) hsum
    · have hQNatDegree : Q.natDegree = k + 1 := le_antisymm hQDegLe2 (le_natDegree_of_ne_zero h)
      have hQ : Q ≠ 0 := fun h' => h (by simp [h'])
      have hQDegree : Q.degree = ((k + 1 : ℕ) : WithBot ℕ) := by rw [degree_eq_natDegree hQ, hQNatDegree]
      have hsum' : ∑ a : Fin (k + 1), (∑ b : Fin (k + 1), C (c (Fin.rev a, b)) * X ^ (b : ℕ)) *
          Q ^ (a : ℕ) * P ^ (k - a) = 0 := by
        have e := (Equiv.sum_comp Fin.revPerm (fun a : Fin (k + 1) =>
          (∑ b : Fin (k + 1), C (c (a, b)) * X ^ (b : ℕ)) * P ^ (a : ℕ) * Q ^ (k - a))).trans hsum
        refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) e
        have ha : (a : ℕ) ≤ k := Nat.lt_succ_iff.mp a.isLt
        simp only [Fin.revPerm_apply, Fin.val_rev]
        rw [show k + 1 - ((a : ℕ) + 1) = k - a by omega, show k - (k - (a : ℕ)) = a by omega]
        ring
      intro a
      have := coeffs_eq_zero_of_weighted_sum Q P hQ hcop.symm k _ (fun a => hQDegree ▸ hRowDegreeLt _) hsum' (Fin.rev a)
      simpa using this
  intro selectedCoordinates
  obtain ⟨a, b⟩ := selectedCoordinates
  have h1 := congrArg (fun p => p.coeff (b : ℕ)) (hB0 a)
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, Fin.val_inj] at h1
  simpa using h1

theorem blockBasis_mem_degreeLT (P Q : L[X]) (n : ℕ) (hPDegLe : P.natDegree ≤ n) (hQDegLe2 : Q.natDegree ≤ n)
    (selectedCoordinates : Fin n × Fin n) : weightedColumnBlocks P Q n selectedCoordinates ∈ degreeLT L (n ^ 2) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := selectedCoordinates
  rw [mem_degreeLT]
  refine degree_le_natDegree.trans_lt ?_
  have h1 : (weightedColumnBlocks P Q n (⟨a, ha⟩, ⟨b, hb⟩)).natDegree ≤ a * n + (n - 1 - a) * n + b := by
    unfold weightedColumnBlocks
    refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add ?_ ?_)) ?_)
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hPDegLe)
    · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hQDegLe2)
    · exact natDegree_X_pow_le _
  have h2 : a * n + (n - 1 - a) * n + b < n ^ 2 := by
    have e : a * n + (n - 1 - a) * n = (n - 1) * n := by rw [← add_mul]; congr 1; omega
    rw [e]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  exact_mod_cast h1.trans_lt h2

theorem prod_ite_lt_eq_pow_mul_pow (A B : L) (N a : ℕ) (ha : a ≤ N) :
    ∏ j : Fin N, (if (j : ℕ) < a then A else B) = A ^ a * B ^ (N - a) := by
  refine (Fin.prod_univ_eq_prod_range (fun j => if j < a then A else B) N).trans ?_
  have h1 : (Finset.range N).filter (fun j => j < a) = Finset.range a := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2 : (Finset.range N).filter (fun j => ¬ j < a) = Finset.Ico a N := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, h1, h2, Finset.card_range, Nat.card_Ico]

end Indep

section EffectiveMixedShimuraModelForm
variable {L : Type} [Field L] [NumberField L]

theorem logHeight_blockBasis_eval_le (P Q : L[X]) (n : ℕ) (x : L) (hV : (![P.eval x, Q.eval x] : Fin 2 → L) ≠ 0) :
    logHeight (fun selectedCoordinates : Fin n × Fin n => (weightedColumnBlocks P Q n selectedCoordinates).eval x) ≤
      ((n - 1 : ℕ) : ℝ) * (logHeight ![P.eval x, Q.eval x] + logHeight ![x, 1]) := by
  have hY : (![x, 1] : Fin 2 → L) ≠ 0 := fun h => by simpa using congrFun h 1
  let xs : Fin (n - 1) ⊕ Fin (n - 1) → Fin 2 → L :=
    Sum.elim (fun _ => ![P.eval x, Q.eval x]) (fun _ => ![x, 1])
  have hxs : ∀ a, xs a ≠ 0 := by
    rintro (a | a)
    · exact hV
    · exact hY
  have hLogHeightProd := logHeight_fun_prod_eq (ι := fun _ => Fin 2) hxs
  let pairPattern : Fin n × Fin n → (Fin (n - 1) ⊕ Fin (n - 1) → Fin 2) := fun selectedCoordinates =>
    Sum.elim (fun j => if (j : ℕ) < selectedCoordinates.1 then 0 else 1) (fun j => if (j : ℕ) < selectedCoordinates.2 then 0 else 1)
  have hcomp : (fun selectedCoordinates : Fin n × Fin n => (weightedColumnBlocks P Q n selectedCoordinates).eval x) =
      (fun I : Fin (n - 1) ⊕ Fin (n - 1) → Fin 2 => ∏ a, xs a (I a)) ∘ pairPattern := by
    funext selectedCoordinates
    have ha : (selectedCoordinates.1 : ℕ) ≤ n - 1 := by have := selectedCoordinates.1.isLt; omega
    have hb : (selectedCoordinates.2 : ℕ) ≤ n - 1 := by have := selectedCoordinates.2.isLt; omega
    have e1 : ∏ j : Fin (n - 1), (![P.eval x, Q.eval x] : Fin 2 → L) (if (j : ℕ) < selectedCoordinates.1 then 0 else 1) =
        P.eval x ^ (selectedCoordinates.1 : ℕ) * Q.eval x ^ (n - 1 - selectedCoordinates.1) := by
      rw [← prod_ite_lt_eq_pow_mul_pow _ _ _ _ ha]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
    have e2 : ∏ j : Fin (n - 1), (![x, 1] : Fin 2 → L) (if (j : ℕ) < selectedCoordinates.2 then 0 else 1) =
        x ^ (selectedCoordinates.2 : ℕ) := by
      have := prod_ite_lt_eq_pow_mul_pow x 1 (n - 1) _ hb
      rw [one_pow, mul_one] at this
      rw [← this]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
    simp only [Function.comp, Fintype.prod_sum_type, xs, pairPattern, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e2]
    simp [weightedColumnBlocks, eval_mul, eval_pow, eval_X]
  calc _ = logHeight ((fun I : Fin (n - 1) ⊕ Fin (n - 1) → Fin 2 => ∏ a, xs a (I a)) ∘ pairPattern) := by
        rw [hcomp]
    _ ≤ logHeight (fun I : Fin (n - 1) ⊕ Fin (n - 1) → Fin 2 => ∏ a, xs a (I a)) :=
        logHeight_comp_le _ _
    _ = ∑ a, logHeight (xs a) := hLogHeightProd
    _ = _ := by
        rw [Fintype.sum_sum_type]
        simp [xs]
        ring

end EffectiveMixedShimuraModelForm

theorem small_height_points_property (m0 : Resultant3.HomogeneousMapProperties) : Resultant3.SmallGraphHeightGivesEvaluationBasis := by
  intro L _ _ n g U A hn hA
  obtain ⟨hPDegLe, hQDegLe2, hcop, htop, -, -, hPairing, hPairingNeZero, -⟩ := m0 L n g
  let e : Fin (n ^ 2) ≃ Fin n × Fin n := (finCongr (sq n)).trans finProdFinEquiv.symm
  refine ⟨fun i => weightedColumnBlocks (Resultant3.dehomogenize3 g.F) (Resultant3.dehomogenize3 g.G) n (e i), ?_, ?_⟩
  · have hli : LinearIndependent L (fun i => weightedColumnBlocks (Resultant3.dehomogenize3 g.F) (Resultant3.dehomogenize3 g.G) n (e i)) :=
      (blockBasis_linearIndependent _ _ n hn hcop hPDegLe hQDegLe2 htop).comp e e.injective
    have hle : Submodule.span L (Set.range fun i => weightedColumnBlocks (Resultant3.dehomogenize3 g.F) (Resultant3.dehomogenize3 g.G) n (e i)) ≤
        degreeLT L (n ^ 2) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact blockBasis_mem_degreeLT _ _ n hPDegLe hQDegLe2 (e i)
    have : FiniteDimensional L (degreeLT L (n ^ 2)) :=
      LinearEquiv.finiteDimensional (degreeLTEquiv L (n ^ 2)).symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [finrank_span_eq_card hli, Fintype.card_fin, (degreeLTEquiv L (n ^ 2)).finrank_eq,
      Module.finrank_fin_fun]
  · intro x hx
    have hv1 : (![x, 1] : Fin 2 → L) ≠ 0 := fun h => by simpa using congrFun h 1
    have hV : (![(Resultant3.dehomogenize3 g.F).eval x, (Resultant3.dehomogenize3 g.G).eval x] : Fin 2 → L) ≠ 0 := by
      rw [← hPairing x]; exact hPairingNeZero _ hv1
    have h1 := logHeight_blockBasis_eval_le (Resultant3.dehomogenize3 g.F) (Resultant3.dehomogenize3 g.G) n x hV
    have h2 : logHeight (fun i => (weightedColumnBlocks (Resultant3.dehomogenize3 g.F) (Resultant3.dehomogenize3 g.G) n (e i)).eval x) ≤
        logHeight (fun selectedCoordinates => (weightedColumnBlocks (Resultant3.dehomogenize3 g.F) (Resultant3.dehomogenize3 g.G) n selectedCoordinates).eval x) :=
      logHeight_comp_le (⇑e) (fun selectedCoordinates => (weightedColumnBlocks (Resultant3.dehomogenize3 g.F) (Resultant3.dehomogenize3 g.G) n selectedCoordinates).eval x)
    have h3 := hA x hx
    rw [hPairing x, logHeight₁_eq_logHeight] at h3
    have hS0 : 0 ≤ logHeight (![(Resultant3.dehomogenize3 g.F).eval x, (Resultant3.dehomogenize3 g.G).eval x] : Fin 2 → L) +
        logHeight (![x, 1] : Fin 2 → L) := add_nonneg (logHeight_nonneg _) (logHeight_nonneg _)
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hc] at h1
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)]

end TwoEmbeddingInterpolation.M
