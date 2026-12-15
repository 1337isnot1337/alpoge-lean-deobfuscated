/- Reading edition
Shows that elements supported over a subfield stay supported under subfield closure, and
uses eventual ring homomorphism behaviour along a filter to prove a denominator clearing
statement.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.DenominatorClearing4

open Filter Module Polynomial Coordinates4

theorem eventually_map_finset_sum {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] {φ : I → K → Qbar}
    (h : EventuallyRingHom2 U (B := fun _ => Qbar) φ) {κ : Type} (a : κ → K) {x : K}
    (hx : x ∈ IntermediateField.adjoin ℚ (Set.range a)) :
    ∀ᶠ i in U, φ i x ∈ Subfield.closure (Set.range fun t => φ i (a t)) := by
  have hle : (IntermediateField.adjoin ℚ (Set.range a)).toSubfield ≤
      h.eventualComap fun i => Subfield.closure (Set.range fun t => φ i (a t)) := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨t, rfl⟩)
    · rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
    · exact (h.mem_eventualComap_iff _ _).2 (.of_forall fun i => Subfield.subset_closure ⟨t, rfl⟩)
  exact (h.mem_eventualComap_iff _ x).1 (hle hx)

theorem supportedOn_subfield_closure {F : Type} [Field F] [Algebra F Qbar] {κ : Type} {b : κ → Qbar} (hb : ∀ t, IsInBaseField F (b t))
    {y : Qbar} (hy : y ∈ Subfield.closure (Set.range b)) : IsInBaseField F y := by
  have hle : Subfield.closure (Set.range b) ≤ (algebraMap F Qbar).fieldRange := by
    rw [Subfield.closure_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hc⟩ := hb t
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := hle hy
  exact ⟨c, hc⟩

theorem eventually_map_finset_prod {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] {φ : I → K → Qbar}
    (h : EventuallyRingHom2 U (B := fun _ => Qbar) φ) {κ : Type} (a : κ → K) (c : K)
    (hc : IsIntegral (IntermediateField.adjoin ℚ (Set.range a)) c) (hD : denominatorClearingStatement)
    (hpos : ∀ y : Qbar, 0 ≤ ht ![y]) :
    ∃ n : ℕ, ∀ᶠ i in U, TangentFrame.ForallNumberField fun F _ _ _ => (∀ t, IsInBaseField F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
      Real.log M ≤ n * finrank ℚ F * ht ![φ i c] ∧
        ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v → v M * v (φ i c) ≤ 1 := by
  set p := minpoly (IntermediateField.adjoin ℚ (Set.range a)) c with hp
  have hMonic : p.Monic := minpoly.monic hc
  refine ⟨p.natDegree, ?_⟩
  have hAevalZero : ∑ k ∈ Finset.range (p.natDegree + 1), ((p.coeff k : K) * c ^ k) = 0 := by
    have h0 := minpoly.aeval (IntermediateField.adjoin ℚ (Set.range a)) c
    rw [← hp, aeval_eq_sum_range] at h0
    simpa [Algebra.smul_def] using h0
  have hEventuallyCoeff : ∀ᶠ i in U, ∀ k ∈ Finset.range (p.natDegree + 1),
      φ i (p.coeff k : K) ∈ Subfield.closure (Set.range fun t => φ i (a t)) :=
    (eventually_all_finset _).2 fun k _ => eventually_map_finset_sum h a (p.coeff k).2
  have hEventuallyPow : ∀ᶠ i in U, ∀ k ∈ Finset.range (p.natDegree + 1), φ i (c ^ k) = φ i c ^ k :=
    (eventually_all_finset _).2 fun k _ => h.pow c k
  filter_upwards [hEventuallyCoeff, hEventuallyPow, h.eventually_map_sum_mul (Finset.range (p.natDegree + 1)) (fun k => (p.coeff k : K))
    (fun k => c ^ k), h.eventually_map_zero2, h.one] with i h1 h2 h3 h4 h5
  intro F _ _ _ hF
  have hCoeffInF : ∀ k ∈ Finset.range (p.natDegree + 1), IsInBaseField F (φ i (p.coeff k : K)) :=
    fun k hk => supportedOn_subfield_closure hF (h1 k hk)
  choose! g hg using hCoeffInF
  set q : F[X] := ∑ k ∈ Finset.range (p.natDegree + 1), C (g k) * X ^ k with hq
  have hqc : q.coeff p.natDegree = g p.natDegree := by
    rw [hq, finsetSum_coeff]
    simp
  have hgn : g p.natDegree ≠ 0 := by
    intro h0
    have hLeadCoeff := hg p.natDegree (by simp)
    rw [h0, hMonic.coeff_natDegree] at hLeadCoeff
    simp only [up, map_zero, OneMemClass.coe_one, h5] at hLeadCoeff
    exact zero_ne_one hLeadCoeff
  have hqNe : q ≠ 0 := fun h0 => hgn (by rw [← hqc, h0, coeff_zero])
  have hRoot : aeval (φ i c) q = 0 := by
    have e : ∀ k ∈ Finset.range (p.natDegree + 1),
        algebraMap F Qbar (g k) * φ i c ^ k = φ i (p.coeff k : K) * φ i (c ^ k) := fun k hk => by
      rw [h2 k hk]
      exact congrArg (· * φ i c ^ k) (hg k hk)
    rw [hq, map_sum]
    simp only [map_mul, aeval_C, map_pow, aeval_X]
    rw [Finset.sum_congr rfl e, ← h3, hAevalZero, h4]
  have hDegLe : q.natDegree ≤ p.natDegree := by
    rw [hq]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans ?_
    rw [Finset.mem_range] at hk
    omega
  obtain ⟨M, hMNeZero4, hBoundLe15, hWitness⟩ := hD F (φ i c) q hqNe hRoot
  refine ⟨M, hMNeZero4, hBoundLe15.trans ?_, hWitness⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hDegLe) (Nat.cast_nonneg _)) (hpos _)

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.DenominatorClearing4

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open Filter Module Polynomial Coordinates4 DenominatorClearing4

theorem denominator_clearing : CommonDenominatorStep := by
  classical
  intro hP hS hA hD I U K _ _ _ φ κ _ a h halg A f hf
  obtain ⟨S, T, -, -, ⟨t₀, htZeroMem, ht₀⟩, hfeq⟩ := hf
  have hpos : ∀ y : Qbar, 0 ≤ ht ![y] := fun y => (hP.part.1 (Fin 1) (Fin 1) ![y] ![y] fun j => Or.inr (Or.inr ⟨j, rfl⟩)).1
  let c : S → K := fun s => (s : K) / t₀
  have hden : ∀ s : S, ∃ n : ℕ, ∀ᶠ i in U, TangentFrame.ForallNumberField fun F _ _ _ => (∀ t, IsInBaseField F (φ i (a t))) →
      ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ n * finrank ℚ F * ht ![φ i (c s)] ∧
        ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v → v M * v (φ i (c s)) ≤ 1 :=
    fun s => eventually_map_finset_prod h a (c s) (halg.isAlgebraic (c s)).isIntegral hD hpos
  choose n hn using hden
  obtain ⟨C, hC⟩ := hA I U K φ κ a h halg S c
  refine ⟨(∑ s, (n s : ℝ)) * C, ?_⟩
  filter_upwards [eventually_of_eventuallyRingHom h hfeq, eventually_all.2 hn, hC, h.eventually_ne_zero2 ht₀,
    eventually_all.2 fun s : S => h.mul (c s) t₀] with i hf' hn' hC' hBoundAt6 hmul
  intro F _ _ _ hF
  choose M hMNeZero4 hBoundLe15 hWitness using fun s => hn' s F hF
  have hle : ∀ s, ht ![φ i (c s)] ≤ C * (ht (fun t => φ i (a t)) + 1) := fun s =>
    ((hP.part.1 S (Fin 1) (fun j => φ i (c j)) ![φ i (c s)] fun j => Or.inr (Or.inr ⟨s, by simp⟩)).2).trans hC'
  refine ⟨∏ s, M s, Finset.prod_ne_zero_iff.2 fun s _ => hMNeZero4 s, ?_, ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun s _ => Nat.cast_ne_zero.2 (hMNeZero4 s)]
    calc ∑ s, Real.log (M s : ℝ)
        ≤ ∑ s, (n s : ℝ) * finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) :=
          Finset.sum_le_sum fun s _ => (hBoundLe15 s).trans
            (mul_le_mul_of_nonneg_left (hle s) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ = finrank ℚ F * ((∑ s, (n s : ℝ)) * C * (ht (fun t => φ i (a t)) + 1)) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
  · intro v hna
    have hNatCastLe : ∀ m : ℕ, v (m : Qbar) ≤ 1 := fun m =>
      hna.apply_natCast_le_one (by simp) (by simp)
    rw [hf' v]
    set τ : ValuedPoint K := ⟨Qbar, φ i, v⟩
    have hT := (hS K T T).1 τ
    have hProdPos : 0 < v ((∏ s, M s : ℕ) : Qbar) :=
      v.pos (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun s _ => hMNeZero4 s))
    have hMs : ∀ s, v ((∏ s, M s : ℕ) : Qbar) ≤ v (M s : Qbar) := fun s => by
      rw [Nat.cast_prod, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
      exact mul_le_of_le_one_right (v.nonneg _) (Finset.prod_le_one₀ (fun _ _ => v.nonneg _) fun _ _ => hNatCastLe _)
    rcases eq_or_lt_of_le hT.1 with h0 | hNumPos2
    · rw [← h0, div_zero, mul_zero]
      exact zero_le_one
    rw [← mul_div_assoc, div_le_one hNumPos2]
    have hSupLe : τ.max3 S ≤ τ.max3 T / v ((∏ s, M s : ℕ) : Qbar) := by
      refine Real.iSup_le (fun s => ?_) (div_nonneg hNumPos2.le hProdPos.le)
      rw [le_div_iff₀ hProdPos]
      have hs : φ i s = φ i (c s) * φ i t₀ := by
        rw [← hmul s]
        congr 1
        exact (div_mul_cancel₀ _ ht₀).symm
      show v (φ i s) * _ ≤ _
      rw [hs, map_mul]
      calc v (φ i (c s)) * v (φ i t₀) * v ((∏ s, M s : ℕ) : Qbar)
          = v ((∏ s, M s : ℕ) : Qbar) * v (φ i (c s)) * v (φ i t₀) := by ring
        _ ≤ v (M s : Qbar) * v (φ i (c s)) * v (φ i t₀) := by gcongr; exact hMs s
        _ ≤ 1 * v (φ i t₀) := by gcongr; exact hWitness s v hna
        _ = τ.v (τ.φ t₀) := one_mul _
        _ ≤ τ.max3 T := hT.2.2.1 t₀ htZeroMem
    calc v ((∏ s, M s : ℕ) : Qbar) * τ.max3 S ≤ v ((∏ s, M s : ℕ) : Qbar) * (τ.max3 T / v ((∏ s, M s : ℕ) : Qbar)) :=
          mul_le_mul_of_nonneg_left hSupLe hProdPos.le
      _ = τ.max3 T := mul_div_cancel₀ _ hProdPos.ne'

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
