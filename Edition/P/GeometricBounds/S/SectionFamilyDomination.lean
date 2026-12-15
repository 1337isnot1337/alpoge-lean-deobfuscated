/- Reading edition
Establishes polynomial uniqueness from vanishing on a complex ball and uses the cover
estimates to derive the section family domination statement.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

private theorem eq_zero_of_eval_zero_on_ball {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) (basePoint28 : ComplexVec n) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ ζ ∈ ball basePoint28 ε, MvPolynomial.eval ζ Q = 0) : Q = 0 := by
  set N := Q.totalDegree + 1 with hNSpec
  have hN : (0 : ℝ) < N := by positivity
  set δ : ℝ := ε / (2 * N) with hDeltaDef
  have hδ : 0 < δ := by positivity
  have hNDelta : (N : ℝ) * δ = ε / 2 := by rw [hDeltaDef]; field_simp
  have hDeltaNeZero : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q
    (fun i => (Finset.range N).image fun k : ℕ => basePoint28 i + (k : ℂ) * (δ : ℂ)) (fun i => ?_) (fun x hx => h x ?_)
  · rw [Finset.card_image_of_injective, Finset.card_range]
    · exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree Q i)
    · intro k l hSumEq
      have hMulEq : (k : ℂ) * δ = l * δ := add_left_cancel hSumEq
      exact_mod_cast mul_right_cancel₀ hDeltaNeZero hMulEq
  · rw [mem_ball, dist_eq_norm]
    refine (pi_norm_lt_iff hε).2 fun i => ?_
    obtain ⟨k, hk, hxk⟩ := Finset.mem_image.1 (hx i)
    rw [Pi.sub_apply, ← hxk, add_sub_cancel_left, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hk).le
    nlinarith

theorem section_family_domination_step : SectionFamilyDominationStep := by
  intro hl n r X _ U φ W hU hφ hW hWAux
  have hS := hU.1
  have hChart := hl.hAddition3 n X U hS
  have hRegOfBound := hl.hData27 n X U hS
  have hWRegular : ∀ i, U.IsRegularFunction (W i) := fun i => ((hl.chartAux n X U hS).2 φ hφ).2.2.1 (W i) (Or.inr (hW i))
  have hNormSqNonneg : ∀ {m : ℕ} (v : ComplexVec m), 0 ≤ normSq2 v := fun v => Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨i₀, x₀, hx₀⟩ : ∃ i₀ x₀, W i₀ x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hWAux (funext fun i => funext fun x => hcon i x)
  have hx0Mem : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ ((hW i₀).2.1 x₀ hx)
  let q : X → Fin (n + 1) → ℂ := fun x => Fin.cons 1 (U.p x)
  let W' : Fin r × Fin (n + 1) → X → ℂ := fun k x => W k.1 x * q x k.2
  have hq : ∀ j, U.IsRegularFunction fun x => q x j := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hRegOfBound.2.2.1 _ _ (hRegOfBound.1 (MvPolynomial.C 1)) (fun x _ => by simp [q])
    · exact hRegOfBound.2.2.1 _ _ (hRegOfBound.1 (MvPolynomial.X j)) (fun x _ => by simp [q])
  have hWPrimeProp : ∀ k, U.IsRegularFunction (W' k) := fun k => (hRegOfBound.2.1 _ _ (hWRegular k.1) (hq k.2)).2
  have hWPrimeEq : ∀ x, exists_lattice_matrix_factorization W' x = exists_lattice_matrix_factorization W x * (1 + normSq2 (U.p x)) := by
    intro x
    simp only [MilnorWood2.exists_lattice_matrix_factorization, normSq2, W', q, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum,
      Finset.sum_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow]
  have hind : U.Indep (W' ∘ fun j : Fin n => (i₀, j.succ)) (W' (i₀, 0)) := by
    intro Q hQ
    by_contra hcon
    push Not at hcon
    obtain ⟨O, σ, hσ, hXInO, hSigmaEq, hdiff⟩ := (hChart.2.2.2.2.1 (W i₀)).1 (hW i₀).1 x₀ hx0Mem
    have hONhds : O ∈ 𝓝 (U.p x₀) := hσ.1.mem_nhds hXInO
    have hcont : ContinuousAt (W i₀ ∘ σ) (U.p x₀) := hdiff.continuousOn.continuousAt hONhds
    have hEventuallyMemO : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O := hONhds
    have hEventually : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O ∧ W i₀ (σ ζ) ≠ 0 :=
      hEventuallyMemO.and (hcont.eventually_ne (by simpa [hSigmaEq] using hx₀))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hEventually
    apply hQ
    refine eq_zero_of_eval_zero_on_ball Q (U.p x₀) hε fun ζ hζ => ?_
    obtain ⟨hZetaMem, hBallBound2⟩ := hball ζ hζ
    have hConBound := hcon (σ ζ) (hσ.2.2 ζ hZetaMem).1 (by simpa [W', q] using hBallBound2)
    convert hConBound using 2
    congr 1
    funext j
    simp [W', q, (hσ.2.2 ζ hZetaMem).2, hBallBound2]
  obtain ⟨V, J, h, C, hV, hh, hbound⟩ :=
    hl.regularity5 n X U (Fin r × Fin (n + 1)) W' (i₀, 0) (fun j => (i₀, j.succ)) hU hWPrimeProp hind
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨g, _, hgProp, _⟩ := hV.2.2.1
    intro x hx
    rw [hgProp] at hx
    exact hx.1
  choose bound35 hBoundSpec9 using fun i => (hW i).2.2
  have hBoundExp : ∀ x ∈ U.Ω, exists_lattice_matrix_factorization W x ≤ (∑ i, bound35 i) * Real.exp (φ x) := by
    intro x hx
    rw [Finset.sum_mul]
    show ∑ i, ‖W i x‖ ^ 2 ≤ _
    exact Finset.sum_le_sum fun i _ => hBoundSpec9 i x hx
  refine ⟨V, h, C, ⟨⟨J, hV⟩, V.Ω.indicator h, ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx h,
    C * ∑ i, bound35 i, fun x hx => ?_⟩, ?_⟩, hh, fun x hx => ⟨(hbound x hx).1, hWPrimeEq x ▸ (hbound x hx).2.1⟩⟩
  · refine ((hV.2.2.2.1 h hh).1 O σ hσ).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · rw [indicator_of_mem hx]
    obtain ⟨hhx, -, hNormBound⟩ := hbound x hx
    rw [hWPrimeEq x] at hNormBound
    have hu : 0 < 1 + normSq2 (U.p x) := by linarith [hNormSqNonneg (U.p x)]
    have ha : 0 < 1 + normSq2 (V.p x) := by linarith [hNormSqNonneg (V.p x)]
    have hFactorNonneg : 0 ≤ exists_lattice_matrix_factorization W x := hNormSqNonneg _
    have hlhs : 0 < ‖h x‖ ^ 2 * (1 + normSq2 (V.p x)) := by positivity
    have hC : 0 ≤ C := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc.le (mul_nonneg hFactorNonneg hu.le)
      linarith
    have key : ‖h x‖ ^ 2 * (1 + normSq2 (V.p x)) ≤ C * (∑ i, bound35 i) * (Real.exp (φ x) * (1 + normSq2 (U.p x))) := by
      calc ‖h x‖ ^ 2 * (1 + normSq2 (V.p x)) ≤ C * (exists_lattice_matrix_factorization W x * (1 + normSq2 (U.p x))) := hNormBound
        _ ≤ C * ((∑ i, bound35 i) * Real.exp (φ x) * (1 + normSq2 (U.p x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hBoundExp x (hVU hx)) hu.le) hC
        _ = _ := by ring
    have hExpEq : Real.exp ((φ + U.α - V.α) x) = Real.exp (φ x) * (1 + normSq2 (U.p x)) / (1 + normSq2 (V.p x)) := by
      simp only [Pi.add_apply, Pi.sub_apply, BranchedDomain.α, Real.exp_sub, Real.exp_add, Real.exp_log hu, Real.exp_log ha]
    rw [hExpEq, mul_div_assoc', le_div_iff₀ ha]
    exact key
  · obtain ⟨x, hx⟩ := hV.2.1
    intro heq
    have hx0 := congrFun heq x
    rw [indicator_of_mem hx] at hx0
    exact (hbound x hx).1 hx0

end ArithmeticCore.MilnorWood2.Normalization2
