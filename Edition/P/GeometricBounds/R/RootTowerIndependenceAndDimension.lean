/- Reading edition
Transfers polynomial relations through coordinatewise powers to preserve independence
under taking roots and combines this with a power sum bound for the tower dimension
argument.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

open MvPolynomial in
private theorem eval_aeval_scaled_X {ι : Type} (c z : ι → ℂ) (F : MvPolynomial ι ℂ) :
    eval z (aeval (fun i => C (c i) * X i) F) = eval (fun i => c i * z i) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_C, eval_X]

open MvPolynomial in
private theorem coeff_aeval_mul_X {ι : Type} [Fintype ι] (c : ι → ℂ) (F : MvPolynomial ι ℂ) (e : ι →₀ ℕ) :
    (aeval (fun i => C (c i) * X i) F).coeff e = (∏ i, c i ^ e i) * F.coeff e := by
  classical
  have hAevalMonomial : ∀ (d : ι →₀ ℕ) (a : ℂ),
      aeval (fun i => C (c i) * X i) (monomial d a) = monomial d ((∏ i, c i ^ d i) * a) := by
    intro d a
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), monomial_eq,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, algebraMap_eq, map_mul]
    ring
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  simp only [hAevalMonomial, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]

open MvPolynomial in
private theorem exists_relation_on_coordinate_powers {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 0 < m)
    {Q : MvPolynomial ι ℂ} (hQ : Q ≠ 0) : ∃ R : MvPolynomial ι ℂ, R ≠ 0 ∧
      ∀ z : ι → ℂ, MvPolynomial.eval z Q = 0 → MvPolynomial.eval (fun i => z i ^ m) R = 0 := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let : Fintype (rootsOfUnity m ℂ) := Fintype.ofFinite _
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m := Complex.isPrimitiveRoot_exp m hm.ne'
  set ω := Complex.exp (2 * Real.pi * Complex.I / m)
  let c : (ι → rootsOfUnity m ℂ) → ι → ℂ := fun g i => ((g i : ℂˣ) : ℂ)
  have hc : ∀ g h i, c (g * h) i = c g i * c h i := fun g h i => by simp [c]
  set P : MvPolynomial ι ℂ := ∏ g : ι → rootsOfUnity m ℂ, aeval (fun i => C (c g i) * X i) Q with hPEq
  have hEvalPEqProd : ∀ z, eval z P = ∏ g : ι → rootsOfUnity m ℂ, eval (fun i => c g i * z i) Q := by
    intro z
    simp only [hPEq, map_prod, eval_aeval_scaled_X]
  have hP : P ≠ 0 := by
    rw [hPEq, Finset.prod_ne_zero_iff]
    intro g _ hg
    apply hQ
    refine MvPolynomial.funext fun w => ?_
    have h0 := congrArg (eval fun i => (c g i)⁻¹ * w i) hg
    rw [eval_aeval_scaled_X, map_zero] at h0
    have hcNeZero : ∀ i, c g i ≠ 0 := fun i => Units.ne_zero _
    simpa [mul_inv_cancel_left₀ (hcNeZero _)] using h0
  have hinv : ∀ h z, eval (fun i => c h i * z i) P = eval z P := by
    intro h z
    rw [hEvalPEqProd, hEvalPEqProd]
    exact Fintype.prod_equiv (Equiv.mulRight h) _ _ fun g => by simp only [Equiv.coe_mulRight, hc, mul_assoc]
  have hdvd : ∀ e, P.coeff e ≠ 0 → ∀ i, m ∣ e i := by
    intro e he i
    have hSP : aeval (fun j => C (c (Pi.mulSingle i hω.toRootsOfUnity) j) * X j) P = P :=
      MvPolynomial.funext fun z => by rw [eval_aeval_scaled_X]; exact hinv _ z
    have h1 := congrArg (fun p : MvPolynomial ι ℂ => p.coeff e) hSP
    rw [coeff_aeval_mul_X] at h1
    have hProdSingleEq : ∏ j, c (Pi.mulSingle i hω.toRootsOfUnity) j ^ e j = ω ^ e i := by
      rw [Finset.prod_eq_single i]
      · simp [c]
      · intro j _ hj
        simp [c, Pi.mulSingle_eq_of_ne hj]
      · simp
    rw [hProdSingleEq] at h1
    have hOmegaPowEqOne : ω ^ e i = 1 := mul_right_cancel₀ he (h1.trans (one_mul _).symm)
    exact (hω.pow_eq_one_iff_dvd _).mp hOmegaPowEqOne
  let divExp : (ι →₀ ℕ) → (ι →₀ ℕ) := fun e => Finsupp.mapRange (fun k => k / m) (Nat.zero_div m) e
  have hEvalPowEq : ∀ z, eval (fun i => z i ^ m) (∑ e ∈ P.support, monomial (divExp e) (P.coeff e)) = eval z P := by
    intro z
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun e he => ?_
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]
    congr 1
    simpa [divExp] using Nat.mul_div_cancel' (hdvd e (mem_support_iff.mp he) i)
  refine ⟨∑ e ∈ P.support, monomial (divExp e) (P.coeff e), fun hR => hP (MvPolynomial.funext fun z => ?_),
    fun z hz => ?_⟩
  · rw [← hEvalPowEq, hR, map_zero, map_zero]
  · rw [hEvalPowEq, hEvalPEqProd]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simpa [c] using hz)

private theorem indep_of_pow_eq_indep {X ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ} (hm : 0 < m) (U : BranchedDomain X n)
    (f g : ι → X → ℂ) (hfg : ∀ i, ∀ x ∈ U.Ω, f i x ^ m = g i x) (hg : U.Indep g 1) : U.Indep f 1 := by
  intro Q hQ
  obtain ⟨R, hR, hRSpec⟩ := exists_relation_on_coordinate_powers hm hQ
  obtain ⟨x, hx, -, hxNeZero⟩ := hg R hR
  refine ⟨x, hx, one_ne_zero, fun hQx => hxNeZero ?_⟩
  have h' : (fun i => (f i x / (1 : X → ℂ) x) ^ m) = fun i => g i x / (1 : X → ℂ) x := by
    funext i
    simp [hfg i x hx]
  rw [← h']
  exact hRSpec _ hQx

private theorem sum_pow_le_card_pow_mul_sum_pow2 {κ : Type} [Fintype κ] {m : ℕ} (hm : 0 < m) (t : κ → ℝ)
    (ht : ∀ i, 0 ≤ t i) : (∑ i, t i) ^ m ≤ (Fintype.card κ : ℝ) ^ (m - 1) * ∑ i, t i ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa using pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => ht i) k

theorem tower_dimension_with_roots_step : TowerDimensionWithRootsStep := by
  intro ctx slopeLower slopeUpper auxExists star n d μ m E X _ U y b L hE hU hy hIndependence hL hμ hm hroots η hη
  obtain ⟨hUBase, -, hUBound, -⟩ := ctx.hData27 _ _ U hU.1
  have hExistsRoot : ∀ j, ∃ r : X → ℂ, U.IsRegularFunction r ∧ ∀ x ∈ U.Ω, r x ^ m = y x j := by
    intro j
    by_cases hj : j = 0
    · subst hj
      refine ⟨0, hUBound _ _ (hUBase 0) fun x _ => by simp, fun x _ => ?_⟩
      simp [(hy.2.1 x).2.1, hm.ne']
    · obtain ⟨r, hr, hrx⟩ := hroots j 0 hj
      exact ⟨r, hr, fun x hx => by rw [hrx x hx, (hy.2.1 x).2.1, sub_zero]⟩
  choose r hAll6 hyEq10 using hExistsRoot
  let W : Option (Fin (d + 2)) → X → ℂ := fun o => o.elim 1 r
  have hWRegular : ∀ o, U.IsRegularFunction (W o) := by
    rintro (_ | j)
    · exact hUBound _ _ (hUBase 1) fun x _ => by simp [W]
    · exact hAll6 j
  have hWIndep : U.Indep (W ∘ fun i => some (b i)) (W none) :=
    indep_of_pow_eq_indep hm U (fun i => r (b i)) (fun i x => y x (b i)) (fun i x hx => hyEq10 (b i) x hx) hIndependence
  obtain ⟨V, J, h, C, hV, hhProperty, hRegularH⟩ :=
    ctx.regularity5 (n + 1) X U (Option (Fin (d + 2))) W none (fun i => some (b i)) hU hWRegular hWIndep
  obtain ⟨hVAdmissible, hChangeMem, -, hChangeSpec⟩ := ctx.change (n + 1) X U V J hU hV
  obtain ⟨hψ, -, -, hCoverSpec4, hcover, -⟩ := auxExists (n + 1) d X U y hU.1 hy
  obtain ⟨B, B', hB, hB', hLDifference⟩ := hL
  have hLU : U.IsAdmissibleFunction L := hLDifference ▸ Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have hLMemV : V.IsAdmissibleFunction L := hLDifference ▸ Submodule.sub_mem _ (Submodule.subset_span (hChangeMem B hB))
    (Submodule.subset_span (hChangeMem B' hB'))
  have hEnergyMemU : U.IsAdmissibleFunction (energy y) := Submodule.subset_span hψ
  have hEnergyMemV : V.IsAdmissibleFunction (energy y) := Submodule.subset_span (hChangeMem _ hψ)
  have hAlphaMemV : V.IsAdmissibleFunction V.α := Submodule.subset_span (ctx.hData27 _ _ V hVAdmissible.1).2.2.2.2.2.2.1
  have hEnergySubAlpha : V.Vojta (energy y - (m : ℝ) • V.α) := by
    obtain ⟨x₀, hx₀⟩ := hV.2.1
    obtain ⟨h₀, -, hVOmegaEq, -⟩ := hV.2.2.1
    have hhOnV : V.IsRegularAlong h := (hV.2.2.2.1 h hhProperty).1
    have hsub : V.Ω ⊆ U.Ω := fun x hx => by rw [hVOmegaEq] at hx; exact hx.1
    refine ⟨1, one_pos, V.Ω.indicator fun x => h x ^ m, ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _,
      2 * |C| ^ m * (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1), fun x hx => ?_⟩, fun h0 => ?_⟩
    · refine ((hhOnV O σ hσ).pow m).congr fun ξ hξ => ?_
      simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
    · obtain ⟨-, -, hhx⟩ := hRegularH x hx
      have hxU := hsub hx
      have hSumNormSqW : exists_lattice_matrix_factorization W x = ∑ o, ‖W o x‖ ^ 2 := rfl
      have hSumNonneg20 : 0 ≤ normSq2 (V.p x) := Finset.sum_nonneg fun _ _ => by positivity
      set D := 1 + normSq2 (V.p x) with hD
      have hD0 : 0 < D := by linarith
      set N := normSq2 (y x) with hN
      have hNDef : N = ∑ j, ‖y x j‖ ^ 2 := rfl
      have hN1 : 1 ≤ N := by
        have := Finset.single_le_sum (f := fun j => ‖y x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ 1)
        simpa [← hNDef, (hy.2.1 x).2.2] using this
      have hS0 : 0 ≤ exists_lattice_matrix_factorization W x := by rw [hSumNormSqW]; exact Finset.sum_nonneg fun _ _ => by positivity
      have hNormSqPowLe : exists_lattice_matrix_factorization W x ^ m ≤ (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * (2 * N) := by
        rw [hSumNormSqW]
        refine (sum_pow_le_card_pow_mul_sum_pow2 hm (fun o => ‖W o x‖ ^ 2) fun _ => by positivity).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [Fintype.sum_option]
        have hr : ∑ j, (‖W (some j) x‖ ^ 2) ^ m = N := by
          rw [hNDef]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← pow_mul, mul_comm, pow_mul, ← norm_pow]
          exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hyEq10 j x hxU)
        have hWNonePowEqOne : (‖W none x‖ ^ 2) ^ m = 1 := by simp [W]
        rw [hr, hWNonePowEqOne]
        linarith
      have hExpDiffEq : Real.exp (energy y x - (m : ℝ) * V.α x) = N / D ^ m := by
        simp only [energy, BranchedDomain.α]
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by linarith), Real.exp_log hD0]
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      rw [hExpDiffEq, indicator_of_mem hx, norm_pow, ← pow_mul, mul_comm m 2, pow_mul, ← mul_div_assoc,
        le_div_iff₀ (pow_pos hD0 m)]
      calc (‖h x‖ ^ 2) ^ m * D ^ m = (‖h x‖ ^ 2 * D) ^ m := (mul_pow _ _ _).symm
        _ ≤ (|C| * exists_lattice_matrix_factorization W x) ^ m :=
          pow_le_pow_left₀ (by positivity) (hhx.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hS0)) m
        _ = |C| ^ m * exists_lattice_matrix_factorization W x ^ m := mul_pow _ _ _
        _ ≤ |C| ^ m * ((Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * (2 * N)) :=
          mul_le_mul_of_nonneg_left hNormSqPowLe (by positivity)
        _ = 2 * |C| ^ m * (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * N := by ring
    · have := congrFun h0 x₀
      simp [indicator_of_mem hx₀, (hRegularH x₀ hx₀).1] at this
  have hLinCombMemV : V.IsAdmissibleFunction (L - (1 / 2 : ℝ) • energy y + (μ + 1 : ℝ) • V.α) :=
    Submodule.add_mem _ (Submodule.sub_mem _ hLMemV (Submodule.smul_mem _ _ hEnergyMemV)) (Submodule.smul_mem _ _ hAlphaMemV)
  have hLinCombMemU : U.IsAdmissibleFunction (L - (1 / 2 - (μ + 1) / m : ℝ) • energy y) :=
    Submodule.sub_mem _ hLU (Submodule.smul_mem _ _ hEnergyMemU)
  have hvol : V.volume3 (L - (1 / 2 : ℝ) • energy y + (μ + 1 : ℝ) • V.α) ≤ U.volume3 (L - (1 / 2 - (μ + 1) / m : ℝ) • energy y) := by
    have hmono := (slopeLower n X V _ hVAdmissible hLinCombMemV).2.2.2.1 _ (Submodule.sub_mem _ hEnergyMemV (Submodule.smul_mem _ _ hAlphaMemV)) hEnergySubAlpha
      ((μ + 1) / m) (by positivity)
    rw [← (slopeUpper n X U V J _ hU hV hLinCombMemU).1]
    convert hmono using 2
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hStarV := star n d μ E X V y L hE hVAdmissible (hCoverSpec4 V J hV) ⟨B, B', hChangeMem B hB, hChangeMem B' hB', hLDifference⟩ hμ η hη
  filter_upwards [hStarV] with j hj
  obtain ⟨hCoverLeft, hCoverAux5⟩ := hcover (E j)
  have hCompContinuousOn : ContinuousOn (L ∘ (E j).proj y) ((E j).proj y ⁻¹' U.Ω) :=
    ((ctx.hData27 _ _ U hU.1).2.2.2.2.2.2.2.2 L hLU).1.comp hCoverLeft.continuousOn fun z hz => hz
  have hdim := ((hChangeSpec _ _ _ hCoverAux5).2.2.2.2 _ hCompContinuousOn).2.2.2
  rw [← hdim]
  refine hj.trans ?_
  gcongr

end ArithmeticCore.MilnorWood2.Normalization2
