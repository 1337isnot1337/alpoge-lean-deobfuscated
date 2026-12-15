/- Reading edition
Uses cusp bounds on filtration coefficients to establish nonnegative degrees on curves and
generic lines, then applies duality to derive coefficient effectivity.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs

noncomputable section

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec normSq2)

namespace coeff_effectivity_of_cusp_growth

variable {X : Type} {g : ℕ}

theorem coeff_weight_reindex_fin (C : X → SaturatedFiltration ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) :
    ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x =
      ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization (fun (i : Fin P.card) x => (C x).c (P.equivFin.symm i).1.1
        (P.equivFin.symm i).1.2 ^ (W / (P.equivFin.symm i).1.2)) x := by
  simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
  exact (Equiv.sum_comp P.equivFin.symm
    (fun p : P => ‖(C x).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2)).symm

theorem boundary_property_pow [TopologicalSpace X] {m : ℕ} (R : BranchedDomain X m) (hm : RegularFunctionFacts)
    (hR : R.IsFiniteCover) (f : X → ℂ) (hf : R.IsRegularFunction f) (k : ℕ) : R.IsRegularFunction fun x => f x ^ k := by
  obtain ⟨h1, h2, h3, -⟩ := hm m X R hR
  induction k with
  | zero => exact h3 _ _ (h1 1) (fun x _ => by simp)
  | succ k ih => exact h3 _ _ (h2 _ _ ih hf).2 (fun x _ => by simp [pow_succ])

theorem coeff_weight_of_regular_coeffs [TopologicalSpace X] {m : ℕ} (R : BranchedDomain X m) (hm : RegularFunctionFacts)
    (hR : R.IsFiniteCover) (C : X → SaturatedFiltration ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ)
    (hc : ∀ j (w : ℤ), R.IsRegularFunction fun x => (C x).c j w)
    (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0) : R.IsLogSumOfSquares (logHeightFunction C P W) := by
  refine ⟨P.card, fun i x => (C x).c (P.equivFin.symm i).1.1 (P.equivFin.symm i).1.2 ^
    (W / (P.equivFin.symm i).1.2), fun i => boundary_property_pow R hm hR _ (hc _ _) _, fun x hx => ?_⟩
  refine ⟨?_, by simp only [logHeightFunction]; rw [coeff_weight_reindex_fin]⟩
  rw [← coeff_weight_reindex_fin]
  obtain ⟨p, hp, hNonzero⟩ := hz x hx
  simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ hNonzero)) 2⟩

theorem log_growth_smul_sub {σ : ℂ → X} {φ χ : X → ℝ} {a b : ℝ} (t : ℝ) (hφ : HasLogGrowth σ φ a)
    (hχ : HasLogGrowth σ χ b) : HasLogGrowth σ (t • φ - χ) (t * a - b) := by
  obtain ⟨c1, h1⟩ := hφ
  obtain ⟨c2, h2⟩ := hχ
  refine ⟨|t| * c1 + c2, (h1.and h2).mono fun s hs => ?_⟩
  obtain ⟨hs1, hsBound⟩ := hs
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e : t * φ (σ s) - χ (σ s) - (t * a - b) * Real.log (‖s‖ ^ 2) =
      t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (χ (σ s) - b * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  have hScaledLogBound : |t * (φ (σ s) - a * Real.log (‖s‖ ^ 2))| ≤ |t| * c1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg t)
  obtain ⟨hLowerBound, hUpperBound⟩ := abs_le.mp hScaledLogBound
  obtain ⟨hLowerBoundTwo, hUpperBoundTwo⟩ := abs_le.mp hsBound
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem norm_pow_div_sq_le_of_weighted_bound (c s : ℂ) (hs : 0 < ‖s‖) (w W : ℕ) (hdvd : w ∣ W) (scale34 M : ℝ)
    (h : ‖c‖ * ‖s‖ ^ ((w : ℝ) * scale34) ≤ M) :
    ‖c ^ (W / w)‖ ^ 2 ≤ (max M 0) ^ (2 * (W / w)) * ‖s‖ ^ (-(2 * (W : ℝ) * scale34)) := by
  have hMulDivCancel : (w : ℝ) * ((W / w : ℕ) : ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ht : 0 < ‖s‖ ^ ((w : ℝ) * scale34) := Real.rpow_pos_of_pos hs _
  have h1 : ‖c‖ ≤ max M 0 * ‖s‖ ^ (-((w : ℝ) * scale34)) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h.trans (le_max_left _ _)
  calc ‖c ^ (W / w)‖ ^ 2 = ‖c‖ ^ (2 * (W / w)) := by rw [norm_pow, ← pow_mul, mul_comm]
    _ ≤ (max M 0 * ‖s‖ ^ (-((w : ℝ) * scale34))) ^ (2 * (W / w)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ _), ← Real.rpow_mul hs.le]
      congr 2
      push_cast
      linear_combination (-2 * scale34) * hMulDivCancel

theorem coeff_weight_log_growth_lower_bound (σ : ℂ → X) (C : X → SaturatedFiltration ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (scale34 a : ℝ)
    (hP : ∀ p ∈ P, p.2 ∣ W)
    (hNonvanishing16 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ p ∈ P, (C (σ s)).c p.1 p.2 ≠ 0)
    (hb : ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ s)).c j w‖ * ‖s‖ ^ ((w : ℝ) * scale34) ≤ M)
    (ha : HasLogGrowth σ (logHeightFunction C P W) a) : -((W : ℝ) * scale34) ≤ a := by
  choose M hM using hb
  obtain ⟨c0, hc0⟩ := ha
  have hK0 : 0 < 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ => pow_nonneg (le_max_right _ _) _)
  set K := 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) with hK
  have hCoeffBound : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ p : P,
      ‖(C (σ s)).c p.1.1 p.1.2‖ * ‖s‖ ^ ((p.1.2 : ℝ) * scale34) ≤ M p.1.1 p.1.2 :=
    Filter.eventually_all.mpr fun p => hM _ _
  have hLogEventually : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 2 * (a + W * scale34) * Real.log ‖s‖ ≤ Real.log K + c0 := by
    filter_upwards [hCoeffBound, hNonvanishing16, hc0, eventually_mem_nhdsWithin] with s hs hNonzero54 hCoeffBound53 hs0
    have hNormPos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hSupBound : ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) ≤
        K * ‖s‖ ^ (-(2 * (W : ℝ) * scale34)) := by
      simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
      calc ∑ p : P, ‖(C (σ s)).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2
          ≤ ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) * ‖s‖ ^ (-(2 * (W : ℝ) * scale34)) :=
            Finset.sum_le_sum fun p _ => norm_pow_div_sq_le_of_weighted_bound _ s hNormPos p.1.2 W (hP _ p.2) scale34 _ (hs p)
        _ ≤ K * ‖s‖ ^ (-(2 * (W : ℝ) * scale34)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith)
              (Real.rpow_nonneg hNormPos.le _)
    have hpos :
        0 < ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) := by
      obtain ⟨p, hp, hNonzero⟩ := hNonzero54
      simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ hNonzero)) 2⟩
    have hLogLe := Real.log_le_log hpos hSupBound
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos hNormPos _).ne', Real.log_rpow hNormPos] at hLogLe
    have hc := (abs_le.mp hCoeffBound53).1
    simp only [logHeightFunction] at hc
    rw [Real.log_pow] at hc
    push_cast at hc
    nlinarith
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hd : a + W * scale34 < 0 := by linarith
  have hlim : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have hEventuallyLe := hlim.eventually (eventually_le_atBot ((Real.log K + c0) / (2 * (a + W * scale34)) - 1))
  obtain ⟨s, h1, h2⟩ := (hLogEventually.and hEventuallyLe).exists
  have h3 : 2 * (a + W * scale34) * ((Real.log K + c0) / (2 * (a + W * scale34)) - 1) ≤
      2 * (a + W * scale34) * Real.log ‖s‖ := mul_le_mul_of_nonpos_left h2 (by linarith)
  have hx : 2 * (a + W * scale34) * ((Real.log K + c0) / (2 * (a + W * scale34))) = Real.log K + c0 := by
    have hNonzero : a + W * scale34 ≠ 0 := hd.ne
    field_simp
  rw [mul_sub, hx] at h3
  linarith

theorem eventually_mem_punctured_root_disc {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedRootDisc e r := by
  have h0 : (fun s : ℂ => ‖s‖ ^ e) 0 < r := by simpa [zero_pow he.ne'] using hr
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt (Iio_mem_nhds h0)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem coeff_weight_difference_degree_nonneg [TopologicalSpace X] (hL : BoxEstimates) (hE : FieldArithmeticInputs) (hX : CuspCoefficientGrowthBudget) {n W : ℕ}
    (U : BranchedDomain X (n + 1)) (C : X → SaturatedFiltration ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.IsConnectedFiniteCover) (hN : AnalyticFiltrationFamily U C G ψ) (hW : IsNonvanishingWeightedSet U C P W)
    (subCover : BranchedDomain X 1) (hFiniteCover3 : subCover.IsFiniteCover) (hsub : subCover.Ω ⊆ U.Ω)
    (hp : ∀ i, subCover.IsRegularFunction fun y => U.p y i) :
    0 ≤ subCover.degree3 (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - logHeightFunction C P W) := by
  obtain ⟨hChartSpec, hMod, -, hModelSpec⟩ := (hE.coverRestrict (n + 1) X U hU.1).2 1 X subCover id hFiniteCover3 continuousOn_id
    (fun x hx => hsub hx) hp
  have hc : ∀ j (w : ℤ), subCover.IsRegularFunction fun x => (C x).c j w := fun j w => hMod _ (hN.hData27 j w)
  have hψ : subCover.IsAdmissibleFunction ψ := hModelSpec ψ hN.pairModel_property
  have hModelHolds : AnalyticFiltrationFamily subCover C G ψ :=
    ⟨hN.pos, hN.fibre, hc, hψ, fun σ hσ => hN.model σ (hChartSpec σ hσ)⟩
  have hIndependent14 : subCover.IsLogSumOfSquares (logHeightFunction C P W) :=
    coeff_weight_of_regular_coeffs subCover hL.hData27 hFiniteCover3 C P W hc (fun x hx => hW.2.2 x (hsub hx))
  have hβ : subCover.IsAdmissibleFunction ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - logHeightFunction C P W) := by
    unfold BranchedDomain.IsAdmissibleFunction at hψ ⊢
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span hIndependent14)
  obtain ⟨k, hIndexBound, e, σ, r, hEndpoint⟩ := hL.top_and_neg_decomposition X subCover hFiniteCover3
  obtain ⟨b, v, hsum, hbv⟩ := hX g X subCover C G ψ k hIndexBound e σ r hFiniteCover3 hEndpoint hModelHolds
  obtain ⟨-, -, -, hContinuity, hProjBound, -, -⟩ := hL.restrictAux X subCover k hIndexBound e σ r hFiniteCover3 hEndpoint
  choose a ha using fun i => hContinuity (logHeightFunction C P W) i (Submodule.subset_span hIndependent14)
  have hP : ∀ p ∈ P, p.2 ∣ W := hW.2.1
  have hNegLeA : ∀ i, -((W : ℝ) * (b i + v i)) ≤ a i := by
    intro i
    obtain ⟨he, -, -, hmem⟩ := hEndpoint.2.2.1 i
    refine coeff_weight_log_growth_lower_bound (σ i) C P W (b i + v i) (a i) hP ?_ (hbv i).2.2 (ha i)
    filter_upwards [eventually_mem_punctured_root_disc he hEndpoint.1] with s hs
    exact hW.2.2 _ (hsub (hmem s hs).1)
  have hcont := ((hL.hData27 1 X subCover hFiniteCover3).2.2.2.2.2.2.2.2 _ hβ).1
  have hProjApplied := hProjBound _ (fun i => (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) hcont
    (fun i => log_growth_smul_sub _ (hbv i).2.1 (ha i))
  rw [(hL.degree X subCover hFiniteCover3).1 _ _ hProjApplied]
  have h1 : ∑ i, (-((W : ℝ) * (b i + v i))) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hNegLeA i
  have e1 : ∑ i, ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) =
      -((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * ∑ i, b i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [mul_neg]
  have e2 : ∑ i, (-((W : ℝ) * (b i + v i))) = -((W : ℝ) * ∑ i, b i) - W * ∑ i, v i := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have hCastEq : (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) = W * (1 + ((∑ i ∈ G, i : ℕ) : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hWNonneg : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hsum hWNonneg
  rw [e1, hCastEq]
  rw [e2] at h1
  nlinarith

theorem generic_line_degree_nonneg [TopologicalSpace X] (hL : BoxEstimates) (hE : FieldArithmeticInputs) (hX : CuspCoefficientGrowthBudget) {n W : ℕ}
    (U : BranchedDomain X (n + 1)) (C : X → SaturatedFiltration ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.IsConnectedFiniteCover) (hN : AnalyticFiltrationFamily U C G ψ) (hW : IsNonvanishingWeightedSet U C P W)
    (V : BranchedDomain X (n + 1)) (J : X → ℂ) (hV : U.IsLeadingScaledAuto V J) :
    0 ≤ V.genericLineDegree (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - logHeightFunction C P W) := by
  unfold BranchedDomain.genericLineDegree
  apply Real.sSup_nonneg
  intro b hb
  have hb' : ∀ᶠ L in genericFlagFilter n,
      (V.joinedRays L).degree3 ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - logHeightFunction C P W) = b := hb
  obtain ⟨hVs, -, ⟨h, -, hHeightBound, -⟩, hSubsetV, -⟩ := hV
  have hSAux := (hL.line n).2.2.2.2.2 X V hVs
  have := (hL.line n).1
  obtain ⟨L, hLUpper, hLAux, -, -, hLProperty, -⟩ := (hb'.and hSAux).exists
  rw [← hLUpper]
  have hRegularCoords : ∀ i, U.IsRegularFunction fun x => U.p x i := fun i => by
    simpa using (hL.hData27 (n + 1) X U hU.1).1 (MvPolynomial.X i)
  refine coeff_weight_difference_degree_nonneg hL hE hX U C G ψ P hU hN hW (V.joinedRays L) hLAux ?_ ?_
  · intro x hx
    have hx' : x ∈ V.Ω := hx.1
    rw [hHeightBound] at hx'
    exact hx'.1
  · intro i
    exact hLProperty _ (hSubsetV _ (hRegularCoords i))

theorem pairModel_property [TopologicalSpace X] (hL : BoxEstimates) {n W : ℕ}
    (U : BranchedDomain X (n + 1)) (C : X → SaturatedFiltration ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.IsConnectedFiniteCover) (hN : AnalyticFiltrationFamily U C G ψ) (hW : IsNonvanishingWeightedSet U C P W) :
    U.IsAdmissibleFunction ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - logHeightFunction C P W) := by
  have hIndependent14 := coeff_weight_of_regular_coeffs U hL.hData27 hU.1 C P W hN.hData27 hW.2.2
  have hψ := hN.pairModel_property
  unfold BranchedDomain.IsAdmissibleFunction at hψ ⊢
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span hIndependent14)

end coeff_effectivity_of_cusp_growth

theorem coeff_effectivity_of_cusp_growth : CoefficientEffectivityOfCuspGrowth := by
  intro hL hE hX n g W X _ U C G ψ P hU hN hW ε hε
  exact hE.dual n X U _ hU (coeff_effectivity_of_cusp_growth.pairModel_property hL U C G ψ P hU hN hW)
    (Or.inr fun V J hV => coeff_effectivity_of_cusp_growth.generic_line_degree_nonneg hL hE hX U C G ψ P hU hN hW V J hV) ε hε

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
