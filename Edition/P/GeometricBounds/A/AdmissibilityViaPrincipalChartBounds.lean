/- Reading edition
Combines weighted mass comparisons, local pointwise estimates and density of common chart
domains to construct holomorphic witnesses for admissibility under principal weight
hypotheses.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem identity_cover_degree_one (U : BranchedDomain X n) : U.IsCoveringOfDegree id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' ({x} : Set X)) :=
    ⟨fun a b => Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)⟩
  refine ⟨Subsingleton.discreteTopology, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_⟩
  refine ⟨{ toFun := fun e => (⟨e.1, trivial⟩, ⟨x, rfl⟩)
            invFun := fun p => ⟨p.1.1, trivial⟩
            left_inv := fun e => rfl
            right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
            continuous_toFun := (continuous_subtype_val.subtype_mk _).prodMk continuous_const
            continuous_invFun := (continuous_subtype_val.comp continuous_fst).subtype_mk _ }, fun e => rfl⟩

private theorem norm_sq_bound_of_dense {A S : Set X} {f : X → ℂ} {φ : X → ℝ} {D : ℝ} (hf : ContinuousOn f A)
    (hφ : ContinuousOn φ A) (hSA : S ⊆ A) (hDense13 : A ⊆ closure S)
    (h : ∀ x ∈ S, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x)) : ∀ x ∈ A, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x) := by
  intro x hx
  have h1 : ContinuousWithinAt (fun y => ‖f y‖ ^ 2) S x := ((hf x hx).norm.pow 2).mono hSA
  have h2 : ContinuousWithinAt (fun y => D * Real.exp (φ y)) S x :=
    (continuousWithinAt_const.mul (hφ x hx).rexp).mono hSA
  exact h1.closure_le (hDense13 hx) h2 h

private theorem sum_norm_sq_le_of_mem_ball {c ζ : ComplexVec n} {r : ℝ} (h : ζ ∈ ball c r) :
    normSq2 ζ ≤ n * (‖c‖ + r) ^ 2 := by
  have hζ : ‖ζ‖ ≤ ‖c‖ + r := by
    have := mem_ball_iff_norm.mp h
    calc ‖ζ‖ = ‖c + (ζ - c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c‖ + ‖ζ - c‖ := norm_add_le _ _
      _ ≤ ‖c‖ + r := by linarith
  calc normSq2 ζ = ∑ i, ‖ζ i‖ ^ 2 := rfl
    _ ≤ ∑ _i : Fin n, (‖c‖ + r) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ζ i).trans hζ) 2
    _ = n * (‖c‖ + r) ^ 2 := by simp

private theorem mem_chart_domain_of_mem_ball {U : BranchedDomain X n} {T : LocalChart3 X n} (hT : T.Adapted2 U) {x : X} (hx : x ∈ T.V.Ω)
    (hb : T.V.p x ∈ ball T.c T.r) : T.V.p x ∈ T.regularLocus := by
  refine ⟨ball_subset_ball (by linarith [hT.2.1]) hb, hT.1.1.2.1 x hx⟩

private theorem mul_le_of_cross_bounds {S G2 ratioDen ratioNum B K : ℝ} (hS : 0 ≤ S) (hIndexJ : 0 < ratioDen) (hB : 0 ≤ B)
    (hMassBound6 : G2 * ratioDen ≤ B * ratioNum) (hj : S * ratioNum ≤ K * ratioDen) : S * G2 ≤ B * K := by
  refine le_of_mul_le_mul_right ?_ hIndexJ
  calc S * G2 * ratioDen = S * (G2 * ratioDen) := by ring
    _ ≤ S * (B * ratioNum) := mul_le_mul_of_nonneg_left hMassBound6 hS
    _ = B * (S * ratioNum) := by ring
    _ ≤ B * (K * ratioDen) := mul_le_mul_of_nonneg_left hj hB
    _ = B * K * ratioDen := by ring

private theorem exp_mul_le_of_log_norm_bound {a H t : ℝ} {m : ℕ} {z : ℂ} (hz : z ≠ 0) (h : |a - Real.log (‖z‖ ^ 2)| ≤ H)
    (ht : 0 ≤ t) : t * Real.exp (m * a) ≤ Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  have hle : Real.exp (a - H) ≤ ‖z‖ ^ 2 := by
    rw [← Real.exp_log hz2]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self (a - Real.log (‖z‖ ^ 2))])
  have hExpLe : Real.exp (m * (a - H)) ≤ ‖z‖ ^ (2 * m) := by
    rw [Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hle m
  calc t * Real.exp (m * a) = t * (Real.exp (m * H) * Real.exp (m * (a - H))) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ t * (Real.exp (m * H) * ‖z‖ ^ (2 * m)) := by gcongr
    _ = Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by ring

private theorem mass_le_of_jacobian_factor (additionLawsExistIff : BoxEstimates) {U V : BranchedDomain X n} {J : X → ℂ} (hU : U.IsConnectedFiniteCover)
    (hV : U.IsLeadingScaledAuto V J) (hNullComplement : volume (U.p '' {x ∈ U.Ω | x ∉ V.Ω}) = 0) {G g : X → ℂ} {φ : X → ℝ}
    (hG : ContinuousOn G V.Ω) (hφ : ContinuousOn φ V.Ω) (hgFactor : ∀ x ∈ V.Ω, g x = G x * J x) :
    U.mass2 (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤
      V.mass2 (fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
  classical
  obtain ⟨-, -, -, hcov⟩ := additionLawsExistIff.change n X U V J hU hV
  obtain ⟨-, -, -, hCover63, -⟩ := hcov X id 1 (identity_cover_degree_one U)
  set h : X → ℝ≥0∞ := fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) with hh
  have hEq : ∀ x, h x = ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := by
    intro x
    rw [hh, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcont : ContinuousOn h (id ⁻¹' V.Ω) := by
    have : h = fun x => ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := funext hEq
    rw [this]
    exact ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hφ.neg.rexp)
  have hV' : V.mass2 h = U.mass2 (fun z => ‖J z‖ₑ ^ 2 * h z) := hCover63 h hcont
  rw [hV']
  have hae : ∀ᵐ ξ ∂(volume : Measure (ComplexVec n)), ξ ∉ U.p '' {x ∈ U.Ω | x ∉ V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 hNullComplement
  unfold BranchedDomain.mass2
  refine lintegral_mono_ae (hae.mono fun ξ hξ => ENNReal.tsum_le_tsum fun x => le_of_eq ?_)
  have hxV : (x : X) ∈ V.Ω := by
    by_contra hx
    exact hξ ⟨x, ⟨x.2.1, hx⟩, x.2.2⟩
  dsimp only
  rw [hgFactor x hxV, enorm_mul, mul_pow]
  simp only [hh]
  ring

omit [TopologicalSpace X] in
private theorem scaled_mass_le_of_weight_bounds {V : BranchedDomain X n} {r k c : ℕ} (s : Fin r → X → ℂ) (σ F : X → ℂ) (φ φ₁ α : X → ℝ)
    {A P t : ℝ} (hk : 0 < k) (hA : 0 < A) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hφ₁ : ∀ x, φ₁ x = φ x + ((c * (n + 1) : ℕ) : ℝ) * α x)
    (hs : ∀ x ∈ V.Ω, exists_lattice_matrix_factorization s x ≤ A * Real.exp (k * φ x))
    (hPolyBound21 : ∀ x ∈ V.Ω, ‖σ x‖ ^ (2 * c) * (1 + normSq2 (V.p x)) ≤ P * Real.exp (c * α x)) :
    V.mass2 (fun x => ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-φ₁ x))) ≤
      ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) *
        V.mass2 (fun x => ‖F x‖ₑ ^ 2 * V.singularPolynomialWeight s (k : ℝ)⁻¹ (n + 1) x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hNormBound : ∀ x ∈ V.Ω, ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-φ₁ x)) ≤
        ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) * (‖F x‖ₑ ^ 2 * V.singularPolynomialWeight s (k : ℝ)⁻¹ (n + 1) x) := by
    intro x hx
    have hN : 0 < 1 + normSq2 (V.p x) := by unfold normSq2; positivity
    have hL : ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) =
        ENNReal.ofReal (t * (‖σ x‖ ^ (2 * c)) ^ (n + 1) * ‖F x‖ ^ 2 * Real.exp (-φ₁ x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        mul_pow, Real.sq_sqrt ht, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL]
    have hPowLe : (‖σ x‖ ^ (2 * c)) ^ (n + 1) * (1 + normSq2 (V.p x)) ^ (n + 1) ≤
        P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) := by
      rw [← mul_pow]
      calc _ ≤ (P * Real.exp (c * α x)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (hPolyBound21 x hx) _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    set S := (‖σ x‖ ^ (2 * c)) ^ (n + 1) with hS4
    have hS : 0 ≤ S := by positivity
    by_cases hProdZero6 : t * S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x) = 0
    · rw [hProdZero6, ENNReal.ofReal_zero]; exact zero_le
    have ht' : 0 < t := by
      rcases ht.eq_or_lt with h | h
      · exact absurd (by rw [← h]; ring) hProdZero6
      · exact h
    have hP' : 0 < P := by
      rcases hP.eq_or_lt with h | h
      · exfalso; apply hProdZero6
        have : S * (1 + normSq2 (V.p x)) ^ (n + 1) ≤ 0 := by
          simpa [← h, zero_pow (Nat.succ_ne_zero n)] using hPowLe
        have hS0 : S = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (by positivity)) hS
        rw [hS0]; ring
      · exact h
    have hK : 0 < t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by
      have := Real.rpow_pos_of_pos hA (k : ℝ)⁻¹
      positivity
    have hF : F x ≠ 0 := by
      intro h; apply hProdZero6; rw [h]; simp
    unfold BranchedDomain.singularPolynomialWeight
    set q := exists_lattice_matrix_factorization s x with hqDef2
    have hSumNonneg38 : 0 ≤ q := by simp only [q, exists_lattice_matrix_factorization, normSq2]; positivity
    rcases hSumNonneg38.eq_or_lt with hq | hq
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by simpa using hk'),
        ENNReal.top_mul (by simp [ENNReal.ofReal_eq_zero, not_le]; positivity),
        ENNReal.mul_top (by simpa using hF), ENNReal.mul_top (by simpa [ENNReal.ofReal_eq_zero, not_le] using hK)]
      exact le_top
    rw [ENNReal.ofReal_rpow_of_pos hq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have hExpBound34 : Real.exp (-φ x) ≤ A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹) := by
      have h1 : q ^ (k : ℝ)⁻¹ ≤ A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
        calc q ^ (k : ℝ)⁻¹ ≤ (A * Real.exp (k * φ x)) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow hSumNonneg38 (hs x hx) (by positivity)
          _ = A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
            rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
      have hu : 0 < q ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hq _
      rw [Real.rpow_neg hSumNonneg38, ← div_eq_mul_inv, le_div_iff₀ hu]
      calc Real.exp (-φ x) * q ^ (k : ℝ)⁻¹ ≤ Real.exp (-φ x) * (A ^ (k : ℝ)⁻¹ * Real.exp (φ x)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = A ^ (k : ℝ)⁻¹ := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
    have hExpBound : S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)) ≤ P ^ (n + 1) * ((1 + normSq2 (V.p x)) ^ (n + 1))⁻¹ := by
      have hPowPos : 0 < (1 + normSq2 (V.p x)) ^ (n + 1) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ hPowPos, Real.exp_neg]
      calc S * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ * (1 + normSq2 (V.p x)) ^ (n + 1)
            = S * (1 + normSq2 (V.p x)) ^ (n + 1) * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ := by ring
        _ ≤ P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) *
              (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ :=
            mul_le_mul_of_nonneg_right hPowLe (by positivity)
        _ = P ^ (n + 1) := by field_simp
    rw [hφ₁, neg_add, Real.exp_add]
    have hA' : 0 ≤ A ^ (k : ℝ)⁻¹ := by positivity
    calc t * S * ‖F x‖ ^ 2 * (Real.exp (-φ x) * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)))
          = t * ‖F x‖ ^ 2 * (S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x))) * Real.exp (-φ x) := by ring
      _ ≤ t * ‖F x‖ ^ 2 * (P ^ (n + 1) * ((1 + normSq2 (V.p x)) ^ (n + 1))⁻¹) *
            (A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹)) := by
          gcongr
      _ = _ := by ring
  unfold BranchedDomain.mass2
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => hNormBound x x.2.1

private theorem pointwise_bound_of_principal_mass (bound : WeightedLocalPointwiseBound) {U : BranchedDomain X n} {T : LocalChart3 X n} {φ : X → ℝ}
    (hU : U.IsConnectedFiniteCover) (hT : T.Adapted2 U) (hφ : ContinuousOn φ U.Ω) (hP : T.ExistsRegularLift φ) :
    ∃ C ≥ (0 : ℝ), ∀ (g : X → ℂ) (M : ℝ≥0), U.IsRegularAlong g →
      U.mass2 (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤ M →
      ∀ x ∈ T.V.Ω, T.V.p x ∈ ball T.c T.r → T.ι (T.V.p x) = x →
        ‖g x‖ ^ 2 ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by
  obtain ⟨C, hCPos, hC⟩ := bound n X U T φ hU hT hφ hP
  have hr : 0 < T.r := hT.2.1
  refine ⟨C / T.r ^ (2 * n), by positivity, ?_⟩
  intro g M hg hCover63 x hx hb hι
  have hPolydiscBall : polydisc (T.V.p x) (fun _ => T.r) = ball (T.V.p x) T.r := by
    ext ζ
    simp only [polydisc, mem_ofPred_eq, mem_ball, dist_eq_norm, pi_norm_lt_iff hr, Pi.sub_apply]
  have hPolydiscSub : polydisc (T.V.p x) (fun _ => T.r) ⊆ ball T.c (2 * T.r) := by
    rw [hPolydiscBall]
    refine ball_subset_ball' ?_
    have := mem_ball.1 hb
    linarith
  have hTProp := hT.2.2
  have hCovers : (T.V.pull id).IsLocalSection (polydisc (T.V.p x) (fun _ => T.r) ∩ T.regularLocus) T.ι := by
    refine ⟨?_, hTProp.2.1.mono inter_subset_right, fun ξ hξ => hTProp.2.2 ξ hξ.2⟩
    rw [hPolydiscBall]
    exact isOpen_ball.inter hTProp.1
  have key := hC X id 1 g M (T.V.p x) (fun _ => T.r) T.ι (identity_cover_degree_one U) hg hCover63 (fun _ => hr)
    (mem_chart_domain_of_mem_ball hT hx hb) hPolydiscSub hCovers (fun _ _ => rfl)
  rw [hι, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at key
  have hR : 0 < T.r ^ (2 * n) := by positivity
  calc ‖g x‖ ^ 2 = ‖g x‖ ^ 2 * T.r ^ (2 * n) / T.r ^ (2 * n) := by field_simp
    _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 / T.r ^ (2 * n) := div_le_div_of_nonneg_right key hR.le
    _ = C / T.r ^ (2 * n) * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by ring

private theorem exists_holomorphic_atlas_witness (additionLawsExistIff : BoxEstimates) (point : PointwiseL2Interpolation) (common : CommonChartDomainFacts)
    (bound : WeightedLocalPointwiseBound) {d N c : ℕ} {U : BranchedDomain X n} {y : X → ComplexVec d} {κ : X → ℝ} {T : Fin N → LocalChart3 X n}
    {σ : Fin N → X → ℂ} {a : Fin N → Fin n → ℕ} (hU : U.IsConnectedFiniteCover) (hA : WeightedChartCover U y κ T σ a c) {Λ : X → ℝ}
    (hc₁ : ContinuousOn (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) U.Ω)
    (hp₁ : ∀ γ, (T γ).ExistsRegularLift (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x))
    (hc₂ : ContinuousOn (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) U.Ω) :
    ∀ (k r : ℕ) (s : Fin r → X → ℂ), 0 < k → (∀ i, s i ∈ U.boundedStepPoints ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω,
      (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.IsRegularAlong f ∧
        (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x)) ∧
        exists_lattice_matrix_factorization s x₀ ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x₀) ≤ ‖f x₀‖ ^ 2 := by
  intro k r s hk hs
  classical
  have hon : ∀ γ, (T γ).Adapted2 U := hA.covers.1
  have hOn : ∀ γ, U.IsLeadingScaledAuto (T γ).V (T γ).J := fun γ => (hon γ).1
  have hVU : ∀ γ, (T γ).V.Ω ⊆ U.Ω := fun γ x hx => by
    obtain ⟨h, -, hhEq, -⟩ := (hOn γ).2.2.1
    rw [hhEq] at hx
    exact hx.1
  obtain ⟨hNullComplement, -, hCommon4⟩ := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU hOn
  have hDenseOverlap : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := hCommon4 X id 1 (identity_cover_degree_one U)
  obtain ⟨pointConst, hPointEstimate⟩ := point n
  choose sectionConst hCs using fun i => (hs i).2.2
  choose edgeConst hEdgeBound using hA.admissible6
  choose hyperCoeff hHyperSpec using fun γ => hA.hTransport17 γ
  choose jacFactor hJacobian5 using hA.jacobian
  choose localConst hLocalConstNonneg hLocalBound38 using fun γ => pointwise_bound_of_principal_mass bound hU (hon γ) hc₁ (hp₁ γ)
  set A : ℝ := ∑ i, |sectionConst i| with hADef
  have hANonneg : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  set M₀ : ℝ := ∑ γ, |pointConst| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |edgeConst γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹
    with hSimplify4
  have hM0Nonneg : 0 ≤ M₀ := Finset.sum_nonneg fun γ _ => by positivity
  set D : ℝ := ∑ γ, ∑ γ', localConst γ' * M₀ * |jacFactor γ γ'| with hDDef
  have hD : 0 ≤ D := Finset.sum_nonneg fun γ _ => Finset.sum_nonneg fun γ' _ =>
    mul_nonneg (mul_nonneg (hLocalConstNonneg γ') hM0Nonneg) (abs_nonneg _)
  set H : ℝ := ∑ γ, |hyperCoeff γ| with hHDef
  set K : ℝ := Real.exp (((c * (n + 2) : ℕ) : ℝ) * H) with hKEq
  refine ⟨K * D, fun x₀ hx₀ hx0Cond => ?_⟩
  have hSumNonneg38 : 0 ≤ exists_lattice_matrix_factorization s x₀ := show 0 ≤ ∑ i, ‖s i x₀‖ ^ 2 from Finset.sum_nonneg fun i _ => by positivity
  rcases hSumNonneg38.eq_or_lt with hq | hq
  · refine ⟨0, fun O τ _ => by simp [Function.comp_def], fun x _ => ?_, ?_⟩
    · simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [← hq, Real.zero_rpow (by positivity)]
      simp

  obtain ⟨γ, hGammaMem, hGammaCover⟩ := hA.covers.2 x₀ hx₀ hx0Cond
  have hx0In : x₀ ∈ (T γ).V.Ω := hx0Cond γ
  have hChartValid : (T γ).V.IsFiniteCover := (hOn γ).1
  obtain ⟨-, -, -, hcov⟩ := additionLawsExistIff.change n X U (T γ).V (T γ).J hU (hOn γ)
  obtain ⟨-, hHolTransfer, -, -, hCovProp⟩ := hcov X id 1 (identity_cover_degree_one U)
  have hHolRestrict : ∀ f, U.IsRegularAlong f → (T γ).V.IsRegularAlong f := fun f hf => hHolTransfer f hf
  obtain ⟨F, hF, hFBound, -, hFSpec⟩ := hPointEstimate X (T γ).V (Fin r) s (k : ℝ)⁻¹ hChartValid
    (fun i => hHolRestrict _ (hs i).1) (by positivity) x₀ hx0In hq
  set t : ℝ := exists_lattice_matrix_factorization s x₀ ^ (k : ℝ)⁻¹ with htDef2
  have ht : 0 ≤ t := by positivity
  set G : X → ℂ := fun x => ((Real.sqrt t : ℝ) : ℂ) * σ γ x ^ (c * (n + 1)) * F x with hFDef8
  have hSigmaHol : (T γ).V.IsRegularAlong (σ γ) := hHolRestrict _ (hA.hSections9 γ)
  have hGHol : (T γ).V.IsRegularAlong G := fun O τ hτ =>
    ((differentiableOn_const _).mul ((hSigmaHol O τ hτ).pow _)).mul (hF.1 O τ hτ)
  have hSumLe : ∀ x ∈ (T γ).V.Ω, exists_lattice_matrix_factorization s x ≤ A * Real.exp (k * Λ x) := by
    intro x hx
    show ∑ i, ‖s i x‖ ^ 2 ≤ _
    rw [hADef, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (hCs i x (hVU γ hx)).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hpV : ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + normSq2 ((T γ).V.p x)) ≤ |edgeConst γ| * Real.exp (c * U.α x) :=
    fun x hx => (hEdgeBound γ x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have hIntBound : (T γ).V.mass2 (fun x => ‖G x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤ ENNReal.ofReal M₀ := by
    have hAPos : 0 < A := lt_of_le_of_ne hANonneg fun h0 => by
      have := hSumLe x₀ hx0In
      rw [← h0, zero_mul] at this
      linarith
    refine (scaled_mass_le_of_weight_bounds s (σ γ) F (Λ) _ U.α hk hAPos (abs_nonneg _) ht (fun x => rfl) hSumLe hpV).trans ?_
    refine (mul_le_mul' le_rfl hFSpec).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hNormLe : 1 + normSq2 ((T γ).V.p x₀) ≤ 1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2 := by
      have := sum_norm_sq_le_of_mem_ball hGammaMem
      linarith
    have htEq : t * exists_lattice_matrix_factorization s x₀ ^ (-(k : ℝ)⁻¹) = 1 := by
      rw [htDef2, Real.rpow_neg hSumNonneg38, mul_inv_cancel₀ (Real.rpow_pos_of_pos hq _).ne']
    calc t * |edgeConst γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ * (pointConst * (1 + normSq2 ((T γ).V.p x₀)) ^ n * exists_lattice_matrix_factorization s x₀ ^ (-(k : ℝ)⁻¹))
        = (t * exists_lattice_matrix_factorization s x₀ ^ (-(k : ℝ)⁻¹)) * (pointConst * (1 + normSq2 ((T γ).V.p x₀)) ^ n * |edgeConst γ| ^ (n + 1) *
          A ^ (k : ℝ)⁻¹) := by ring
      _ ≤ 1 * (|pointConst| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |edgeConst γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) := by
          rw [htEq, one_mul, one_mul]
          have hNormSqNonneg : 0 ≤ normSq2 ((T γ).V.p x₀) := show 0 ≤ ∑ i, ‖(T γ).V.p x₀ i‖ ^ 2 from
            Finset.sum_nonneg fun i _ => by positivity
          have h1 : pointConst * (1 + normSq2 ((T γ).V.p x₀)) ^ n ≤ |pointConst| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n :=
            mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by linarith) hNormLe n) (by positivity) (abs_nonneg _)
          have h2 : 0 ≤ |edgeConst γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by positivity
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 h2
      _ ≤ M₀ := by
          rw [one_mul, hSimplify4]
          exact Finset.single_le_sum (f := fun γ => |pointConst| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n *
            |edgeConst γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) (fun γ _ => by positivity) (Finset.mem_univ γ)

  have hGCont : ContinuousOn G (T γ).V.Ω := (additionLawsExistIff.hAddition3 n X (T γ).V hChartValid).2.2.2.2.2.1 G hGHol
  have hSigmaCont : ContinuousOn (σ γ) (T γ).V.Ω := (additionLawsExistIff.hAddition3 n X (T γ).V hChartValid).2.2.2.2.2.1 _ hSigmaHol
  have hGMem : G ∈ (T γ).V.bergmanSpaceWithPotential (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) :=
    ⟨hGHol, fun x hx => by simp [hFDef8, hF.2.1 x hx], lt_of_le_of_lt hIntBound ENNReal.ofReal_lt_top⟩
  obtain ⟨hadj, -, -, -⟩ := hCovProp _ hc₁
  obtain ⟨g, hg, hgFactor⟩ := hadj G hGMem
  have hgIntBound : U.mass2 (fun x => ‖g x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤
      ((Real.toNNReal M₀ : ℝ≥0) : ℝ≥0∞) := by
    refine le_trans (mass_le_of_jacobian_factor additionLawsExistIff hU (hOn γ) ?_ hGCont (hc₁.mono (hVU γ)) hgFactor) hIntBound
    refine measure_mono_null (image_mono ?_) hNullComplement
    exact fun x hx => ⟨hx.1, γ, hx.2⟩
  set f₁ : X → ℂ := fun x => σ γ x ^ c * G x with hGDef7
  have hf1Hol : (T γ).V.IsRegularAlong f₁ := fun O τ hτ => ((hSigmaHol O τ hτ).pow _).mul (hGHol O τ hτ)
  have hf1Cont : ContinuousOn f₁ (T γ).V.Ω := (hSigmaCont.pow c).mul hGCont
  have hCommon : ∀ x ∈ {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω},
      ‖f₁ x‖ ^ 2 ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
    rintro x ⟨hxU, hxAll⟩
    obtain ⟨γ', hxb, hCoverAlt⟩ := hA.covers.2 x hxU hxAll
    have hMassBound6 := hLocalBound38 γ' g (Real.toNNReal M₀) hg.1 hgIntBound x (hxAll γ') hxb hCoverAlt
    rw [Real.coe_toNNReal _ hM0Nonneg] at hMassBound6
    have hj := hJacobian5 γ γ' _ (mem_chart_domain_of_mem_ball (hon γ') (hxAll γ') hxb) x (hxAll γ) hCoverAlt.symm
    have hIndexJ : 0 < ‖(T γ).J x‖ ^ 2 := by
      have := (hOn γ).2.2.2.2.2.1 x (hxAll γ)
      positivity
    have hgx : g x = G x * (T γ).J x := hgFactor x (hxAll γ)
    have key := mul_le_of_cross_bounds (S := ‖σ γ x‖ ^ (2 * c)) (G2 := ‖G x‖ ^ 2) (by positivity) hIndexJ
      (mul_nonneg (mul_nonneg (hLocalConstNonneg γ') hM0Nonneg) (Real.exp_pos _).le)
      (by rw [hgx, norm_mul, mul_pow] at hMassBound6; exact hMassBound6) hj
    have hNormSqEq2 : ‖f₁ x‖ ^ 2 = ‖σ γ x‖ ^ (2 * c) * ‖G x‖ ^ 2 := by
      rw [hGDef7, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    have hDBound : localConst γ' * M₀ * |jacFactor γ γ'| ≤ D := by
      rw [hDDef]
      refine le_trans ?_ (Finset.single_le_sum (f := fun γ => ∑ γ', localConst γ' * M₀ * |jacFactor γ γ'|)
        (fun γ _ => Finset.sum_nonneg fun γ' _ => mul_nonneg (mul_nonneg (hLocalConstNonneg γ') hM0Nonneg) (abs_nonneg _))
        (Finset.mem_univ γ))
      exact Finset.single_le_sum (f := fun γ' => localConst γ' * M₀ * |jacFactor γ γ'|)
        (fun γ' _ => mul_nonneg (mul_nonneg (hLocalConstNonneg γ') hM0Nonneg) (abs_nonneg _)) (Finset.mem_univ γ')
    have hExpBound34 : Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) * Real.exp (c * U.α x) =
        Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hNormSqEq2]
    refine key.trans ?_
    calc localConst γ' * M₀ * Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          (jacFactor γ γ' * Real.exp (c * U.α x))
        = (localConst γ' * M₀ * jacFactor γ γ') * (Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          Real.exp (c * U.α x)) := by ring
      _ ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
          rw [hExpBound34]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hDBound) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hLocalConstNonneg γ') hM0Nonneg)

  have hExt := norm_sq_bound_of_dense hf1Cont (hc₂.mono (hVU γ)) (fun x hx => hx.2 γ) ((hVU γ).trans hDenseOverlap) hCommon
  have hf1Mem : f₁ ∈ (T γ).V.boundedStepPoints (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) :=
    ⟨hf1Hol, fun x hx => by simp [hGDef7, hFDef8, hF.2.1 x hx], D, hExt⟩
  obtain ⟨-, hbdd, -, -⟩ := hCovProp _ hc₂
  obtain ⟨fU, hfU, hfUBound⟩ := hbdd f₁ hf1Mem
  have hfUCont : ContinuousOn fU U.Ω := (additionLawsExistIff.hAddition3 n X U hU.1).2.2.2.2.2.1 fU hfU.1
  have hExtU := norm_sq_bound_of_dense hfUCont hc₂ (fun x hx => hx.1) hDenseOverlap fun x hx => by
    rw [hfUBound (hx.2 γ)]
    exact hCommon x hx
  have hK : 0 ≤ K := (Real.exp_pos _).le
  refine ⟨fun x => ((Real.sqrt K : ℝ) : ℂ) * fU x, fun O τ hτ => (differentiableOn_const _).mul (hfU.1 O τ hτ),
    fun x hx => ?_, ?_⟩
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hExtU x hx) hK
  · have hLocal := mem_chart_domain_of_mem_ball (hon γ) hx0In hGammaMem
    obtain ⟨hAlphaSpec, hH⟩ := hHyperSpec γ _ hLocal
    simp only [Function.comp_apply, hGammaCover] at hAlphaSpec hH
    have hAlphaNearLogNorm : |U.α x₀ - Real.log (‖σ γ x₀‖ ^ 2)| ≤ H := hH.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun γ => |hyperCoeff γ|) (fun γ _ => abs_nonneg _) (Finset.mem_univ γ)))
    have hNormSqEq : ‖fU x₀‖ ^ 2 = t * ‖σ γ x₀‖ ^ (2 * (c * (n + 2))) := by
      rw [hfUBound hx0In, hGDef7, hFDef8]
      simp only [hFBound, mul_one, norm_mul, norm_pow, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]
      ring
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, hNormSqEq]
    exact exp_mul_le_of_log_norm_bound hAlphaSpec hAlphaNearLogNorm ht

theorem admissibility_from_principal_facts : AdmissibilityFromPrincipalFacts := by
  intro h principal n d N c X _ U y κ T σ a hU hy hA Λ hΛ hP
  have additionLawsExistIff := h.additionLawsExistIff
  have mod := additionLawsExistIff.hData27 n X U hU.1
  have hα : U.IsLogSumOfSquares U.α := mod.2.2.2.2.2.2.1
  have hWeightShift : ∀ m : ℕ, U.IsAdmissibleFunction (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m
    have : (fun x => Λ x + (m : ℝ) * U.α x) = Λ + (m : ℝ) • U.α := by
      funext x
      simp [smul_eq_mul]
    rw [this]
    exact add_mem hΛ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
  have hcont : ∀ m : ℕ, ContinuousOn (fun x => Λ x + (m : ℝ) * U.α x) U.Ω :=
    fun m => (mod.2.2.2.2.2.2.2.2 _ (hWeightShift m)).1
  have hPα : ∀ γ, (T γ).ExistsRegularLift U.α := by
    intro γ
    obtain ⟨hch, -, hCovers⟩ := hA.covers.1 γ
    refine ⟨σ γ ∘ (T γ).ι, ?_, hA.hTransport17 γ⟩
    exact ((additionLawsExistIff.change n X U (T γ).V (T γ).J hU hch).2.2.2 X id 1 (identity_cover_degree_one U)).2.1 _ (hA.hSections9 γ) _ _ hCovers
  have hTWeightShift : ∀ (m : ℕ) γ, (T γ).ExistsRegularLift (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m γ
    have := ((principal n X U Λ U.α).2.1 (T γ) (m : ℤ)).2 (hP γ) (hPα γ)
    convert this using 2 with x
  intro k r s hk hs
  obtain ⟨C, hC⟩ := exists_holomorphic_atlas_witness additionLawsExistIff h.point h.common h.hAddition3 hU hA (hcont _) (hTWeightShift _ ·)
    (hcont _) k r s hk hs
  refine ⟨C, fun x₀ hx₀ => ?_⟩
  have hon : ∀ γ, (T γ).Adapted2 U := hA.covers.1
  obtain ⟨-, -, hCommon4⟩ := h.common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hon γ).1
  have hDenseOverlap : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := hCommon4 X id 1 (identity_cover_degree_one U)
  have hSectionsCont : ∀ i, ContinuousOn (s i) U.Ω := fun i => (additionLawsExistIff.hAddition3 n X U hU.1).2.2.2.2.2.1 _ (hs i).1
  have hAlphaCont : ContinuousOn U.α U.Ω := (mod.2.2.2.2.2.2.2.2 _ (Submodule.subset_span hα)).1
  have hsq : ContinuousOn (exists_lattice_matrix_factorization s) U.Ω := by
    show ContinuousOn (fun x => ∑ i, ‖s i x‖ ^ 2) U.Ω
    exact continuousOn_finsetSum _ fun i _ => ((hSectionsCont i).norm.pow 2)
  have hG : ContinuousOn (fun x => exists_lattice_matrix_factorization s x ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x)) U.Ω :=
    (hsq.rpow_const fun _ _ => Or.inr (by positivity)).mul (continuousOn_const.mul hAlphaCont).rexp
  exact h.limit n X U _ _ _ C hU.1 (hWeightShift _) hG (fun x hx => hx.1) (fun x hx => hC x hx.1 hx.2) x₀
    ⟨hx₀, hDenseOverlap hx₀⟩

end ArithmeticCore.MilnorWood2.Cone
