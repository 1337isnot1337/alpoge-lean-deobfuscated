/- Reading edition
Combines a comparison inequality, a height estimate and bounded error terms to derive the
local derivative estimate from its auxiliary hypothesis.
-/

module
public import P.Consequences.L.LocalBoundsForFrameExpansions
public import P.Consequences.R.RationalFrameCoordinatesAndHeights
public import P.Consequences.C.ComparisonOfPlaceLogJacobianSums
public import P.Consequences.L.LogJacobianTuplesAndHeightControl

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial IsDedekindDomain ArithmeticCore.V LocalDerivativeReduction LogJacobianHeightBound2

private theorem one_le_selection_index {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : importedLogForms ρ) (R : ℕ) : 1 ≤ chartCoeffBound ω R := by
  unfold chartCoeffBound
  have : (0 : ℝ) ≤ 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1),
      (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2 := by positivity
  linarith

private theorem height_bound_of_partition_estimate {totalError baseError2 X Y Z quarterMin hP hξ C₁ C₀ ε L : ℝ} (hcmp : totalError ≤ baseError2 + X + Y + Z)
    (hBaseError : baseError2 ≤ ε * hP + C₁ * (1 + L)) (hZLe10 : Z ≤ quarterMin) (hH : hP ≤ hξ + C₀) (hε : 0 < ε) (hL : 1 ≤ 1 + L) :
    totalError ≤ ε * hξ + 1 * quarterMin + (|C₁| + ε * |C₀| + |X| + |Y|) * (1 + L) := by
  have gen : ∀ x : ℝ, x ≤ |x| * (1 + L) := fun x =>
    (le_abs_self x).trans (le_mul_of_one_le_right (abs_nonneg x) hL)
  have e1 : C₁ * (1 + L) ≤ |C₁| * (1 + L) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : ε * C₀ ≤ ε * |C₀| * (1 + L) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (gen _) hε.le
  have hGenX := gen X
  have hGenY := gen Y
  have hMulH := mul_le_mul_of_nonneg_left hH hε.le
  rw [mul_add] at hMulH
  rw [add_mul, add_mul, add_mul]
  linarith

set_option maxHeartbeats 1000000 in
theorem derive_local_derivative_estimate : LocalDerivativeReduction := by
  intro hHyp k _ _ r ι ρ hρ ω K _ _ o ξ Φ B _ u i hu
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := Fintype.ofFinite B
  obtain ⟨lam, hLam⟩ := exists_dual_derivations Φ.e Φ.independent
  have hXiOne : ξ o = 1 := Φ.inChart.2.1
  have hLambdaEmpty : ω.Λ o = ∅ := Φ.inChart.1
  set P := rationalFramePair ξ o hXiOne Φ.adjoin Φ.D with hP
  have hPJ : ∀ y : Fin Φ.n → K, P.logJacobian2 y = logJacobian3 Φ y := fun y =>
    rational_frame_log_jacobian_eq_det ξ o hXiOne Φ.adjoin Φ.D y
  have hu0 : ∀ β, u β ≠ 0 := fun β h => hu β (by rw [h, map_zero])
  set U : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) =>
    shiftedChartRatio ξ p.1 p.2.1 p.2.2) ∪ Finset.univ.image u with hU
  have hLabelMemU : ∀ b β l, shiftedChartRatio ξ b β l ∈ U := fun b β l => by
    rw [hU]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩)
  have huMemU : ∀ β, u β ∈ U := fun β => by
    rw [hU]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ β))
  have hValuesMem2 : ∀ b β (x : K), x ∈ U → ∀ t : Fin (r + 2), augmentedChartCoords ξ b β x t ∈ U := by
    intro b β x hx t
    refine Fin.cases ?_ (fun l => ?_) t
    · simpa [augmentedChartCoords] using hx
    · simpa [augmentedChartCoords] using hLabelMemU b β l
  haveI : Fintype (Frames2 P U) := LogJacobianHeightBound2.instFintypeFrames2 P U
  set uF : Frames2 P U → Fin P.n → P.K := fun f m => ((f.1 m).1 : K) with huF
  have hEvalAux11 : ∀ y : Fin Φ.n → K, (∀ m, y m ∈ U) → logJacobian3 Φ y ≠ 0 →
      ∃ f : Frames2 P U, ∀ m, ((f.1 m).1 : K) = y m := fun y hy hIndexJ => by
    have hJ' : P.logJacobian2 y ≠ 0 := by rw [hPJ]; exact hIndexJ
    exact ⟨⟨fun m => ⟨y m, hy m⟩, ne_zero_of_logJacobian_ne_zero P hJ', hJ'⟩, fun _ => rfl⟩
  set labelAtO : Fin (r + 1) → (Fin (r + 1) → Bool) → K := fun b β => shiftedChartRatio ξ b β o with hLocU
  set shiftIdx : B → Fin Φ.n → Fin (Φ.n + 1) := fun β m => if m = i β then 0 else m.succ with hJSpec12
  have hExpansionOne : HasLogJacobianExpansion Φ lam 1 labelAtO Fin.succ := fun b β hb hβ =>
    one_eq_sum_log_jacobians hρ Φ lam hLam hb β hβ (shiftedChartRatio ξ b β o)
  have hExpansionLogDeriv : ∀ β, HasLogJacobianExpansion Φ lam (Φ.D (i β) (u β) / u β) (fun _ _ => u β) (shiftIdx β) :=
    fun β b β' hb hβ' => log_derivative_eq_sum_mul_log_jacobian hρ Φ lam hLam hb β' hβ' (u β) (i β)
  set imageSet : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      logJacobian3 Φ fun m => augmentedChartCoords ξ p.1 p.2.1 (labelAtO p.1 p.2.1) (p.2.2 m)) ∪
    Finset.univ.image (fun p : B × Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      logJacobian3 Φ fun m => augmentedChartCoords ξ p.2.1 p.2.2.1 (u p.1) (p.2.2.2 m)) with hEvalSetEq
  set G₂ : Finset K := frameSpecialisationSet ω lam ξ ∪ U ∪ U.image (·⁻¹) ∪ imageSet ∪
    Finset.univ.image (fun β => Φ.D (i β) (u β) / u β) with hG₂
  obtain ⟨R, hR, hRBound⟩ := exists_uniform_coefficient_bound (frameCoefficients2 ω lam)
  obtain ⟨G₀, C₀, hC₀⟩ := exists_extended_coords_height_bound ξ o hXiOne Φ.adjoin Φ.D
  set pPowerRootField : ℝ := (((r : ℝ) + 2) * chartCoeffBound ω R) ^ Φ.n with hSelectionBoundEq
  have hSelectionBoundGeOne : 1 ≤ pPowerRootField := by
    have h1 : 1 ≤ chartCoeffBound ω R := one_le_selection_index ω R
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by have := (r.cast_nonneg : (0 : ℝ) ≤ r); linarith) h1)
  refine ⟨1, fun ε hε => ?_⟩
  obtain ⟨G₁, hG₁⟩ := hHyp P (Frames2 P U) uF (fun f m => f.2.1 m) (fun f => f.2.2) ε hε
  refine ⟨G₁ ∪ G₀ ∪ G₂, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hG₁ d trivial
  refine ⟨|C₁| + ε * |C₀ d| + |d * Real.log pPowerRootField| + |2 * Φ.n * (d * Real.log R)|, ?_⟩
  intro F _ _ hd z hzCond hzMem t ⟨a, b, ht⟩
  subst ht hd
  have hA₁ : ∀ g ∈ G₁, g ∈ z.A := fun g hg => hzCond g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hg))))
  have hA₀ : ∀ g ∈ G₀, g ∈ z.A := fun g hg => hzCond g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr hg))))
  have hA₂ : ∀ g ∈ G₂, g ∈ z.A := fun g hg => hzCond g (Finset.mem_union.2 (Or.inr hg))
  have hSetMemA : ∀ g ∈ frameSpecialisationSet ω lam ξ, g ∈ z.A := fun g hg => hA₂ g (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inl hg))))))))
  have hUMemA : ∀ x ∈ U, x ∈ z.A := fun x hx => hA₂ x (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inr hx))))))))
  have hUInvMemA : ∀ x ∈ U, x⁻¹ ∈ z.A := fun x hx => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
      (Finset.mem_image_of_mem _ hx)))))))
  have hBaseEvalMem : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (labelAtO b β) (τ m)) ∈ z.A := fun b β τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [hEvalSetEq]; exact Finset.mem_union.2 (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (b, β, τ)))))
  have hFamilyEvalMem : ∀ β (b : Fin (r + 1)) (β' : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      logJacobian3 Φ (fun m => augmentedChartCoords ξ b β' ((fun _ _ => u β) b β') (τ m)) ∈ z.A := fun β b β' τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [hEvalSetEq]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (β, b, β', τ)))))
  have hDivMemA : ∀ β, Φ.D (i β) (u β) / u β ∈ z.A := fun β => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ β))))
  have hUne : ∀ x ∈ U, x ≠ 0 → z.val x ≠ 0 := fun x hx h0 => val_ne_zero_of_inv_mem z (hUMemA x hx) (hUInvMemA x hx) h0
  have hQ : ∀ q : ℚ, ((q : ℚ) : K) ∈ z.A := fun q => by simpa using hzMem (q : k)
  have hFinPlaceLeOne : ∀ c ∈ frameCoefficients2 ω lam, ∀ w : FinitePlace F, w ((R : F) * coefficientHom2 z hzMem c) ≤ 1 :=
    fun c hc => (hRBound F (coefficientHom2 z hzMem) c hc).1
  have hInfPlaceLeR : ∀ c ∈ frameCoefficients2 ω lam, ∀ v : InfinitePlace F, v (coefficientHom2 z hzMem c) ≤ R :=
    fun c hc => (hRBound F (coefficientHom2 z hzMem) c hc).2
  have hzValXi : z.val (ξ o) = 1 := by rw [hXiOne, val_one2]
  set derivRatio : Option B → F := fun β => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β) with hbDef6
  set uVal : Option B → Unit → F := fun β _ => β.elim 1 fun β => z.val (u β) with huu2
  have hInfLogBound : ∀ v : InfinitePlace F, ∃ f : Frames2 P U,
      Real.log (v (derivRatio (a v))) ≤ Real.log pPowerRootField + Real.log (v (z.val (P.logJacobian2 (uF f)))) := by
    intro v
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        HasLogJacobianExpansion Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ f : Frames2 P U, v (z.val q) ≤ pPowerRootField * v (z.val (P.logJacobian2 (uF f))) := by
      intro q u₀ J hq hUZero hUPos hJacobianMem3 hqPos2
      obtain ⟨b', β', τ, hle⟩ := exists_infinite_place_log_jacobian_bound hρ Φ lam z hzMem hSetMemA R hInfPlaceLeR q u₀ J hq hUZero hJacobianMem3 v
      have hIndexJ : logJacobian3 Φ (fun m => augmentedChartCoords ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, val_zero2, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 hqPos2)) hle
      obtain ⟨f, hf⟩ := hEvalAux11 _ (fun m => hValuesMem2 b' β' _ (hUPos b' β') (τ m)) hIndexJ
      refine ⟨f, ?_⟩
      have hfe : uF f = fun m => augmentedChartCoords ξ b' β' (u₀ b' β') (τ m) := funext hf
      rw [hfe, hPJ]
      exact hle
    have hLogLeAdd : ∀ x y : ℝ, 0 < x → 0 ≤ y → x ≤ pPowerRootField * y → Real.log x ≤ Real.log pPowerRootField + Real.log y := by
      intro x y hx hy h
      have hy' : 0 < y := by
        rcases hy.lt_or_eq with hy' | hy'
        · exact hy'
        · rw [← hy', mul_zero] at h; linarith
      rw [← Real.log_mul (by linarith) hy'.ne']
      exact Real.log_le_log hx h
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, hNonzero⟩ := hc
      obtain ⟨f, hf⟩ := key _ _ _ (hExpansionLogDeriv β) (hDivMemA β) (fun _ _ => huMemU β) (hFamilyEvalMem β) hNonzero
      refine ⟨f, ?_⟩
      rw [hbDef6, hβ]
      exact hLogLeAdd _ _ (InfinitePlace.pos_iff.2 hNonzero) (apply_nonneg v _) hf
    · have hLogZero2 : Real.log (v (derivRatio (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp [hbDef6]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [hbDef6, h0]
      obtain ⟨f, hf⟩ := key 1 labelAtO Fin.succ hExpansionOne (one_mem _) (fun b β => hLabelMemU b β o) hBaseEvalMem
        (by rw [val_one2]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [hLogZero2]
      rw [val_one2, map_one] at hf
      have := hLogLeAdd 1 _ one_pos (apply_nonneg v _) hf
      rwa [Real.log_one] at this
  have hLogNormNonneg : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have hIteSplit : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := hLogNormNonneg w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  have hFinPlaceRPos : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
  have hFinPlaceLogLe : ∀ (w : FinitePlace F) (x y : F), x ≠ 0 → w ((R : F) ^ (2 * Φ.n) * x) ≤ w y →
      Real.log (w x) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ + Real.log (w y) := by
    intro w x y hx h
    have hx' : 0 < w x := FinitePlace.pos_iff.2 hx
    have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * x) := by
      rw [map_mul, map_pow]; exact mul_pos (pow_pos (hFinPlaceRPos w) _) hx'
    have h2 := Real.log_le_log hpos h
    rw [map_mul, map_pow, Real.log_mul (pow_ne_zero _ (hFinPlaceRPos w).ne') hx'.ne', Real.log_pow] at h2
    rw [Real.log_inv]
    push_cast at h2 ⊢
    linarith
  set badPlace : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have hFinLogBound : ∀ w : FinitePlace F, ∃ f : Frames2 P U,
      Real.log (w (derivRatio (b w))) -
          (if ∃ t, w (uVal (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        2 * Φ.n * Real.log (w (R : F))⁻¹ + (Real.log (w (z.val (P.logJacobian2 (uF f)))) -
          (if ∃ t, w (z.val (uF f t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if badPlace w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        HasLogJacobianExpansion Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          logJacobian3 Φ (fun m => augmentedChartCoords ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ (f : Frames2 P U) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (uF f m)) ≠ 1 → w (z.val (u₀ b' β')) ≠ 1 ∨ badPlace w) ∧
          (∀ l, w (z.val (shiftedChartRatio ξ b' β' l)) ≠ 1 → badPlace w) ∧
          Real.log (w (z.val q)) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ +
            Real.log (w (z.val (P.logJacobian2 (uF f)))) := by
      intro q u₀ J hq hUZero hUPos hJacobianMem3 hqPos2
      obtain ⟨b', β', τ, hle, hunit⟩ := exists_finite_place_log_jacobian_bound hρ Φ lam z hzMem hSetMemA R hFinPlaceLeOne q u₀ J hq hUZero hJacobianMem3 w
      have hIndexJ : logJacobian3 Φ (fun m => augmentedChartCoords ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, val_zero2, map_zero] at hle
        have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * z.val q) :=
          FinitePlace.pos_iff.2 (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hR.ne')) hqPos2)
        linarith
      obtain ⟨f, hf⟩ := hEvalAux11 _ (fun m => hValuesMem2 b' β' _ (hUPos b' β') (τ m)) hIndexJ
      have hfe : uF f = fun m => augmentedChartCoords ξ b' β' (u₀ b' β') (τ m) := funext hf
      refine ⟨f, b', β', fun m hm => ?_, hunit, ?_⟩
      · rw [hfe] at hm
        beta_reduce at hm
        rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
        · rw [h] at hm
          exact Or.inl (by simpa [augmentedChartCoords] using hm)
        · rw [h] at hm
          exact Or.inr (hunit l (by simpa [augmentedChartCoords] using hm))
      · rw [hfe, hPJ]
        exact hFinPlaceLogLe w _ _ hqPos2 hle
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, hNonzero⟩ := hc
      obtain ⟨f, b', β', hKey27, -, hLogBound28⟩ := key _ _ _ (hExpansionLogDeriv β) (hDivMemA β) (fun _ _ => huMemU β) (hFamilyEvalMem β) hNonzero
      refine ⟨f, ?_⟩
      have hp := hIteSplit w (∃ t, w (z.val (uF f t)) ≠ 1) (∃ t : Unit, w (z.val (u β)) ≠ 1) (badPlace w)
        (fun ⟨m, hm⟩ => (hKey27 m hm).imp (fun h => ⟨(), h⟩) id)
      have hj : derivRatio (b w) = z.val (Φ.D (i β) (u β) / u β) := by simp only [hbDef6, hβ, Option.elim]
      have hpo : (if ∃ t, w (uVal (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          (if ∃ t : Unit, w (z.val (u β)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        simp only [huu2, hβ, Option.elim]
      rw [hj, hpo]
      linarith
    · have hLogZero2 : Real.log (w (derivRatio (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp [hbDef6]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [hbDef6, h0]
      obtain ⟨f, b', β', hKey27, hKeyCond, hLogBound28⟩ := key 1 labelAtO Fin.succ hExpansionOne (one_mem _) (fun b β => hLabelMemU b β o) hBaseEvalMem
        (by rw [val_one2]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [val_one2, map_one, Real.log_one] at hLogBound28
      have hp := hIteSplit w (∃ t, w (z.val (uF f t)) ≠ 1) False (badPlace w) (fun ⟨m, hm⟩ => by
        rcases hKey27 m hm with h | h
        · exact Or.inr (hKeyCond o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w (uVal (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact hLogNormNonneg w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [hLogZero2]
      linarith
  choose a' ha' using hInfLogBound
  choose b' hb' using hFinLogBound
  have huValNeZero : ∀ (β : Option B) (t : Unit), uVal β t ≠ 0 := by
    rintro (_ | β) t
    · simp [huu2]
    · simpa [huu2] using hUne (u β) (huMemU β) (hu0 β)
  have hFrameValueNe : ∀ (f : Frames2 P U) m, z.val (uF f m) ≠ 0 := fun f m =>
    hUne _ (f.1 m).2 (f.2.1 m)
  have hsupp : (Function.support fun w : FinitePlace F => Real.log (w (R : F))⁻¹).Finite :=
    (FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.2 hR.ne')).subset fun w hw h1 => hw (by
      simp only [Function.mem_mulSupport, not_not] at h1
      simp [h1])
  have hSupportFinite : (Function.support fun w : FinitePlace F => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹).Finite :=
    hsupp.subset fun w hw h1 => hw (by simp [h1])
  have hBadFinite : {w | badPlace w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o hLambdaEmpty
    rw [hzValXi, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := place_log_jacobian_sum_le_of_local derivRatio uVal a b (fun f => z.val (P.logJacobian2 (uF f)))
    (fun f m => z.val (uF f m)) a' b' huValNeZero hFrameValueNe (fun _ => Real.log pPowerRootField)
    (fun w => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹) hSupportFinite badPlace hBadFinite ha' (fun w => by convert hb' w)
  have hBaseError := hC₁ F rfl z hA₁ hQ a' b'
  have hH := hC₀ F z hA₀ hzMem
  try rw [← hP] at hH
  have hZLe10 := LocalHeightEstimates.sum_log_norm_le_boundary_count ω (fun l => z.val (ξ l)) o hzValXi hLambdaEmpty badPlace fun w h => h
  rw [sum_infinite_place_mult_mul] at hcmp
  rw [← mul_finsum (fun w : FinitePlace F => Real.log (w (R : F))⁻¹) (2 * (Φ.n : ℝ))] at hcmp
  rw [sum_log_inv_finite_place_nat_cast hR] at hcmp
  exact height_bound_of_partition_estimate hcmp hBaseError hZLe10 hH hε (one_le_one_add_log_abs_discr2 F)

end ArithmeticResults.LogCotangent2
