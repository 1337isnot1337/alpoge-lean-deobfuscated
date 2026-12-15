/- Reading edition
Derives a bound of order k^(g(g+1)/2) for independent weighted theta and frame evaluations
by embedding arbitrary levels into positive even levels.
-/

module
public import P.AbelianHeights.T.ThetaModularFormVanishingRoadmap

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial

variable {g : ℕ}

private theorem theta_constant_eq_of_fraction_eq {M N : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : ThetaCharacteristic g M) (c' : ThetaCharacteristic g N)
    (h1 : ∀ j, ((c'.1 j : ℕ) : ℂ) / N = ((c.1 j : ℕ) : ℂ) / M)
    (h2 : ∀ j, ((c'.2 j : ℕ) : ℂ) / N = ((c.2 j : ℕ) : ℂ) / M) :
    thetaConstant N τ c' = thetaConstant M τ c := by
  unfold thetaConstant thetaSeries
  simp only [h1, h2]

private theorem exists_even_level_theta_embedding (g M : ℕ) : ∃ N, 2 ∣ N ∧ 0 < N ∧
    ∃ ι : ThetaCharacteristic g M → ThetaCharacteristic g N, Function.Injective ι ∧
      ∀ τ c, thetaConstant N τ (ι c) = thetaConstant M τ c := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨2, dvd_refl 2, two_pos, fun c => (fun j => (c.1 j).elim0, fun j => (c.1 j).elim0),
      fun c c' _ => Prod.ext (funext fun j => (c.1 j).elim0) (funext fun j => (c.1 j).elim0),
      fun τ c => theta_constant_eq_of_fraction_eq τ c _ (fun j => (c.1 j).elim0) (fun j => (c.1 j).elim0)⟩
  · refine ⟨2 * M, dvd_mul_right 2 M, by omega,
      fun c => (fun j => ⟨2 * c.1 j, by have := (c.1 j).isLt; omega⟩,
        fun j => ⟨2 * c.2 j, by have := (c.2 j).isLt; omega⟩), ?_, ?_⟩
    · intro c c' h
      simp only [Prod.mk.injEq] at h
      refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
      · have := congrArg Fin.val (congrFun h.1 j); simp only at this; omega
      · have := congrArg Fin.val (congrFun h.2 j); simp only at this; omega
    · intro τ c
      have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      refine theta_constant_eq_of_fraction_eq τ c _ (fun j => ?_) (fun j => ?_) <;>
      · simp only
        push_cast
        field_simp

private theorem weight_mapDomain2 {σ τ : Type} (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ)
    (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  | single i k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

private theorem isWeightedHomogeneous_rename {σ τ : Type} {w : σ → ℕ} {w' : τ → ℕ}
    (f : σ → τ) (hw : ∀ i, w' (f i) = w i) {φ : MvPolynomial σ ℂ} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [weight_mapDomain2 w w' f hw, hφ (mem_support_iff.1 hd)]

private theorem frame_det_eq_of_theta_embedding {M N : ℕ} (ι : ThetaCharacteristic g M → ThetaCharacteristic g N)
    (hι : ∀ τ c, thetaConstant N τ (ι c) = thetaConstant M τ c)
    (τ : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) :
    thetaFrameDeterminant N τ (ι ∘ f) = thetaFrameDeterminant M τ f := by
  unfold thetaFrameDeterminant normalizedThetaDerivative
  simp only [Function.comp_apply, hι]

private def twistThetaFramePolynomial {N : ℕ} (σ : ThetaCharacteristic g N ≃ ThetaCharacteristic g N)
    (ζ : ThetaCharacteristic g N → ℂ) :
    MvPolynomial (ThetaCharacteristic g N ⊕ Frame g N) ℂ →ₐ[ℂ]
      MvPolynomial (ThetaCharacteristic g N ⊕ Frame g N) ℂ :=
  bind₁ (Sum.elim (fun c => C (ζ c) * X (Sum.inl (σ c)))
    (fun f => C (∏ s, ζ (f s)) * X (Sum.inr (fun s => σ (f s)))))

private theorem aeval_twist_theta_frame_polynomial {N : ℕ} (σ : ThetaCharacteristic g N ≃ ThetaCharacteristic g N)
    (ζ : ThetaCharacteristic g N → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (ThetaCharacteristic g N ⊕ Frame g N) ℂ) :
    aeval (thetaFrameCoordinates N τ) (twistThetaFramePolynomial σ ζ G) =
      aeval (Sum.elim (fun c => ζ c * thetaConstant N τ (σ c))
        (fun f => (∏ s, ζ (f s)) * thetaFrameDeterminant N τ (fun s => σ (f s)))) G := by
  unfold twistThetaFramePolynomial
  rw [aeval_bind₁]
  refine congrArg (fun v => aeval v G) (funext fun x => ?_)
  rcases x with c | f <;> simp [thetaFrameCoordinates]

private theorem even_level_weighted_dimension_bound (hF : AlgebraicFourierExpansionExists) (hC : semidefiniteIndexCountBound)
    (hV : weightedVanishingFromFourier) (g N : ℕ) (hN2 : 2 ∣ N) (hN : 0 < N) :
    ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ {ι : Type} [Fintype ι]
      (G : ι → MvPolynomial (ThetaCharacteristic g N ⊕ Frame g N) ℂ),
      (∀ i, (G i).IsWeightedHomogeneous (thetaFrameWeight g N) k) →
      LinearIndependent ℂ (fun i (τ : {τ : Matrix (Fin g) (Fin g) ℂ // sourceSiegel τ}) =>
        aeval (thetaFrameCoordinates N τ.1) (G i)) →
      (Fintype.card ι : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2) := by
  classical
  obtain ⟨L, hL, Φ, hPhi8, hPhiApply2, -, -⟩ := hF g N hN
  obtain ⟨ρ, hρ⟩ := hV g N hN2 hN L hL
  obtain ⟨hCPos, hCSpec⟩ := hC g
  have : NeZero (8 * N ^ 2) := ⟨mul_ne_zero (by norm_num) (pow_ne_zero _ hN.ne')⟩
  have : Fintype (rootsOfUnity (8 * N ^ 2) ℂ) := Fintype.ofFinite _
  let Y : ℝ := max 0 ρ
  have hY : 0 ≤ Y := le_max_left _ _
  let R : ℝ := Fintype.card (Equiv.Perm (ThetaCharacteristic g N) ×
    (ThetaCharacteristic g N → rootsOfUnity (8 * N ^ 2) ℂ))
  refine ⟨R * (|hCPos| * Y + 1) ^ (g * (g + 1) / 2), ?_⟩
  intro k hk ι _ G hG hli
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨S, hS, hSSpec⟩ := hCSpec (k * Y) (by positivity)
  let sub : (Equiv.Perm (ThetaCharacteristic g N) ×
      (ThetaCharacteristic g N → rootsOfUnity (8 * N ^ 2) ℂ)) →
      MvPolynomial (ThetaCharacteristic g N ⊕ Frame g N) ℂ →ₐ[ℂ]
        MvPolynomial (ThetaCharacteristic g N ⊕ Frame g N) ℂ :=
    fun q => twistThetaFramePolynomial q.1 (fun c => ((q.2 c : ℂˣ) : ℂ))
  let Λ : (ι → ℂ) →ₗ[ℂ] ((Equiv.Perm (ThetaCharacteristic g N) ×
      (ThetaCharacteristic g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S → ℂ) :=
    LinearMap.pi fun r => LinearMap.proj r.2.1 ∘ₗ Φ ∘ₗ (sub r.1).toLinearMap ∘ₗ
      Fintype.linearCombination ℂ G
  by_contra hlt
  push Not at hlt
  have hcard : Fintype.card ((Equiv.Perm (ThetaCharacteristic g N) ×
      (ThetaCharacteristic g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) < Fintype.card ι := by
    have h1 : |hCPos * (k * Y) + 1| ≤ (|hCPos| * Y + 1) * k := by
      calc |hCPos * (k * Y) + 1| ≤ |hCPos * (k * Y)| + |1| := abs_add_le _ _
        _ = |hCPos| * Y * k + 1 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k * Y), abs_one]; ring
        _ ≤ (|hCPos| * Y + 1) * k := by nlinarith [abs_nonneg hCPos]
    have h2 : (S.card : ℝ) ≤
        (|hCPos| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by
      calc (S.card : ℝ) ≤ (hCPos * (k * Y) + 1) ^ (g * (g + 1) / 2) := hSSpec
        _ ≤ |hCPos * (k * Y) + 1| ^ (g * (g + 1) / 2) := by
          rw [← abs_pow]; exact le_abs_self _
        _ ≤ ((|hCPos| * Y + 1) * k) ^ (g * (g + 1) / 2) :=
          pow_le_pow_left₀ (abs_nonneg _) h1 _
        _ = _ := mul_pow _ _ _
    have h3 : ((Fintype.card ((Equiv.Perm (ThetaCharacteristic g N) ×
        (ThetaCharacteristic g N → rootsOfUnity (8 * N ^ 2) ℂ)) × S) : ℕ) : ℝ) <
        Fintype.card ι := by
      rw [Fintype.card_prod, Fintype.card_coe]
      push_cast
      calc R * (S.card : ℝ) ≤ R * ((|hCPos| * Y + 1) ^ (g * (g + 1) / 2) *
            (k : ℝ) ^ (g * (g + 1) / 2)) := by gcongr
        _ = R * (|hCPos| * Y + 1) ^ (g * (g + 1) / 2) * (k : ℝ) ^ (g * (g + 1) / 2) := by ring
        _ < _ := hlt
    exact_mod_cast h3
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Λ) (by simpa using hcard))
  rw [LinearMap.mem_ker] at hc
  set combo := Fintype.linearCombination ℂ G c with hGDef2
  have hHomog : combo.IsWeightedHomogeneous (thetaFrameWeight g N) k := by
    rw [hGDef2, Fintype.linearCombination_apply, ← mem_weightedHomogeneousSubmodule]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (hG i))
  have hVanish : ∀ q T (hT : T ∈ S), Φ (sub q combo) T = 0 := fun q T hT => by
    simpa [Λ] using congrFun hc (q, ⟨T, hT⟩)
  have hRho := hρ k combo hk hHomog (fun σ ζ hζ => by
    let q : Equiv.Perm (ThetaCharacteristic g N) ×
        (ThetaCharacteristic g N → rootsOfUnity (8 * N ^ 2) ℂ) :=
      (σ, fun c => rootsOfUnity.mkOfPowEq (ζ c) (hζ c))
    have hq : (fun c => ((q.2 c : ℂˣ) : ℂ)) = ζ :=
      funext fun c => rootsOfUnity.coe_mkOfPowEq _
    refine ⟨Φ (sub q combo), fun T hT => ⟨hPhi8 _ _ hT, ?_⟩, fun τ hτ => ?_⟩
    · by_contra hTraceEq12
      push Not at hTraceEq12
      refine hT (hVanish q T (hS T (hPhi8 _ _ hT) ?_))
      calc (indexTrace T : ℝ) ≤ ρ * k := hTraceEq12.le
        _ ≤ k * Y := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_max_right 0 ρ) (by positivity)
    · have := hPhiApply2 (sub q combo) τ hτ
      simp only [sub, aeval_twist_theta_frame_polynomial, hq] at this
      exact this)
  rw [Fintype.linearIndependent_iff] at hli
  refine c0 (funext fun i => hli c (funext fun τ => ?_) i)
  have h := hRho τ.1 τ.2
  rw [hGDef2, Fintype.linearCombination_apply, map_sum] at h
  simpa [map_smul] using h

public theorem theta_frame_dimension_bound_assembly : weightedDimensionReduction := by
  intro hF hC hV g M
  obtain ⟨N, hN2, hN, ι, hι, hθ⟩ := exists_even_level_theta_embedding g M
  obtain ⟨K, hK⟩ := even_level_weighted_dimension_bound hF hC hV g N hN2 hN
  refine ⟨K, fun k hk s hs hli => ?_⟩
  let e : ThetaCharacteristic g M ⊕ Frame g M → ThetaCharacteristic g N ⊕ Frame g N :=
    Sum.map ι (fun f => ι ∘ f)
  have hComp : ∀ τ, thetaFrameCoordinates N τ ∘ e = thetaFrameCoordinates M τ := fun τ => by
    funext x
    rcases x with c | f
    · simp [e, thetaFrameCoordinates, hθ]
    · simp [e, thetaFrameCoordinates, frame_det_eq_of_theta_embedding ι hθ]
  have hw : ∀ x, thetaFrameWeight g N (e x) = thetaFrameWeight g M x := fun x => by
    rcases x with c | f <;> rfl
  have h := hK k hk (ι := s) (fun G => rename e G.1)
    (fun G => isWeightedHomogeneous_rename e hw (hs G.1 G.2)) (by
      convert hli using 1
      funext G τ
      rw [aeval_rename, hComp])
  simpa [Fintype.card_coe] using h

end ArithmeticCore.AbelianHeights2
