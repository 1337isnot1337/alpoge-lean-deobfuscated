/- Reading edition
Tracks points under iterated Frobenius-type endomorphisms and contracting automorphisms,
showing additive behaviour and valuation preservation, then combines them to prove the
directional rigidity statement.
-/

module
public import P.AbelianHeights.D.DirectionalRigidityOfEmbeddingsPart2
public import P.AbelianHeights.C.ConvergenceExtendsFromGenerators

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual IntermediateField Filter
open scoped NNReal

namespace ContractingTranslationDependence

variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F]

theorem pt_comp_pow_eq_pow_smul (G : GenericPointGroup F) {ν : F →ₐ[AlgebraicNumbers3] F} {q : ℕ} (hν : G.pt ν = q • G.pt (AlgHom.id AlgebraicNumbers3 F))
    {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] (x : F →ₐ[AlgebraicNumbers3] Ω) (n : ℕ) :
    G.pt (x.comp (ν ^ n)) = q ^ n • G.pt x := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ n ih =>
    have h : x.comp (ν ^ (n + 1)) = (x.comp ν).comp (ν ^ n) := by
      rw [pow_succ', AlgHom.comp_assoc]; rfl
    rw [h, ih, ← G.map_pt, hν, map_nsmul, G.map_pt, AlgHom.comp_id, smul_smul, ← pow_succ]

theorem pt_comp_aut_pow (G : GenericPointGroup F) {Ψ : Type} [Field Ψ] [Algebra AlgebraicNumbers3 Ψ] (τ : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) (c : F →ₐ[AlgebraicNumbers3] Ψ)
    (D : G.P Ψ) (hc : G.pt ((τ : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp c) = G.pt c + D) (hD : G.map (τ : Ψ →ₐ[AlgebraicNumbers3] Ψ) D = D) (k : ℕ) :
    G.pt (((τ ^ k : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp c) = G.pt c + k • D := by
  induction k with
  | zero =>
    have h : ((τ ^ 0 : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp c = c := by ext y; simp
    rw [h, zero_smul, add_zero]
  | succ k ih =>
    have h : ((τ ^ (k + 1) : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp c =
        (τ : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp (((τ ^ k : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp c) := by
      ext y; simp [pow_succ', AlgEquiv.mul_apply]
    rw [h, ← G.map_pt, ih, map_add, G.map_pt, hc, map_nsmul, hD, succ_nsmul]
    abel

theorem valuation_aut_pow_eq {Ψ : Type} [Field Ψ] [Algebra AlgebraicNumbers3 Ψ] (W : Valuation Ψ ℝ≥0) (τ : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) {ρ : ℝ≥0}
    (hρ : ρ < 1) (h : ∀ f, W (τ f - f) ≤ ρ * W f) (k : ℕ) (y : Ψ) : W ((τ ^ k) y) = W y := by
  have one : ∀ y, W (τ y) = W y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hlt : W (τ y - y) < W y := (h y).trans_lt (mul_lt_of_lt_one_left (W.pos_iff.2 hy) hρ)
      calc W (τ y) = W ((τ y - y) + y) := by rw [sub_add_cancel]
        _ = W y := W.map_add_eq_of_lt_right hlt
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, one, ih]

theorem directional_rigidity_of_inputs (hR : NearbyEmbeddingNotGauss) (hL : ApproxOnGeneratorsExtends) : DirectionalRigidityFromChangeOfDerivations := by
  intro K hP hFAux hCover hT hC F _ _ G s g Ω _ _ w₀ a a' ν m η hm hν hfix hch ha ha' hUpper f hf
  obtain ⟨T, hFrame⟩ := hch
  have basis := hFrame.frame.basis
  obtain ⟨Ψ, _, _, W, c, e, τ, ρ, hW, hWEq, hVanish, hcc, hTauLe, hTauAux, hρ, hTauRho⟩ := hUpper
  have hEtaPow : ∀ n z, η ((ν ^ n) z) = η z := by
    intro n; induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; rw [pow_succ, AlgHom.mul_apply, ih]; exact DFunLike.congr_fun hfix z
  have hWComp : ∀ z, W (e z) = w₀ z := fun z => DFunLike.congr_fun hWEq z
  have hSegmentPow : ∀ y : F →ₐ[AlgebraicNumbers3] Ω, segmentPoint w₀ y = η → ∀ n, segmentPoint w₀ (y.comp (ν ^ n)) = η := fun y hy n =>
    Valuation.ext fun z => (DFunLike.congr_fun hy ((ν ^ n) z)).trans (hEtaPow n z)
  have hTauPowFix2 : ∀ (k : ℕ) z, (τ ^ k) (e z) = e z := by
    intro k; induction k with
    | zero => intro z; rfl
    | succ k ih => intro z; rw [pow_succ', AlgEquiv.mul_apply, ih, hTauLe]
  have hTauPowFix : ∀ (k : ℕ) (y : F →ₐ[AlgebraicNumbers3] Ω), ((τ ^ k : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp (e.comp y) = e.comp y :=
    fun k y => AlgHom.ext fun z => hTauPowFix2 k (y z)
  have hPtTau : G.pt ((τ : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp c) = G.pt c + (G.pt (e.comp a') - G.pt (e.comp a)) := by
    rw [hTauAux, map_sub, G.map_pt, G.map_pt]
  have hD : G.map (τ : Ψ →ₐ[AlgebraicNumbers3] Ψ) (G.pt (e.comp a') - G.pt (e.comp a)) = G.pt (e.comp a') - G.pt (e.comp a) := by
    rw [map_sub, G.map_pt, G.map_pt]
    rw [show (τ : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp (e.comp a') = e.comp a' from hTauPowFix 1 a',
      show (τ : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp (e.comp a) = e.comp a from hTauPowFix 1 a]
  obtain ⟨Φ, _, _, γ, α, hPhiSpec⟩ := (hP F F).1 g T basis
  obtain ⟨ι, hι⟩ := G.neg
  have hPtIota : ∀ {Ω' : Type} [Field Ω'] [Algebra AlgebraicNumbers3 Ω'] (x : F →ₐ[AlgebraicNumbers3] Ω'), G.pt (x.comp ι) = -G.pt x := by
    intro Ω' _ _ x; rw [← G.map_pt, hι, map_neg, G.map_pt, AlgHom.comp_id]
  have hIotaInvolutive : ∀ y, ι (ι y) = y := fun y =>
    DFunLike.congr_fun (G.injective (ι.comp ι) (AlgHom.id AlgebraicNumbers3 F) (by rw [hPtIota, hι, neg_neg])) y
  have hGammaAlpha := ((hP F F).2 Φ γ α).2.1.1 hPhiSpec
  have hGammaAlphaAux := ((hP F F).2 Φ γ α).1 hGammaAlpha.1
  have hIotaOrder : isLinearlyDisjoint (α.comp ι) γ := by
    intro n x hx
    exact hGammaAlphaAux n (ι ∘ x) (hx.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))
  have hRangeComp : Set.range (α.comp ι) = Set.range α := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨ι z, rfl⟩
    · rintro ⟨z, rfl⟩; exact ⟨ι z, by simp [hIotaInvolutive]⟩
  have hIotaGamma : isCompositumPair (α.comp ι) γ :=
    ((hP F F).2 Φ (α.comp ι) γ).2.1.2 ⟨hIotaOrder, by rw [hRangeComp, Set.union_comm]; exact hGammaAlpha.2⟩
  obtain ⟨τ₀, -, hTauZero3, hTauZero⟩ := hT F G s g T F Φ (α.comp ι) γ (AlgHom.id AlgebraicNumbers3 F) basis hIotaGamma
  have hPtTauZero : G.pt ((τ₀ : Φ →ₐ[AlgebraicNumbers3] Φ).comp (α.comp ι)) = G.pt γ - G.pt α := by
    rw [hTauZero, hPtIota, AlgHom.comp_id]; abel
  have gen : adjoin AlgebraicNumbers3 (Set.range ((τ₀ : Φ →ₐ[AlgebraicNumbers3] Φ).comp (α.comp ι)) ∪ Set.range γ) = ⊤ :=
    (((hP F F).2 Φ _ γ).2.1.1 hTauZero3).2
  have lift : ∀ y : F →ₐ[AlgebraicNumbers3] Ω, ∃ l : Φ →ₐ[AlgebraicNumbers3] Ψ, l.comp γ = c ∧ l.comp α = e.comp y := fun y =>
    ((hP F F).2 Ψ c (e.comp y)).2.2 Φ γ α hPhiSpec
      ((hFAux F F Ψ c (e.comp y) s W hW fun n x h e' => hVanish n x h (y ∘ e')).2.2 g hcc)
  choose L hLCompGamma hSlotNondeg using lift
  have key : ∀ y : F →ₐ[AlgebraicNumbers3] Ω, segmentPoint w₀ y = η → isValueCompatible s (segmentPoint W (L y)) ∧ PreservesOrthonormality s (segmentPoint W (L y)) γ α ∧
      segmentPoint (segmentPoint W (L y)) γ = segmentPoint W c ∧ segmentPoint (segmentPoint W (L y)) α = η := by
    intro y hy
    have hDCard : ∀ z, L y (γ z) = c z := fun z => DFunLike.congr_fun (hLCompGamma y) z
    have hLAlpha : ∀ z, L y (α z) = e (y z) := fun z => DFunLike.congr_fun (hSlotNondeg y) z
    refine ⟨⟨fun c' => (congrArg W ((L y).commutes c')).trans (hW.1 c'), fun x => hW.2 (L y x)⟩, ?_,
      Valuation.ext fun z => congrArg W (hDCard z),
      Valuation.ext fun z => (congrArg W (hLAlpha z)).trans ((hWComp _).trans (DFunLike.congr_fun hy z))⟩
    intro n x hx e'
    have h1 := hVanish n x (fun cc => (congrArg W (hDCard _)).symm.trans (hx cc)) (y ∘ e')
    show W (L y (∑ i, γ (x i) * α (e' i))) = Finset.univ.sup fun i => W (L y (α (e' i)))
    simp only [map_sum, map_mul, hDCard, hLAlpha]
    exact h1
  have key2 : ∀ y : F →ₐ[AlgebraicNumbers3] Ω, segmentPoint w₀ y = η → segmentPoint W (L y) = segmentPoint W (L a) := by
    intro y hy
    have haAux := key a ha
    have hyAux := key y hy
    exact hCover F F Φ γ α s (segmentPoint W (L a)) haAux.1 g (segmentPoint W (L y)) hyAux.1 hPhiSpec (by rw [haAux.2.2.1]; exact hcc) haAux.2.1
      hyAux.2.1 (by rw [hyAux.2.2.1, haAux.2.2.1]) (by rw [hyAux.2.2.2, haAux.2.2.2])
  have hDCard : ∀ (y : F →ₐ[AlgebraicNumbers3] Ω) z, L y (γ z) = c z := fun y z => DFunLike.congr_fun (hLCompGamma y) z
  have hLAlpha : ∀ (y : F →ₐ[AlgebraicNumbers3] Ω) z, L y (α z) = e (y z) := fun y z => DFunLike.congr_fun (hSlotNondeg y) z
  have lval : ∀ n, segmentPoint W (L (a.comp (ν ^ n))) = segmentPoint W (L a) := fun n => key2 _ (hSegmentPow a ha n)
  have hSegmentTauPow : ∀ n, segmentPoint W (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp (L (a'.comp (ν ^ n)))) =
      segmentPoint W (L a) := fun n => (Valuation.ext fun z =>
        valuation_aut_pow_eq W τ hρ hTauRho ((s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) z)).trans (key2 _ (hSegmentPow a' ha' n))
  have hPtCompTauZero : ∀ k : Φ →ₐ[AlgebraicNumbers3] Ψ, G.pt (k.comp ((τ₀ : Φ →ₐ[AlgebraicNumbers3] Φ).comp (α.comp ι))) =
      G.pt (k.comp γ) - G.pt (k.comp α) := fun k => by rw [← G.map_pt, hPtTauZero, map_sub, G.map_pt, G.map_pt]
  have agree : ∀ n z, (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp (L (a'.comp (ν ^ n))))
      ((τ₀ : Φ →ₐ[AlgebraicNumbers3] Φ).comp (α.comp ι) z) = L (a.comp (ν ^ n)) ((τ₀ : Φ →ₐ[AlgebraicNumbers3] Φ).comp (α.comp ι) z) := by
    intro n z
    refine DFunLike.congr_fun (G.injective
      ((((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp (L (a'.comp (ν ^ n)))).comp
        ((τ₀ : Φ →ₐ[AlgebraicNumbers3] Φ).comp (α.comp ι)))
      ((L (a.comp (ν ^ n))).comp ((τ₀ : Φ →ₐ[AlgebraicNumbers3] Φ).comp (α.comp ι))) ?_) z
    rw [hPtCompTauZero, hPtCompTauZero, AlgHom.comp_assoc, hLCompGamma, AlgHom.comp_assoc, hSlotNondeg, hTauPowFix, hLCompGamma, hSlotNondeg, pt_comp_aut_pow G τ c _ hPtTau hD,
      ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, pt_comp_pow_eq_pow_smul G hν, pt_comp_pow_eq_pow_smul G hν, smul_sub]
    abel
  have conv := hL Φ Ψ W (segmentPoint W (L a)) (fun n => L (a.comp (ν ^ n)))
    (fun n => ((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp (L (a'.comp (ν ^ n))))
    _ lval hSegmentTauPow gen (by
      rintro y (⟨z, rfl⟩ | ⟨z, rfl⟩) ε hε
      · exact Eventually.of_forall fun n => by
          beta_reduce
          rw [agree n z, sub_self, map_zero]
          exact zero_le
      · have hcz : W (c z) + 1 ≠ 0 := by positivity
        obtain ⟨n₀, hn₀⟩ := hC Ψ s W τ ρ (ε / (W (c z) + 1)) hW hρ (div_pos hε (by positivity)) hTauRho
        refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
        have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp (L (a'.comp (ν ^ n)))) (γ z) =
            (τ ^ s.p ^ (m * n)) (c z) := by
          rw [pow_mul]
          show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (γ z)) = _
          rw [hDCard]
        beta_reduce
        rw [e2, hDCard]
        calc _ ≤ ε / (W (c z) + 1) * W (c z) := hn₀ (m * n) (hn.trans (Nat.le_mul_of_pos_left n hm)) (c z)
          _ ≤ ε / (W (c z) + 1) * (W (c z) + 1) := by gcongr; exact le_add_of_nonneg_right zero_le_one
          _ = ε := div_mul_cancel₀ ε hcz)
  have close : ∀ᶠ n in atTop, ∀ i, w₀ (a ((ν ^ n) (T i)) - a' ((ν ^ n) (T i))) < 1 := by
    rw [eventually_all]; intro i
    filter_upwards [conv (α (T i)) (1 / 2) (by norm_num)] with n hn
    have e1 : L (a.comp (ν ^ n)) (α (T i)) = e (a ((ν ^ n) (T i))) := hLAlpha _ _
    have e2 : (((τ ^ (s.p ^ m) ^ n : Ψ ≃ₐ[AlgebraicNumbers3] Ψ) : Ψ →ₐ[AlgebraicNumbers3] Ψ).comp (L (a'.comp (ν ^ n)))) (α (T i)) =
        e (a' ((ν ^ n) (T i))) := by
      show (τ ^ (s.p ^ m) ^ n) (L (a'.comp (ν ^ n)) (α (T i))) = _
      rw [hLAlpha]; exact hTauPowFix2 _ _
    beta_reduce at hn
    rw [e1, e2, ← map_sub, hWComp] at hn
    rw [Valuation.map_sub_swap]
    exact hn.trans_lt (by norm_num)
  obtain ⟨n, hn⟩ := close.exists
  have auxiliaryValue2 : IsGaussValuation s.v η (fun i => (ν ^ n) (T i)) := by
    intro P
    rw [← MvPolynomial.comp_aeval_apply, hEtaPow]
    exact hFrame.auxiliaryValue2 P
  have indep : AlgebraicIndependent AlgebraicNumbers3 (fun i => (ν ^ n) (T i)) := by
    rw [algebraicIndependent_iff]
    intro P hP0
    by_contra hNonzero
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hNonzero
    have h := auxiliaryValue2 P
    rw [hP0, map_zero] at h
    have hle : s.v (P.coeff d) ≤ 0 :=
      (Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)).trans h.symm.le
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  exact hR F Ω s η w₀ a a' g _ (((K.dual_foundation AlgebraicNumbers3 F g T).2.2 basis).2.1 _ indep) auxiliaryValue2 ha hn f hf

end ContractingTranslationDependence

public theorem directional_rigidity_holds : DirectionalRigidityFromChangeOfDerivations := ContractingTranslationDependence.directional_rigidity_of_inputs ContractingTranslationDependence.not_gauss_of_close_embeddings ContractingTranslationDependence.convergence_extends_from_generators

end ArithmeticCore.AbelianHeights2.Semistable2
