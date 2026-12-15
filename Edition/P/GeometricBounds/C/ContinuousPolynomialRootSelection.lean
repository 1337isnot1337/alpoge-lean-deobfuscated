/- Reading edition
Uses the free properly discontinuous symmetric-group action on tuples of distinct complex
roots to prove continuous root selection on open convex sets and uniqueness up to
permutation on preconnected sets.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Polynomial

namespace ArithmeticCore.MilnorWood2.RootMonodromy.ContinuousRootSelection

attribute [local instance] arrowAction

private lemma injective_of_separable_prod_linear {d : ℕ} {y : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable) : Function.Injective y := by
  have hroots : (∏ i, (X - C (y i))).roots = Finset.univ.val.map y := by
    rw [Finset.prod_eq_multiset_prod,
      show (fun i => X - C (y i)) = (fun a : ℂ => X - C a) ∘ y from rfl, ← Multiset.map_map,
      roots_multiset_prod_X_sub_C]
  have hnd := nodup_roots hsep
  rw [hroots, Fin.univ_val_map, Multiset.coe_nodup] at hnd
  exact List.nodup_ofFn.mp hnd

private lemma exists_perm_of_separable_prod_eq {d : ℕ} {y z : Fin d → ℂ}
    (hsep : (∏ i, (X - C (y i))).Separable)
    (h : ∏ i, (X - C (y i)) = ∏ i, (X - C (z i))) : ∃ σ : Equiv.Perm (Fin d), z = y ∘ σ := by
  have hy := injective_of_separable_prod_linear hsep
  have hz := injective_of_separable_prod_linear (h ▸ hsep)
  have hmem : ∀ i, ∃ j, y j = z i := by
    intro i
    have h0 : (∏ j, (X - C (z j))).eval (z i) = 0 := by
      rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [← h, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    simp only [eval_sub, eval_X, eval_C] at hj
    exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  choose τ hτ using hmem
  have hτi : Function.Injective τ := fun i i' hii' => hz (by rw [← hτ, ← hτ, hii'])
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτi), ?_⟩
  funext i
  simp [hτ]

private lemma exists_monic_polynomial_factorization {d : ℕ} (hRootFacts : monicPolynomialRootFacts) (b : Fin d → ℂ) :
    ∃ y : Fin d → ℂ, monicPolyOfCoeffs b = ∏ i, (X - C (y i)) := by
  obtain ⟨hMonic, hRelation, -⟩ := hRootFacts d b
  have hProdRoots := (IsAlgClosed.splits (monicPolyOfCoeffs b)).eq_prod_roots_of_monic hMonic
  have hcard : Multiset.card (monicPolyOfCoeffs b).roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hRelation]
  obtain ⟨l, hl⟩ := Quot.exists_rep (monicPolyOfCoeffs b).roots
  have hlen : l.length = d := by rw [← hcard, ← hl]; rfl
  subst hlen
  refine ⟨l.get, ?_⟩
  rw [Finset.prod_eq_multiset_prod,
    show (fun i => X - C (l.get i)) = (fun a : ℂ => X - C a) ∘ l.get from rfl, ← Multiset.map_map,
    Fin.univ_val_map, List.ofFn_get, hProdRoots]
  congr
  exact hl.symm

private theorem continuousConstSMul_perm_roots (d : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ => continuous_pi fun _ => continuous_apply _⟩

private theorem properlyDiscontinuousSMul_perm_roots (d : ℕ) :
    ProperlyDiscontinuousSMul (Equiv.Perm (Fin d)) (Fin d → ℂ) :=
  ⟨fun _ _ => Set.toFinite _⟩

attribute [local instance] continuousConstSMul_perm_roots properlyDiscontinuousSMul_perm_roots

private lemma stabilizer_perm_eq_bot_of_injective {d : ℕ} {y : Fin d → ℂ} (hy : Function.Injective y) :
    MulAction.stabilizer (Equiv.Perm (Fin d)) y = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
  rw [MulAction.mem_stabilizer_iff] at hσ
  have hinv : σ⁻¹ = 1 := Equiv.ext fun i => hy (congrFun hσ i)
  exact inv_eq_one.mp hinv

private lemma comp_perm_mem_orbit {d : ℕ} (y : Fin d → ℂ) (σ : Equiv.Perm (Fin d)) :
    y ∘ σ ∈ MulAction.orbit (Equiv.Perm (Fin d)) y :=
  ⟨σ⁻¹, funext fun i => show y ((σ⁻¹)⁻¹ • i) = y (σ i) by rw [inv_inv]; rfl⟩

theorem exists_continuousOn_roots_of_convex (hRootFacts : monicPolynomialRootFacts) {d : ℕ} {Ω : Set ℂ} (hOmegaPreconn : Convex ℝ Ω)
    (hOmegaOpen4 : IsOpen Ω) {c : ℂ → Fin d → ℂ} (hc : ContinuousOn c Ω)
    (hsep : ∀ w ∈ Ω, (monicPolyOfCoeffs (c w)).Separable) :
    ∃ F : ℂ → Fin d → ℂ, ContinuousOn F Ω ∧ ∀ w ∈ Ω, monicPolyOfCoeffs (c w) = ∏ i, (X - C (F w i)) := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | hNonzero
  · exact ⟨0, continuousOn_empty _, fun _ h => h.elim⟩
  choose r hr using fun w => exists_monic_polynomial_factorization hRootFacts (c w)
  have hSepRoots : ∀ w ∈ Ω, (∏ i, (X - C (r w i))).Separable := fun w hw => hr w ▸ hsep w hw
  let p : (Fin d → ℂ) → Quotient (MulAction.orbitRel (Equiv.Perm (Fin d)) (Fin d → ℂ)) :=
    Quotient.mk _
  have hp : Continuous p := continuous_quotient_mk'
  have hCovering := isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := Equiv.Perm (Fin d))
    (E := Fin d → ℂ)
  have : ContractibleSpace Ω := hOmegaPreconn.contractibleSpace hNonzero
  have : LocallyPathConnectedSpace Ω := hOmegaOpen4.locallyPathConnectedSpace
  have hγ : Continuous fun w : Ω => p (r w) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    intro U hU
    rw [Filter.mem_map]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hp.continuousAt.preimage_mem_nhds hU)
    have hRootCont := (hRootFacts d (c w)).2.2.2.2 (r w) (hr w) δ hδ
    have hcCont : ContinuousAt (fun w' : Ω => c w') w :=
      (hc.continuousAt (hOmegaOpen4.mem_nhds w.2)).comp continuous_subtype_val.continuousAt
    filter_upwards [hcCont.eventually hRootCont] with w' ⟨y', hy', hdist⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_separable_prod_eq (hSepRoots w' w'.2) ((hr w').symm.trans hy')
    have hpy : p (r w') = p y' := by
      rw [hσ]; exact (Quotient.sound (comp_perm_mem_orbit _ σ)).symm
    rw [Set.mem_preimage, hpy]
    exact hball (by rwa [Metric.mem_ball, dist_eq_norm])
  obtain ⟨w₀, hw₀⟩ := hNonzero
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hCovering.existsUnique_continuousMap_lifts ⟨_, hγ⟩ (a₀ := ⟨w₀, hw₀⟩)
    (e₀ := r w₀) rfl fun w =>
      ⟨r w, stabilizer_perm_eq_bot_of_injective (injective_of_separable_prod_linear (hSepRoots w w.2)), rfl⟩
  refine ⟨fun w => if h : w ∈ Ω then F ⟨w, h⟩ else 0, ?_, fun w hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext w
    simp [Set.domRestrict]
  · have hRootEq : p (F ⟨w, hw⟩) = p (r w) := congrFun hF ⟨w, hw⟩
    obtain ⟨σ, hσ⟩ := Quotient.exact hRootEq
    simp only [hw, ↓reduceDIte, ← hσ]
    rw [hr w]
    exact (Equiv.prod_comp σ⁻¹ fun i => X - C (r w i)).symm

theorem exists_perm_roots_eq_of_preconnected {d : ℕ} {Ω : Set ℂ} (hOmegaPreconn : IsPreconnected Ω)
    {c F G : ℂ → Fin d → ℂ} (hF : ContinuousOn F Ω) (hG : ContinuousOn G Ω)
    (hsep : ∀ w ∈ Ω, (monicPolyOfCoeffs (c w)).Separable)
    (hFc : ∀ w ∈ Ω, monicPolyOfCoeffs (c w) = ∏ i, (X - C (F w i)))
    (hGFactor3 : ∀ w ∈ Ω, monicPolyOfCoeffs (c w) = ∏ i, (X - C (G w i))) :
    ∃ σ : Equiv.Perm (Fin d), ∀ w ∈ Ω, G w = F w ∘ σ := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨1, fun _ h => h.elim⟩
  have hSeparable : ∀ w ∈ Ω, (∏ i, (X - C (F w i))).Separable := fun w hw => hFc w hw ▸ hsep w hw
  have hPermExists : ∀ w ∈ Ω, ∃ σ : Equiv.Perm (Fin d), G w = F w ∘ σ := fun w hw =>
    exists_perm_of_separable_prod_eq (hSeparable w hw) ((hFc w hw).symm.trans (hGFactor3 w hw))
  let U : Equiv.Perm (Fin d) → Set ℂ := fun τ => {w | ∀ᶠ w' in 𝓝 w, w' ∈ Ω → G w' = F w' ∘ τ}
  have hUo : ∀ τ, IsOpen (U τ) := fun τ => isOpen_setOfPred_eventually_nhds
  have hcover : ∀ w ∈ Ω, ∃ τ, w ∈ U τ := by
    intro w hw
    obtain ⟨τ, hτ⟩ := hPermExists w hw
    refine ⟨τ, ?_⟩
    have hinj := injective_of_separable_prod_linear (hSeparable w hw)
    have hOtherPermsNe : ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → ∀ᶠ w' in 𝓝[Ω] w, G w' ≠ F w' ∘ τ' := by
      intro τ' hNonzero
      have hlim : Tendsto (fun w' => G w' - F w' ∘ τ') (𝓝[Ω] w) (𝓝 (G w - F w ∘ τ')) :=
        (hG w hw).sub
          (((continuous_pi fun i => continuous_apply (τ' i)).continuousAt).tendsto.comp (hF w hw))
      have hDiffNe : G w - F w ∘ τ' ≠ 0 := by
        rw [sub_ne_zero, hτ]
        intro heq
        exact hNonzero (Equiv.ext fun i => hinj (congrFun heq i)).symm
      filter_upwards [hlim.eventually_ne hDiffNe] with w' hw' heq
      exact hw' (by rw [heq, sub_self])
    have hEventuallyUniq : ∀ᶠ w' in 𝓝[Ω] w, ∀ τ' : Equiv.Perm (Fin d), τ' ≠ τ → G w' ≠ F w' ∘ τ' :=
      Filter.eventually_all.2 fun τ' => by
        by_cases h : τ' = τ
        · exact Filter.Eventually.of_forall fun _ h' => (h' h).elim
        · filter_upwards [hOtherPermsNe τ' h] with w' hw' _ using hw'
    rw [eventually_nhdsWithin_iff] at hEventuallyUniq
    filter_upwards [hEventuallyUniq] with w' hw' hTauMem14
    obtain ⟨τ', hτ'⟩ := hPermExists w' hTauMem14
    by_cases h : τ' = τ
    · rw [hτ', h]
    · exact (hw' hTauMem14 τ' h hτ').elim
  have huniq : ∀ w ∈ Ω, ∀ τ τ', w ∈ U τ → w ∈ U τ' → τ = τ' := by
    intro w hw τ τ' h h'
    have hinj := injective_of_separable_prod_linear (hSeparable w hw)
    exact Equiv.ext fun i => hinj (congrFun ((h.self_of_nhds hw).symm.trans (h'.self_of_nhds hw)) i)
  obtain ⟨τ₀, hTau0Spec⟩ := hcover w₀ hw₀
  refine ⟨τ₀, fun w hw => ?_⟩
  have hAllInU : ∀ w ∈ Ω, w ∈ U τ₀ := by
    by_contra hBadCard
    push Not at hBadCard
    obtain ⟨w₁, hw₁, hTauZeroNotMem⟩ := hBadCard
    obtain ⟨τ₁, hτ₁⟩ := hcover w₁ hw₁
    have hNonzero : τ₁ ≠ τ₀ := fun h => hTauZeroNotMem (h ▸ hτ₁)
    have hsub : Ω ⊆ U τ₀ ∪ ⋃ τ ∈ {τ | τ ≠ τ₀}, U τ := by
      intro w hw
      obtain ⟨τ, hτ⟩ := hcover w hw
      by_cases h : τ = τ₀
      · exact Or.inl (h ▸ hτ)
      · exact Or.inr (mem_biUnion h hτ)
    obtain ⟨w, hw, hwUnion, hwv⟩ := hOmegaPreconn (U τ₀) (⋃ τ ∈ {τ | τ ≠ τ₀}, U τ) (hUo τ₀)
      (isOpen_biUnion fun τ _ => hUo τ) hsub ⟨w₀, hw₀, hTau0Spec⟩ ⟨w₁, hw₁, mem_biUnion hNonzero hτ₁⟩
    obtain ⟨τ, hτ, hwMem⟩ := mem_iUnion₂.mp hwv
    exact hτ (huniq w hw τ τ₀ hwMem hwUnion)
  exact (hAllInU w hw).self_of_nhds hw

end ArithmeticCore.MilnorWood2.RootMonodromy.ContinuousRootSelection
