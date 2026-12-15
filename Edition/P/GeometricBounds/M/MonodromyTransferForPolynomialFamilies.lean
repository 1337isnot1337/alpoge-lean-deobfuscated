/- Reading edition
Combines lift monodromy hypotheses with openness of polynomial separability and avoidance
of finite exceptional sets to establish a transfer result for polynomial families.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open OrderedLevels

private lemma exists_factorization_of_monic_nat_degree {d : ℕ} (b : Fin d → ℂ) (hMonic78 : (monicPolyOfCoeffs b).Monic)
    (hDegree33 : (monicPolyOfCoeffs b).natDegree = d) : ∃ y : Fin d → ℂ, monicPolyOfCoeffs b = ∏ i, (X - C (y i)) := by
  have hroots : Multiset.card (monicPolyOfCoeffs b).roots = (monicPolyOfCoeffs b).natDegree :=
    splits_iff_card_roots.1 (IsAlgClosed.splits _)
  have hlen : (monicPolyOfCoeffs b).roots.toList.length = d := by rw [Multiset.length_toList, hroots, hDegree33]
  refine ⟨fun i => (monicPolyOfCoeffs b).roots.toList.getD i 0, ?_⟩
  have key : ∀ (l : List ℂ) (n : ℕ), l.length = n →
      ∏ i : Fin n, (X - C (l.getD i 0)) = (l.map fun a => X - C a).prod := by
    intro l n h
    subst h
    rw [← Fin.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [key _ _ hlen]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hMonic78 hroots,
    ← Multiset.coe_toList (monicPolyOfCoeffs b).roots]
  rw [Multiset.map_coe, Multiset.prod_coe]

private lemma is_open_separable_monic_polynomial (hCells : monicPolynomialRootFacts) (d : ℕ) :
    IsOpen {b : Fin d → ℂ | (monicPolyOfCoeffs b).Separable} := by
  have hinj : IsOpen {y : Fin d → ℂ | Function.Injective y} := by
    have : {y : Fin d → ℂ | Function.Injective y} = ⋂ i, ⋂ j, {y | y i = y j → i = j} := by
      ext y
      simp [Function.Injective]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  refine isOpen_iff_mem_nhds.2 fun b hb => ?_
  obtain ⟨hMonic78, hDegree33, -, -, hEventually60⟩ := hCells d b
  obtain ⟨y, hy⟩ := exists_factorization_of_monic_nat_degree b hMonic78 hDegree33
  change (monicPolyOfCoeffs b).Separable at hb
  rw [hy, separable_prod_X_sub_C_iff] at hb
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hinj y hb
  filter_upwards [hEventually60 y hy δ hδ] with b' ⟨y', hy', hSep16⟩
  rw [hy', separable_prod_X_sub_C_iff]
  exact hball (by rwa [mem_ball, dist_eq_norm])

private lemma eventually_not_mem_finite_nhds_ne {s : Set ℂ} (hs : s.Finite) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ s := by
  have : ∀ᶠ w in 𝓝 z, w ∉ s \ {z} :=
    (hs.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w h1 h2
  exact fun hw => h1 ⟨hw, h2⟩

theorem family_monodromy_transfer : HomotopyInvarianceStep := by
  intro hCells hReps hDescend hContinuous hShearEstimate2 k d Q A Ω v hR H x x' g hH hnorm
    hper hPathSpec2 hx0 hRecAux2
  classical
  have hcov : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.2 A.principal.covering
  let W : Set (ℝ × ℂ) := {p | (H p).Good}
  have hWOpen : IsOpen W := by
    have : W = (fun p => (H p).2) ⁻¹' {b | (monicPolyOfCoeffs b).Separable} := by
      ext p
      exact Iff.intro (fun h => h.2) (fun h => And.intro (hnorm p) h)
    rw [this]
    exact (is_open_separable_monic_polynomial hCells (d + 2)).preimage (continuous_snd.comp hH)
  let S : ℝ → Set ℂ := fun θ => {l | (θ, l) ∈ W}
  obtain ⟨e, he, heH⟩ : ∃ e : ℝ → ℂ → Good k (d + 2), (∀ θ l (h : l ∈ S θ), e θ l = ⟨H (θ, l), h⟩) ∧
      ∀ θ θ' l, H (θ, l) = H (θ', l) → e θ l = e θ' l := by
    refine ⟨fun θ l => if h : (H (θ, l)).Good then ⟨H (θ, l), h⟩ else x 0, fun θ l h => ?_, fun θ θ' l h => ?_⟩
    · have h' : (H (θ, l)).Good := h
      simp [h']
    · simp only [h]
  have hS0 : ∀ θ, (0 : ℂ) ∈ S θ := fun θ => by
    show (H (θ, 0)).Good
    rw [← (hPathSpec2 θ).2.1]
    exact (x θ).2
  have hS1 : ∀ θ, (1 : ℂ) ∈ S θ := fun θ => by
    show (H (θ, 1)).Good
    rw [← (hPathSpec2 θ).2.2]
    exact (x' θ).2
  have hex : ∀ θ, e θ 0 = x θ := fun θ => by
    rw [he θ 0 (hS0 θ)]
    exact Subtype.ext (hPathSpec2 θ).2.1.symm
  have hex' : ∀ θ, e θ 1 = x' θ := fun θ => by
    rw [he θ 1 (hS1 θ)]
    exact Subtype.ext (hPathSpec2 θ).2.2.symm
  have hSPreconn : ∀ θ, IsPreconnected (S θ) := fun θ => by
    have : S θ = {l | ¬(H (θ, l)).Good}ᶜ := by
      ext l
      simp [S, W]
    rw [this]
    exact ((hPathSpec2 θ).1.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hEventually60 : ∀ θ z, ∀ᶠ l in 𝓝[≠] z, l ∈ S θ := fun θ z => by
    filter_upwards [eventually_not_mem_finite_nhds_ne (hPathSpec2 θ).1 z] with l hl
    show (H (θ, l)).Good
    simpa using hl
  have heContW : ContinuousOn (fun p : ℝ × ℂ => e p.1 p.2) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun p : ℝ × ℂ => e p.1 p.2) = fun p => ⟨H p.1, p.2⟩ := by
      funext p
      exact he p.1.1 p.1.2 p.2
    rw [this]
    exact (hH.comp continuous_subtype_val).subtype_mk _
  have heContS : ∀ θ, ContinuousOn (e θ) (S θ) := fun θ =>
    heContW.comp (Continuous.prodMk_right θ).continuousOn
      (fun _ hl => hl : MapsTo (fun l : ℂ => (θ, l)) (S θ) W)
  have hxc : Continuous x := continuous_induced_rng.2 <| by
    have : Subtype.val ∘ x = fun θ => H (θ, 0) := funext fun θ => (hPathSpec2 θ).2.1
    rw [this]
    exact hH.comp (Continuous.prodMk_left 0)
  have hOmegaClopen : IsClopen Ω := hR.1
  have hxMem : ∀ θ, x θ ∈ Ω := fun θ =>
    (isPreconnected_range hxc).subset_isClopen hOmegaClopen ⟨x 0, mem_range_self 0, hx0⟩ (mem_range_self θ)
  have heMem : ∀ θ, ∀ l ∈ S θ, e θ l ∈ Ω := fun θ l hl =>
    ((hSPreconn θ).image _ (heContS θ)).subset_isClopen hOmegaClopen
      ⟨e θ 0, mem_image_of_mem _ (hS0 θ), by rw [hex θ]; exact hxMem θ⟩ (mem_image_of_mem _ hl)
  have hLiftOutside : ∀ θ, ∀ z ∈ univ \ S θ, HasLocalMonodromyProperty A.G A.π (fun s => e θ (z + s)) (· = 1) := by
    intro θ z _
    obtain ⟨O, hO, hloc⟩ := hShearEstimate2 k d Q A Ω v hR (H (θ, z)) (hnorm _)
    have h1 : ∀ᶠ l in 𝓝 z, H (θ, l) ∈ O :=
      (hH.comp (Continuous.prodMk_right θ)).continuousAt.preimage_mem_nhds hO
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hEventually60 θ z))
    unfold HasLocalMonodromyProperty
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with r hr γ hCont22 hStart g' hg'
    have hdist : ∀ φ : ℝ, dist (z + circleMap 0 r φ) z = r := fun φ => by
      rw [dist_eq_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hr.1]
    have hmem : ∀ φ : ℝ, z + circleMap 0 r φ ∈ S θ := fun φ => by
      refine hb₂ ((hdist φ).trans_lt (hr.2.trans_le (min_le_right _ _))) ?_
      intro h
      have := hdist φ
      rw [h, dist_self] at this
      exact hr.1.ne this
    have hCircleCont : Continuous fun φ => e θ (z + circleMap 0 r φ) :=
      (heContS θ).comp_continuous (continuous_const.add (continuous_circleMap 0 r)) hmem
    have hl : hasLiftWithMonodromy A (fun φ => e θ (z + circleMap 0 r φ)) g' :=
      ((hReps _ A g').1 _ hCircleCont).1 γ hCont22 hStart hg'
    refine hloc _ g' (heMem θ _ (hmem 0)) (fun φ => ?_) hl
    show (e θ (z + circleMap 0 r φ)).1 ∈ O
    rw [he θ _ (hmem φ)]
    exact hb₁ ((hdist φ).trans_lt (hr.2.trans_le (min_le_left _ _)))
  obtain ⟨γ, hCont22, hStart, hGammaSpec⟩ := hRecAux2
  have hlift : ∀ θ, ∃ τ : ℂ → A.Z, ContinuousOn τ (S θ) ∧ τ 0 = γ θ ∧ ∀ s, A.π (τ s) = e θ s := by
    intro θ
    obtain ⟨-, hl⟩ := hDescend (Good k (d + 2)) A.Z A.G A.π (e θ) univ (S θ) A.principal isOpen_univ
      convex_univ (subset_univ _) (fun z _ => hEventually60 θ z) (heContS θ) (hLiftOutside θ)
    exact hl 0 (γ θ) (by rw [hStart, hex])
  choose τ hLoop hTauNonneg hLiftEq34 using hlift
  have hTauCont : Continuous fun θ => τ θ 1 :=
    hContinuous ℝ (Good k (d + 2)) A.Z A.π W (fun p => τ p.1 p.2) hcov hWOpen
      (heContW.congr fun p _ => hLiftEq34 p.1 p.2) (fun θ => ⟨hS0 θ, hS1 θ, hSPreconn θ, hLoop θ⟩)
      (by convert hCont22 using 1; funext θ; exact hTauNonneg θ)
  have hSPeriod : S (2 * Real.pi) = S 0 := by
    ext l
    show (H _).Good ↔ (H _).Good
    rw [hper]
  have hePeriod : e (2 * Real.pi) = e 0 := funext fun l => heH _ _ l (hper l)
  have huniq : τ (2 * Real.pi) 1 = g • τ 0 1 := by
    have : PreconnectedSpace (S 0) := isPreconnected_iff_preconnectedSpace.1 (hSPreconn 0)
    have h1 : Continuous fun w : S 0 => τ (2 * Real.pi) w := by
      have := hLoop (2 * Real.pi)
      rw [hSPeriod] at this
      exact continuousOn_iff_continuous_domRestrict.1 this
    have h2 : Continuous fun w : S 0 => g • τ 0 w :=
      (A.principal.cont g).comp (continuousOn_iff_continuous_domRestrict.1 (hLoop 0))
    have := hcov.eq_of_comp_eq h1 h2
      (funext fun w => by
        show A.π (τ (2 * Real.pi) w) = A.π (g • τ 0 w)
        rw [hLiftEq34, A.principal.inv, hLiftEq34, hePeriod])
      ⟨0, hS0 0⟩ (by
        show τ (2 * Real.pi) 0 = g • τ 0 0
        rw [hTauNonneg, hTauNonneg, hGammaSpec])
    exact congrFun this ⟨1, hS1 0⟩
  refine ⟨by rw [← hex' 0]; exact heMem 0 1 (hS1 0), ?_⟩
  unfold hasLiftWithMonodromy
  exact ⟨fun θ => τ θ 1, hTauCont, fun θ => by rw [hLiftEq34, hex'], huniq⟩

end ArithmeticCore.MilnorWood2.RootMonodromy
