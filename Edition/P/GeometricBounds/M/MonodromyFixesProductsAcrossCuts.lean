/- Reading edition
Proves that transport along a continuous path whose roots avoid a vertical line fixes both
the full ordered product and the product left of that line.
-/

import P.GeometricBounds.M.MonodromyStepInterface

open Filter Topology

namespace ArithmeticCore.MilnorWood2.RootMonodromy

variable {d : ℕ}

private noncomputable def indicesLeftOfCut (R : RootTrackingData d) (a : ℝ) (b : SeparableCoeffs d) : Finset (Fin d) :=
  {i | (R.y b i).re < a}

private lemma mem_left_of_cut_of_lt (R : RootTrackingData d) (a : ℝ) (b : SeparableCoeffs d) {p q : Fin d}
    (hp : p ∈ indicesLeftOfCut R a b) (hqp : q < p) : q ∈ indicesLeftOfCut R a b := by
  simp only [indicesLeftOfCut, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have h := (Prod.Lex.lt_iff' (α := ℝ) (β := ℝ)).1 (R.sorted b hqp)
  exact lt_of_le_of_lt h.1 hp

private lemma initial_segments_eq_of_card_eq {S T : Finset (Fin d)}
    (hS : ∀ p ∈ S, ∀ q, q < p → q ∈ S) (hT : ∀ p ∈ T, ∀ q, q < p → q ∈ T)
    (hc : S.card = T.card) : S = T := by
  have hTotal : S ⊆ T ∨ T ⊆ S := by
    by_contra h
    simp only [not_or, Finset.not_subset] at h
    obtain ⟨⟨s, hsS, hsNotT⟩, ⟨t, htT, htS⟩⟩ := h
    rcases lt_trichotomy s t with hst | rfl | htSpec
    · exact hsNotT (hT t htT s hst)
    · exact hsNotT htT
    · exact htS (hS s hsS t htSpec)
  rcases hTotal with h | h
  · exact Finset.eq_of_subset_of_card_le h hc.ge
  · exact (Finset.eq_of_subset_of_card_le h hc.le).symm

private lemma eventually_map_indices_left_of_cut (R : RootTrackingData d) (x : ℝ → SeparableCoeffs d) (a : ℝ)
    (hx : Continuous x) (ha : ∀ θ i, (R.y (x θ) i).re ≠ a) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝 θ, (indicesLeftOfCut R a (x θ)).map (R.π (x θ) (x θ')).toEmbedding =
      indicesLeftOfCut R a (x θ') := by
  have hi : ∀ i, ∀ᶠ θ' in 𝓝 θ,
      ((R.y (x θ) i).re < a ↔ (R.y (x θ') (R.π (x θ) (x θ') i)).re < a) := by
    intro i
    have ht : Tendsto (fun θ' => (R.y (x θ') (R.π (x θ) (x θ') i)).re) (𝓝 θ)
        (𝓝 (R.y (x θ) i).re) :=
      (Complex.continuous_re.tendsto _).comp ((R.hLocalCompat2 (x θ) i).comp (hx.tendsto θ))
    rcases (ha θ i).lt_or_gt with h | h
    · filter_upwards [ht.eventually_lt_const h] with θ' h'
      exact iff_of_true h h'
    · filter_upwards [ht.eventually_const_lt h] with θ' h'
      exact iff_of_false (not_lt.2 h.le) (not_lt.2 h'.le)
  filter_upwards [Filter.eventually_all.2 hi] with θ' h
  ext j
  rw [Finset.mem_map_equiv]
  simp only [indicesLeftOfCut, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h, Equiv.apply_symm_apply]

private lemma indices_left_of_cut_constant (R : RootTrackingData d) (x : ℝ → SeparableCoeffs d) (a : ℝ)
    (hx : Continuous x) (ha : ∀ θ i, (R.y (x θ) i).re ≠ a) (θ : ℝ) :
    indicesLeftOfCut R a (x θ) = indicesLeftOfCut R a (x 0) := by
  have hlc : IsLocallyConstant fun θ => indicesLeftOfCut R a (x θ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    filter_upwards [eventually_map_indices_left_of_cut R x a hx ha θ] with θ' h
    refine initial_segments_eq_of_card_eq (fun p hp q hq => mem_left_of_cut_of_lt R a _ hp hq)
      (fun p hp q hq => mem_left_of_cut_of_lt R a _ hp hq) ?_
    rw [← h, Finset.card_map]
  exact hlc.apply_eq_of_preconnectedSpace θ 0

private lemma transport_fixes_of_locally_fixed (R : RootTrackingData d) (x : ℝ → SeparableCoeffs d) (f : ℝ → MulAut (Order.InvolutionGroup d))
    (c : Order.InvolutionGroup d) (hf : isLocallyTransported R.K x f) (h0 : f 0 = 1)
    (hK : ∀ θ, ∀ᶠ θ' in 𝓝 θ, R.K (x θ) (x θ') c = c) (θ : ℝ) : f θ c = c := by
  have hlc : IsLocallyConstant fun θ => (f θ c = c) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    filter_upwards [hf θ, hK θ] with θ' h1 h2
    rw [h1, MulAut.mul_apply]
    exact propext ⟨fun h => (R.K _ _).injective (h.trans h2.symm), fun h => by rw [h, h2]⟩
  have := hlc.apply_eq_of_preconnectedSpace θ 0
  rw [this, h0]
  rfl

theorem monodromy_fixes_cut_products : MonodromyFixesSplits := by
  intro d R x a g hx ha hg
  obtain ⟨f, hf, h0, h2π⟩ := hg
  subst h2π
  refine ⟨transport_fixes_of_locally_fixed R x f _ hf h0 (fun θ => Filter.Eventually.of_forall fun θ' => ?_) _,
    transport_fixes_of_locally_fixed R x f _ hf h0 (fun θ => ?_) _⟩
  · rw [R.low _ _ Finset.univ (fun p _ q hq => absurd (Finset.mem_univ q) hq),
      Finset.map_univ_equiv]
  · filter_upwards [eventually_map_indices_left_of_cut R x a hx ha θ] with θ' h
    have hθ := indices_left_of_cut_constant R x a hx ha θ
    have hRe := indices_left_of_cut_constant R x a hx ha θ'
    have e : ({i | (R.y (x 0) i).re < a} : Finset (Fin d)) = indicesLeftOfCut R a (x θ) := hθ.symm
    rw [e, R.low _ _ _ (fun p hp q hq hqp => absurd (mem_left_of_cut_of_lt R a _ hp hqp) hq), h,
      hRe, hθ]

end ArithmeticCore.MilnorWood2.RootMonodromy
