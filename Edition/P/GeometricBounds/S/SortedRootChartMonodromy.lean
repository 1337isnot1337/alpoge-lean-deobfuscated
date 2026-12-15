/- Reading edition
Builds a root chart for separable monic polynomials by sorting roots lexicographically and
matching nearby roots via minimum separation, proving that matchings preserve inversions
so the lift is multiplicative.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Polynomial Equiv

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open _root_.ArithmeticCore.MilnorWood2.Order

variable {d : ℕ}

private def lexKey2 (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

private theorem lex_key_injective : Function.Injective lexKey2 := by
  intro z w h
  simp only [lexKey2, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact Complex.ext h.1 h.2

private def rootList (b : Fin d → ℂ) (i : Fin d) : ℂ := (monicPolyOfCoeffs b).roots.toList.getD i 0

private theorem root_list_length (hR : monicPolynomialRootFacts) (b : Fin d → ℂ) : (monicPolyOfCoeffs b).roots.toList.length = d := by
  obtain ⟨-, hDegEq27, -⟩ := hR d b
  rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hDegEq27]

private theorem monic_eq_prod_root_list (hR : monicPolynomialRootFacts) (b : Fin d → ℂ) :
    monicPolyOfCoeffs b = ∏ i, (X - C (rootList b i)) := by
  obtain ⟨rootBound, hDegEq27, -⟩ := hR d b
  have hl := root_list_length hR b
  have hcard : (monicPolyOfCoeffs b).roots.card = (monicPolyOfCoeffs b).natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
  calc monicPolyOfCoeffs b = ((monicPolyOfCoeffs b).roots.map fun a => X - C a).prod :=
        (prod_multiset_X_sub_C_of_monic_of_roots_card_eq rootBound hcard).symm
    _ = (((monicPolyOfCoeffs b).roots.toList.map fun a => X - C a)).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    _ = ∏ i, (X - C (rootList b i)) := by
        rw [← Fin.prod_univ_getElem]
        refine Fintype.prod_equiv (finCongr (by simp [hl])) _ _ fun i => ?_
        have hi : (i : ℕ) < (monicPolyOfCoeffs b).roots.toList.length := by simpa using i.2
        simp [rootList, List.getElem?_eq_getElem hi]

private theorem root_list_injective (hR : monicPolynomialRootFacts) (b : SeparableCoeffs d) : Function.Injective (rootList b.1) := by
  intro i j h
  have hl := root_list_length hR b.1
  have hn : ((monicPolyOfCoeffs b.1).roots.toList).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.coe_toList]
    exact nodup_roots b.2
  have hi : (i : ℕ) < (monicPolyOfCoeffs b.1).roots.toList.length := by rw [hl]; exact i.2
  have hj : (j : ℕ) < (monicPolyOfCoeffs b.1).roots.toList.length := by rw [hl]; exact j.2
  simp only [rootList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at h
  exact Fin.ext (hn.getElem_inj_iff.mp h)

private def sortedRoots (b : SeparableCoeffs d) (i : Fin d) : ℂ :=
  rootList b.1 (Tuple.sort (fun j => lexKey2 (rootList b.1 j)) i)

private theorem monic_eq_prod_sorted_roots (hR : monicPolynomialRootFacts) (b : SeparableCoeffs d) : monicPolyOfCoeffs b.1 = ∏ i, (X - C (sortedRoots b i)) := by
  rw [monic_eq_prod_root_list hR b.1]
  exact (Equiv.prod_comp _ fun i => X - C (rootList b.1 i)).symm

private theorem sorted_roots_strict_mono (hR : monicPolynomialRootFacts) (b : SeparableCoeffs d) :
    StrictMono fun i => toLex ((sortedRoots b i).re, (sortedRoots b i).im) := by
  have hm := Tuple.monotone_sort fun j => lexKey2 (rootList b.1 j)
  exact hm.strictMono_of_injective
    (lex_key_injective.comp ((root_list_injective hR b).comp (Tuple.sort _).injective))

private theorem sorted_roots_injective (hR : monicPolynomialRootFacts) (b : SeparableCoeffs d) : Function.Injective (sortedRoots b) :=
  (root_list_injective hR b).comp (Tuple.sort _).injective

private theorem exists_perm_sorted_roots (hR : monicPolynomialRootFacts) (b : SeparableCoeffs d) (a : Fin d → ℂ)
    (h : monicPolyOfCoeffs b.1 = ∏ i, (X - C (a i))) : ∃ σ : Perm (Fin d), ∀ i, sortedRoots b (σ i) = a i := by
  have key : ∀ c : Fin d → ℂ, (∏ i, (X - C (c i))).roots = Finset.univ.val.map c := by
    intro c
    rw [Finset.prod_eq_multiset_prod, show (fun i => X - C (c i)) = (fun a => X - C a) ∘ c from rfl,
      ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hroots : Finset.univ.val.map a = Finset.univ.val.map (sortedRoots b) := by
    rw [← key, ← key, ← h, ← monic_eq_prod_sorted_roots hR b]
  have hmem : ∀ i, ∃ j, sortedRoots b j = a i := fun i => by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    rw [hroots, Multiset.mem_map] at this
    obtain ⟨j, -, hj⟩ := this
    exact ⟨j, hj⟩
  choose τ hτ using hmem
  have hsurj : Function.Surjective τ := fun j => by
    have : sortedRoots b j ∈ Finset.univ.val.map a := by
      rw [hroots]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp this
    exact ⟨i, sorted_roots_injective hR b (by rw [hτ, hi])⟩
  exact ⟨Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, hτ⟩

open Classical in
private def minSeparation (z : Fin d → ℂ) : ℝ :=
  if h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ then h.choose else 1

private theorem min_separation_spec {z : Fin d → ℂ} (hz : Function.Injective z) :
    0 < minSeparation z ∧ ∀ p r, p ≠ r → minSeparation z ≤ ‖z p - z r‖ := by
  have h : ∃ δ : ℝ, 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
    have hEventually65 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ p r, p ≠ r → δ ≤ ‖z p - z r‖ := by
      have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := eventually_mem_nhdsWithin
      refine hδ.and ?_
      simp only [eventually_all]
      intro p r hpr
      have hpos : 0 < ‖z p - z r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hpr))
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with δ hδ using hδ.le
    exact hEventually65.exists
  simp only [minSeparation, h, ↓reduceDIte]
  exact h.choose_spec

private def IsCloseMatching (z z' : Fin d → ℂ) (ε : ℝ) (σ : Perm (Fin d)) : Prop := ∀ p, ‖z' (σ p) - z p‖ < ε

private theorem close_matching_unique {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ τ : Perm (Fin d)}
    (hσ : IsCloseMatching z z' (minSeparation z / 3) σ) (hτ : IsCloseMatching z z' (minSeparation z / 3) τ) : σ = τ := by
  ext p
  by_contra hNonzero
  set r := σ.symm (τ p)
  have hr : σ r = τ p := σ.apply_symm_apply _
  have hrp : p ≠ r := fun h => hNonzero (by rw [← hr, ← h])
  obtain ⟨hpos, hle⟩ := min_separation_spec hz
  have h₁ := hσ r
  have h₂ := hτ p
  rw [hr] at h₁
  have := hle p r hrp
  have h₃ : ‖z p - z r‖ ≤ ‖z' (τ p) - z r‖ + ‖z' (τ p) - z p‖ := by
    calc ‖z p - z r‖ = ‖(z' (τ p) - z r) - (z' (τ p) - z p)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

open Classical in
private def closeMatching (z z' : Fin d → ℂ) : Perm (Fin d) :=
  if h : ∃ σ, IsCloseMatching z z' (minSeparation z / 3) σ then h.choose else 1

private theorem close_matching_eq {z z' : Fin d → ℂ} (hz : Function.Injective z) {σ : Perm (Fin d)}
    (hσ : IsCloseMatching z z' (minSeparation z / 3) σ) : closeMatching z z' = σ := by
  have h : ∃ σ, IsCloseMatching z z' (minSeparation z / 3) σ := ⟨σ, hσ⟩
  simp only [closeMatching, h, ↓reduceDIte]
  exact close_matching_unique hz h.choose_spec hσ

private theorem tendsto_matched_root (hR : monicPolynomialRootFacts) (b : SeparableCoeffs d) (p : Fin d) :
    Tendsto (fun b' => sortedRoots b' (closeMatching (sortedRoots b) (sortedRoots b') p)) (𝓝 b) (𝓝 (sortedRoots b p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨hpos, -⟩ := min_separation_spec (sorted_roots_injective hR b)
  have hδ : 0 < min ε (minSeparation (sortedRoots b) / 3) := lt_min hε (by linarith)
  have hEventually65 := ((hR d b.1).2.2.2.2 (sortedRoots b) (monic_eq_prod_sorted_roots hR b) _ hδ)
  filter_upwards [(continuous_subtype_val.tendsto b).eventually hEventually65] with b' ⟨a, ha, hna⟩
  obtain ⟨σ, hσ⟩ := exists_perm_sorted_roots hR b' a ha
  have hClose : ∀ q, ‖sortedRoots b' (σ q) - sortedRoots b q‖ < min ε (minSeparation (sortedRoots b) / 3) := fun q => by
    rw [hσ]
    exact lt_of_le_of_lt (norm_le_pi_norm (a - sortedRoots b) q) hna
  have hm : closeMatching (sortedRoots b) (sortedRoots b') = σ :=
    close_matching_eq (sorted_roots_injective hR b) fun q => (hClose q).trans_le (min_le_right _ _)
  rw [hm, dist_eq_norm]
  exact (hClose p).trans_le (min_le_left _ _)

private def SameOrdering (z w : Fin d → ℂ) : Prop :=
  ∀ p q, ((z p).re < (z q).re → (w p).re < (w q).re) ∧ ((z p).im < (z q).im → (w p).im < (w q).im)

private theorem eventually_preserves_order (hR : monicPolynomialRootFacts) (b : SeparableCoeffs d) :
    ∀ᶠ b' in 𝓝 b, SameOrdering (sortedRoots b) fun p => sortedRoots b' (closeMatching (sortedRoots b) (sortedRoots b') p) := by
  have ht := tendsto_matched_root hR b
  have hReLim : ∀ p, Tendsto (fun b' => (sortedRoots b' (closeMatching (sortedRoots b) (sortedRoots b') p)).re) (𝓝 b)
      (𝓝 (sortedRoots b p).re) := fun p => (Complex.continuous_re.tendsto _).comp (ht p)
  have hImLim : ∀ p, Tendsto (fun b' => (sortedRoots b' (closeMatching (sortedRoots b) (sortedRoots b') p)).im) (𝓝 b)
      (𝓝 (sortedRoots b p).im) := fun p => (Complex.continuous_im.tendsto _).comp (ht p)
  unfold SameOrdering
  simp only [eventually_all]
  intro p q
  refine Eventually.and ?_ ?_
  · by_cases h : (sortedRoots b p).re < (sortedRoots b q).re
    · filter_upwards [(hReLim p).eventually_lt (hReLim q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h
  · by_cases h : (sortedRoots b p).im < (sortedRoots b q).im
    · filter_upwards [(hImLim p).eventually_lt (hImLim q) h] with b' h' _ using h'
    · exact Eventually.of_forall fun _ h' => absurd h' h

private theorem eventually_close_matching (hR : monicPolynomialRootFacts) (b : SeparableCoeffs d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b' in 𝓝 b, IsCloseMatching (sortedRoots b) (sortedRoots b') ε (closeMatching (sortedRoots b) (sortedRoots b')) := by
  unfold IsCloseMatching
  simp only [eventually_all]
  intro p
  have := (Metric.tendsto_nhds.mp (tendsto_matched_root hR b p)) ε hε
  simpa only [dist_eq_norm] using this

private theorem matchings_preserve_inversions (hR : monicPolynomialRootFacts) {b b' b'' : SeparableCoeffs d}
    (h₁ : SameOrdering (sortedRoots b) fun p => sortedRoots b' (closeMatching (sortedRoots b) (sortedRoots b') p))
    (h₂ : SameOrdering (sortedRoots b') fun p => sortedRoots b'' (closeMatching (sortedRoots b') (sortedRoots b'') p)) :
    PreservesInversions (closeMatching (sortedRoots b) (sortedRoots b')) (closeMatching (sortedRoots b') (sortedRoots b'')) := by
  intro p q hpq hqp
  have key : ∀ (c : SeparableCoeffs d) (i j : Fin d), i < j ↔
      (sortedRoots c i).re < (sortedRoots c j).re ∨ (sortedRoots c i).re = (sortedRoots c j).re ∧ (sortedRoots c i).im < (sortedRoots c j).im :=
    fun c i j => ((sorted_roots_strict_mono hR c).lt_iff_lt).symm.trans Prod.Lex.toLex_lt_toLex
  rw [key b] at hpq
  rw [key b'] at hqp
  rw [key b'']
  rcases hpq with h | ⟨-, h⟩
  · have := (h₁ p q).1 h
    rcases hqp with h' | ⟨h', -⟩ <;> linarith
  · have := (h₁ p q).2 h
    rcases hqp with h' | ⟨-, h'⟩
    · exact Or.inl ((h₂ _ _).1 h')
    · linarith

private theorem lift_one_of_mul {lift : Perm (Fin d) → MulAut (Order.InvolutionGroup d)}
    (hmul : ∀ π π', PreservesInversions π π' → lift (π' * π) = lift π' * lift π) : lift 1 = 1 := by
  have h := hmul 1 1 fun p q hpq hqp => absurd hqp (by simpa using hpq.le)
  rw [mul_one] at h
  exact left_eq_mul.mp h

theorem root_chart_exists_holds : RootChartStep := by
  intro hL hR d
  obtain ⟨lift, hlift, hmul, hLiftSpec⟩ := hL d
  refine ⟨⟨sortedRoots, fun b b' => closeMatching (sortedRoots b) (sortedRoots b'),
    fun b b' => lift (closeMatching (sortedRoots b) (sortedRoots b')), monic_eq_prod_sorted_roots hR, sorted_roots_strict_mono hR,
    tendsto_matched_root hR, ⟨fun b => ?_, fun b => ?_⟩, fun b b' => hlift _, fun b b' P hP => hLiftSpec _ P hP⟩⟩
  · have h1 : closeMatching (sortedRoots b) (sortedRoots b) = 1 :=
      close_matching_eq (sorted_roots_injective hR b) fun p => by simpa using (min_separation_spec (sorted_roots_injective hR b)).1
    simp only [h1, lift_one_of_mul hmul]
  · have hε : 0 < minSeparation (sortedRoots b) / 6 := by linarith [(min_separation_spec (sorted_roots_injective hR b)).1]
    filter_upwards [eventually_close_matching hR b hε, eventually_preserves_order     hR b] with b' m₁ k₁
    filter_upwards [eventually_close_matching hR b' hε,            eventually_preserves_order hR b'] with b'' m₂ k₂
    have hm : closeMatching (sortedRoots b) (sortedRoots b'')  =
        closeMatching (sortedRoots b') (sortedRoots b'') * closeMatching (sortedRoots b) (sortedRoots b') := by
      refine close_matching_eq (sorted_roots_injective hR b)              fun p => ?_
      have e₁ := m₁ p
      have e₂ := m₂ (closeMatching (sortedRoots b) (sortedRoots b') p)
      have := norm_sub_le_of_le e₂.le e₁.le
      simp only [Perm.mul_apply]
      calc _ = ‖(sortedRoots b'' (closeMatching (sortedRoots   b') (sortedRoots b'') (closeMatching (sortedRoots b) (sortedRoots b') p)) -
              sortedRoots b' (closeMatching (sortedRoots b)    (sortedRoots b') p)) +
            (sortedRoots b' (closeMatching (sortedRoots b) (sortedRoots b') p) - sortedRoots b p)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ < minSeparation (sortedRoots b) / 6 + minSeparation (sortedRoots b) / 6 := add_lt_add e₂ e₁
        _ = _ := by ring
    simp only [hm, hmul _ _ (matchings_preserve_inversions hR k₁       k₂)]

end ArithmeticCore.MilnorWood2.RootMonodromy
