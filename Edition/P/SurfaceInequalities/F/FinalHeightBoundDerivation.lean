/- Reading edition
Combines node identities and local invariants to bound the weighted node sum, transfers
local tau height bounds into genus-dependent bounds, and derives the admissible bounds,
finiteness and existence conclusions.
-/

import P.SurfaceInequalities.D.DerivationChartsAndLatticeInputs

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurveData IsLocalRing

theorem node_sum_height_bound_proof : FinalNodeInput := by
  intro hN hL hl F E _ _ _ _ _ C C' p 𝒳 f i hp hf h hh
  have fin := (hN E _ C' 𝒳 f i hf.1).2
  have hFinite : ∀ P : HeightOneSpectrum (𝓞 E), Finite (Node2 f P.asIdeal) := fun P =>
    .of_injective _ (sigma_mk_injective (β := fun P : PrimeSpectrum (𝓞 E) => Node2 f P.asIdeal) (i := ⟨_, P.isPrime⟩))
  have hS : {P : HeightOneSpectrum (𝓞 E) | Nonempty (Node2 f P.asIdeal)}.Finite :=
    ((Set.finite_range fun x : Σ P : PrimeSpectrum (𝓞 E), Node2 f P.asIdeal => x.1.asIdeal).preimage
      (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext).subset
        fun P ⟨q⟩ => ⟨⟨⟨_, P.isPrime⟩, q⟩, rfl⟩
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos), nodeSum2, finsum_eq_sum_of_support_subset (s := hS.toFinset) _
    fun P hP => by_contra fun e => hP (have := not_nonempty_iff.1 fun c => e (hS.mem_toFinset.2 c); finsum_of_isEmpty _)]
  convert hh E C' p hS.toFinset (fun P => ∑ᶠ q : Node2 f P.asIdeal, q.1.2) hp fun l _ => ?_ using 2 with P
  · have := Fintype.ofFinite (Node2 f P.asIdeal)
    simp only [finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.sum_mul]
  obtain ⟨𝒴, g, j, e, h1, h2⟩ := hl E C' 𝒳 f i l hf
  refine ((hL E C' l).2.2.2 _).2 ⟨𝒴, g, j, h1, ?_⟩
  have := Fintype.ofFinite (Node2 f l.asIdeal)
  have := (hN E _ C' 𝒴 g j h1.1).2
  have : Finite (Node2 g (maximalIdeal _)) := .of_injective _ (sigma_mk_injective
    (β := fun P : PrimeSpectrum (LocalData l) => Node2 g P.asIdeal) (i := ⟨maximalIdeal _, inferInstance⟩))
  have := Fintype.ofFinite (Node2 g (maximalIdeal _))
  simp only [finsum_eq_sum_of_fintype, ← h2]
  rw [← Finset.sum_map Finset.univ e fun q => q.1.2]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem height_bound_transfer_proof (hD : DegreeFormula) (hR : RankEq2) (hL : LocalInvariantIdentities) (hδ : NodeSumHeightBound) : HeightBoundTransfer := by
  rintro hF g d ε A hg h F E _ _ _ _ _ C C' p 𝒳 f i hp hd rfl hf n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f1 f2 hκ rfl hΔ hN
  obtain ⟨hScaledBound, hTagCapacity, hFirstIndexCard, hConstructionCost⟩ := h F C Δ N hd rfl hΔ hN
  have hk : κ ≤ degree3 C 2 - degree3 C 1 := by
    obtain ⟨r1, r2⟩ := hR F E C C' p 𝒳 f i hp hf.1 hg
    have h1 : n₁ ≤ n₂ := by rw [← f1.rank, ← f2.rank, r1, r2 2 le_rfl]; omega
    have h2 : (n₁ : ℝ) * (1 : ℕ) / 2 ≤ n₂ * (2 : ℕ) / 2 := by
      have : (n₁ : ℝ) ≤ n₂ := Nat.cast_le.2 h1
      have : (0 : ℝ) ≤ n₂ := Nat.cast_nonneg _
      push_cast; linarith
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.log_nonneg
      (show (1 : ℝ) ≤ (2 : NNReal) by norm_num))) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
    rw [hD F E C C' p 𝒳 f i hp hf.1 2 n₂ ξ₂ s₂ t₂ 2 two_pos f2 two_pos,
      hD F E C C' p 𝒳 f i hp hf.1 1 n₁ ξ₁ s₁ t₁ 2 one_pos f1 two_pos]
    linarith
  simp only [← (hL F C _).1, ← (hL F C _).2.1 hg]
  exact ⟨(hF F C).1, hk.trans hScaledBound, hδ F E C C' p 𝒳 f i hp hf _ hTagCapacity, hk.trans hFirstIndexCard, hδ F E C C' p 𝒳 f i hp hf _ hConstructionCost⟩

theorem AmpleSingularMassSumBound.mono {F : Type} [Field F] [NumberField F] {C : SmoothCurveData F} {a b : ℝ} (h : AmpleSingularMassSumBound C a)
    (e : a ≤ b) : AmpleSingularMassSumBound C b := fun E _ _ _ C' p S n h1 h2 =>
  (h E C' p S n h1 h2).trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _))

theorem main_conclusions_proof (hS : HeightBoundTransfer) (hL : LocalInvariantIdentities) : MainConclusions2 := by
  intro hF h1 h2 h3 h4 h5 hStep
  refine ⟨fun g d ε hg hε => ?_, fun F _ _ g m hg hm => ?_, fun m => ?_⟩
  · obtain ⟨A1, a1⟩ := h1 g d ε hg hε
    obtain ⟨A2, a2⟩ := h3 g d ε hg hε
    obtain ⟨constA, a3⟩ := h2 g d ε hg hε
    obtain ⟨derivConst, hDerivBound⟩ := h4 g d ε hg hε
    refine ⟨|A1| + |A2| + |constA| + |derivConst|, hS hF g d ε _ hg fun F _ _ C Δ N hd hC hΔ hN => ?_⟩
    obtain rfl : N = _ := funext hN
    have hs : ∀ φ : HeightOneSpectrum (𝓞 F) → ℝ, ∑ᶠ (l) (_ : nodeSupport2 C l ≠ 0), φ l = ∑ l ∈ (hF F C).1.toFinset, φ l :=
      fun φ => finsum_mem_eq_finite_toFinset_sum φ (hF F C).1
    have hG : C.IsGoodOutside2 (hF F C).1.toFinset := fun l hl => ((hF F C).2 l).1 (by simpa using hl)
    have := le_abs_self A1
    have := le_abs_self A2
    have := le_abs_self constA
    have := le_abs_self derivConst
    have := abs_nonneg A1
    have := abs_nonneg A2
    have := abs_nonneg constA
    have := abs_nonneg derivConst
    refine ⟨(a1 F C hd hC).trans (by rw [hΔ]; linarith), AmpleSingularMassSumBound.mono (a2 F C _ _ hd hC hG rfl) ?_,
      (a3 F C hd hC).trans (by rw [hΔ]; linarith), AmpleSingularMassSumBound.mono (hDerivBound F C _ _ hd hC hG rfl) ?_⟩
    · rw [hs, hΔ]
      linarith
    · simp only [hs, hΔ, add_mul _ ε, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      linarith
  · simpa only [(hL F _ _).1, (hL F _ _).2.2.1] using h5 F g m hg hm
  · obtain ⟨C, l, c1, c2, hConstSpec, -⟩ := hStep (m + 1) m.succ_pos
    obtain ⟨𝒳, f, i, hFSpec, hISpec⟩ := ((hL ℚ C l).2.2.1 _).1 hConstSpec
    exact ⟨C, l, c1, (hL ℚ C l).1 ▸ c2, 𝒳, f, i, hFSpec, fun q => m.le_succ.trans (hISpec q)⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
