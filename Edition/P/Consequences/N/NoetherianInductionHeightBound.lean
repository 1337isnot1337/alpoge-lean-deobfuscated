/- Reading edition
Proves by Noetherian induction on ideals of ℚ[x] that each ideal admits a nonvanishing
auxiliary polynomial with a height inequality of bounded degree and constant, then
specializes to the zero ideal.
-/

module

public import P.Consequences.C.CrossRatioSmallHeightCover

@[expose] public section

noncomputable section

namespace ArithmeticResults.HyperellipticHeights

open NumberField Module Real MvPolynomial StatementData ArithmeticResults.QuadraticModelGenusFormula

private def idealHeightBound (N k d t : ℕ) (I : Ideal (MvPolynomial (Fin N) ℚ)) (n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, DistinctNonzeroRoots e →
    VanishesOnIdeal2 I e → ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → eval x G ≠ 0 →
        ∑ i, normalizedLogHeight (invDiffVector e (x i)) ≤ exceptionalPlaceSum e x +
          1 / ((t : ℝ) + 1) * normalizedLogHeight (configurationCoordinates e x) + (log |(discr L : ℝ)| / d + C)

private lemma idealHeightBound.mono {N k d t : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)} {n C n' C' : ℕ}
    (h : idealHeightBound N k d t I n C) (hn : n ≤ n') (hC : C ≤ C') : idealHeightBound N k d t I n' C' := by
  intro L _ _ hd e he hz
  obtain ⟨G, hGNonneg, hGStep, hG⟩ := h L hd e he hz
  refine ⟨G, hGNonneg, hGStep.trans hn, fun x hx hxCond => (hG x hx hxCond).trans ?_⟩
  gcongr

private lemma ideal_height_bound_of_empty {N k d t : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)}
    (h : ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L), DistinctNonzeroRoots e → ¬ VanishesOnIdeal2 I e) :
    idealHeightBound N k d t I 0 0 :=
  fun L _ _ _ e he hz => (h L e he hz).elim

private lemma vanishes_on_sup_span {N : ℕ} {L : Type} [Field L] [CharZero L]
    {I : Ideal (MvPolynomial (Fin N) ℚ)} {f : MvPolynomial (Fin N) ℚ} {e : Fin N → L}
    (hI : VanishesOnIdeal2 I e) (hf : aeval e f = 0) : VanishesOnIdeal2 (I ⊔ Ideal.span {f}) e := by
  have hle : I ⊔ Ideal.span {f} ≤ RingHom.ker (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] L) :=
    sup_le (fun p hp => RingHom.mem_ker.2 (hI p hp))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hf))
  exact fun p hp => RingHom.mem_ker.1 (hle hp)

private lemma lt_sup_span_of_not_mem {N : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)}
    {f : MvPolynomial (Fin N) ℚ} (hf : f ∉ I) : I < I ⊔ Ideal.span {f} :=
  lt_of_le_of_ne le_sup_left fun h =>
    hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))

private lemma ideal_height_bound_step (hPL : VojtaTypeInequality sharpError) {N k d t : ℕ}
    {I : Ideal (MvPolynomial (Fin N) ℚ)} (hI : IsGenericPrime I)
    (ih : ∀ J, I < J → ∃ n C : ℕ, idealHeightBound N k d t J n C) :
    ∃ n C : ℕ, idealHeightBound N k d t I n C := by
  obtain ⟨G, C₀, ⟨μ, hμ⟩, hG⟩ := hPL N k d I hI (1 / ((t : ℝ) + 1)) (by positivity)
  obtain ⟨n, C, hBound⟩ := ih _ (lt_sup_span_of_not_mem hμ)
  refine ⟨max n G.totalDegree, max C ⌈C₀⌉₊, fun L _ _ hd e he hz => ?_⟩
  by_cases hc : aeval e (G.coeff μ) = 0
  · exact (hBound.mono (le_max_left _ _) (le_max_left _ _)) L hd e he (vanishes_on_sup_span hz hc)
  set φ := (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] L).toRingHom
  refine ⟨map φ G, fun h => hc ?_, (Finset.sup_mono (support_map_subset _ _)).trans
    (le_max_right _ _), fun x hx hxCond => ?_⟩
  · simpa [coeff_map, φ] using congrArg (fun p => p.coeff μ) h
  have hle := hG L hd e x hz he hx (by rwa [evalWithParameters, ← eval_map])
  have hC : C₀ ≤ (max C ⌈C₀⌉₊ : ℕ) :=
    (Nat.le_ceil C₀).trans (by exact_mod_cast le_max_right C ⌈C₀⌉₊)
  simp only [sharpError] at hle
  linarith

private lemma ideal_height_bound_all (hPL : VojtaTypeInequality sharpError) (N k d t : ℕ)
    (I : Ideal (MvPolynomial (Fin N) ℚ)) : ∃ n C : ℕ, idealHeightBound N k d t I n C := by
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  by_cases hI : IsGenericPrime I
  · exact ideal_height_bound_step hPL hI ih
  by_cases hfg : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I
  · obtain ⟨f, g, hfg, hf, hg⟩ := hfg
    obtain ⟨n, C, hF⟩ := ih _ (lt_sup_span_of_not_mem hf)
    obtain ⟨n', C', hG⟩ := ih _ (lt_sup_span_of_not_mem hg)
    refine ⟨max n n', max C C', fun L _ _ hd e he hz => ?_⟩
    have h0 : aeval e f * aeval e g = 0 := by simpa using hz _ hfg
    rcases mul_eq_zero.1 h0 with h | h
    · exact hF.mono (le_max_left _ _) (le_max_left _ _) L hd e he (vanishes_on_sup_span hz h)
    · exact hG.mono (le_max_right _ _) (le_max_right _ _) L hd e he (vanishes_on_sup_span hz h)
  refine ⟨0, 0, ideal_height_bound_of_empty fun L _ _ e he hz => hI ⟨?_, fun a ha => ?_,
    fun a b hab h => ?_⟩⟩
  · refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {f g} h => ?_⟩
    · simpa using hz 1 (htop ▸ Submodule.mem_top)
    · by_contra! hNonzero
      exact hfg ⟨f, g, h, hNonzero⟩
  · exact he.2 a (by simpa using hz _ ha)
  · exact he.1.ne hab (sub_eq_zero.1 (by simpa using hz _ h))

theorem noetherian_height_bound : VojtaFromSharpError := by
  intro hPL N k d t
  obtain ⟨n, C, h⟩ := ideal_height_bound_all hPL N k d t ⊥
  exact ⟨n, C, fun L _ _ hd e he => h L hd e he fun p hp => by simp [Ideal.mem_bot.1 hp]⟩

end ArithmeticResults.HyperellipticHeights
