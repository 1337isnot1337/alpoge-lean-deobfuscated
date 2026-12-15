/- Reading edition
Derives the Bombieri–Lang height bound from the Lang–Vojta bound using Gaussian rank for
regular forms and vanishing of the truncated count.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

private lemma bounded_mono154 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g')
    (hp : Bounded2 g p) :
    Bounded2 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, bounded_mono154 h hb, hz⟩

private lemma quot_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, hNonzero, he⟩ := hx
  exact ⟨a, b, bounded_mono154 h ha, bounded_mono154 h hb, hNonzero, he⟩

private lemma form_family_bounded_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ}
    {f : Fin N → P.K} (h : g ≤ g') (hf : FormsBounded2 g P T m k f) : FormsBounded2 g' P T m k f := by
  obtain ⟨⟨hM, hind, halg, hg⟩, hs, hq⟩ := hf
  exact ⟨⟨hM.trans h, hind, fun b => exceptional_mono h (halg b),
    fun j => bounded_mono154 h (hg j)⟩, hs.trans h,
    fun i => quot_of_size_mono h (hq i)⟩

private lemma is_gaussian_rank_mono {g g' : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (h : g ≤ g')
    (hf : HasBoundedGaussianWitness g P m k f) : HasBoundedGaussianWitness g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => quot_of_size_mono h (hu l), hfr⟩

private lemma add_twice_succ_sq_le_self_pow (b : ℕ) : b + 2 * (b + 1) ^ 2 ≤ (b + 2) ^ (b + 2) := by
  rcases b with _ | b
  · norm_num
  · have h3 : (b + 1 + 2) ^ 3 ≤ (b + 1 + 2) ^ (b + 1 + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    refine le_trans ?_ h3
    ring_nf
    nlinarith

private lemma trunc_count_eq_zero_of_exists_eq_one {P : Pair} (hP : ∃ j, P.g j = 1) {F : Type} [Field F]
    [NumberField F]
    (y : Fin (P.M + 1) → F) : P.truncCount2 y = 0 := by
  obtain ⟨j, hj⟩ := hP
  have hdeg : P.deg j = 0 := by
    have h1 := P.homogeneous j
    rw [hj] at h1
    exact h1.inj_right (isHomogeneous_one _ _) one_ne_zero
  unfold Pair.truncCount2
  refine div_eq_zero_iff.2 (Or.inl (finsum_eq_zero_of_forall_eq_zero fun v => ?_))
  have : IsEmpty (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine ⟨fun hWitness => ?_⟩
    obtain ⟨b, hb⟩ := hWitness j
    rw [hj, hdeg] at hb
    simp at hb
  exact finsum_of_isEmpty _

theorem bombieri_lang_of_lang_vojta : LangVojtaToBombieriLang := by
  intro hreg G G' hGG' hL g P T m f hPartitionAux hR hind F _ _ y hy
  obtain ⟨⟨hmono, hPowBound8⟩, CanMatch⟩ := hGG'
  have hAtomCount2 : ∀ b, b + 2 * (b + 1) ^ 2 ≤ G b := fun b => (add_twice_succ_sq_le_self_pow b).trans (hPowBound8 b)
  have auxiliaryBlockCompatibility : id ≤ G := fun b => le_trans (Nat.le_add_right _ _) (hAtomCount2 b)
  have hGLePow : ∀ b, G (G b) ≤ G' b := fun b =>
    le_trans (Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility (show 2 ≤ 99 by norm_num) b) (CanMatch b)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) hPartitionAux.1.1
  have hg' : ∀ d, g + 2 * (P.M + 1) ^ 2 + d ≤ G (g + d) := fun d => by
    have : (P.M + 1) ^ 2 ≤ (g + d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have := hAtomCount2 (g + d)
    omega
  have hFApplied := is_gaussian_rank_mono (show 2 * (P.M + 1) ^ 2 ≤ g + 2 * (P.M + 1) ^ 2 by omega)
    (hreg P m 0 _ f hR)
  have hPartitionStep := form_family_bounded_mono (show g ≤ g + 2 * (P.M + 1) ^ 2 by omega) hPartitionAux
  rcases hL _ P T m f hPartitionStep hFApplied hind F y hy with hE | hH
  · exact Or.inl (exceptional_mono (le_trans (hmono (by simpa using hg' 0)) (hGLePow g)) hE)
  · right
    beta_reduce at hH ⊢
    rw [trunc_count_eq_zero_of_exists_eq_one hR.1] at hH
    rw [trunc_count_eq_zero_of_exists_eq_one hR.1]
    have hLBound : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have hc : (G (g + 2 * (P.M + 1) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast (hmono (hg' _)).trans (hGLePow _)
    simp only [Nat.cast_zero, mul_zero, zero_add] at hH ⊢
    exact hH.trans (mul_le_mul_of_nonneg_right hc (by linarith))

end ArithmeticCore.EffectiveHeights
