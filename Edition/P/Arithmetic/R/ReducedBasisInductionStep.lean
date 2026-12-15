/- Reading edition
Defines the statement that every rank m module over a degree d number field has a reduced
basis with constants polynomial in the discriminant, and shows the rank can increase using
eighteen growth iterations.
-/

module
public import P.Arithmetic.A.ApproximationConstantsIterateBound
public import P.Arithmetic.F.FinalConstantIterateBound

@[expose] public section

noncomputable section

open NumberField Module
open ArithmeticCore.V.Vojta

namespace ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates

def reducedBasisAtRank (m d c : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E],
      finrank K E = m → ∀ (N : PlaceNorm K E) (M : Submodule (𝓞 K) E), M.FG → Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (u : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        IsReducedBasis N M u lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c

theorem reducedBasisAtRank.succ_rank {G : ℕ → ℕ} (hG : Good G) {m d c : ℕ} (hm : m ≤ c) (hd : d ≤ c)
    (h : reducedBasisAtRank m d c) : reducedBasisAtRank (m + 1) d (G^[18] c) := by
  have hdc := hd
  have hmCopy := hm
  have hc' := h
  have hdLeIter : d ≤ G^[6] c := hG.of_le2 6 hdc
  have hmLeIter : m ≤ G^[6] c := hG.of_le2 6 hmCopy
  have hcLeIter : c ≤ G^[6] c := hG.of_le2 6 le_rfl
  unfold reducedBasisAtRank at hc' ⊢
  intro K _ _ hd E _ _ _ _ _ hE N M hFG hFinrank
  have hD := one_le_abs_discr2 K
  set D : ℝ := ((discr K).natAbs : ℝ) with hDDef
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
  obtain ⟨f, hfM, hfNeZero, lam, hLamBound, hFlatBound, hLamMin⟩ :=
    exists_minimal_vector bounded_denominators K E N M hFG hFinrank hnt
  obtain ⟨I, I₁, hIMem, hI₁, hnorm, hint⟩ := coefficient_ideal_exists bounded_denominators K E M f hFG hfM hfNeZero
  obtain ⟨hBoundFst, hBoundSnd⟩ :=
    minimal_vector_ideal_bounds minkowski_ideal_point K E N M f lam I I₁ hfNeZero hLamBound hIMem hnorm hFlatBound hLamMin
  obtain ⟨N', hNSpec, hTwoLe⟩ := quotient_norm_exists K E N f
  have hQuotRank : finrank K (E ⧸ Submodule.span K {f}) = m := by
    have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
    rw [finrank_span_singleton hfNeZero, hE] at h1
    omega
  have hImageFG : (quotientLattice M f).FG := hFG.map _
  have hSpanTop :
      Submodule.span K (quotientLattice M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
    have hcoe : (quotientLattice M f : Set (E ⧸ Submodule.span K {f})) =
        (Submodule.span K {f}).mkQ '' (M : Set E) := by
      simp [quotientLattice]
    rw [hcoe, Submodule.span_image, hFinrank, Submodule.map_top, Submodule.range_mkQ]
  obtain ⟨ι, hι, b', alpha, I', C', hReduction, hOneLeCPrime, hIndexLe, hOutputSpec⟩ :=
    hc' K hd (E ⧸ Submodule.span K {f}) hQuotRank N' (quotientLattice M f) hImageFG hSpanTop
  obtain ⟨hFirstProp, hLamEq, hLamProp, hint', hIntegralBound, hLamBound2⟩ := hReduction
  obtain ⟨κ, hKappaLe, hCeilBound, hSpanAux, hAAux⟩ := approximation_constants_iterate hG (i := 0) (b := c) K (by rw [hd]; exact hdc)
  rw [hd] at hAAux
  have hcard : Fintype.card ι = m := by
    rw [← hQuotRank, Module.finrank_eq_card_basis b']
  obtain ⟨b, hBaseCoordNeZero, hbPrime, hbMem, hEmbeddingBound⟩ := lifted_basis_exists K E N M f κ N' b' hSpanAux hfM hfNeZero hTwoLe hFirstProp
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
  have hLamLe : ∀ a, lam ≤ 8 * Q * C' * alpha a := by
    intro a
    have hbaMem : b (some a) ∈ M := hbMem _
    have hsn : b (some a) ∉ Submodule.span K {f} := by
      intro hmem
      have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [hbPrime a] at this
      exact b'.ne_zero a this
    choose t ht using fun w => hTwoLe w (b (some a))
    obtain ⟨w, hw⟩ := exists_place_offset_lower_bound K E N M Q f lam hAAux hfM hFlatBound hLamMin (b (some a)) hbaMem hsn t
    have ht := ht w
    rw [hbPrime a] at ht
    have hIntBound2 := (hIntegralBound a w).2
    have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    nlinarith
  have hCPrimeNonneg : (0 : ℝ) ≤ C' := by linarith
  have hKappaNonneg : (0 : ℝ) ≤ κ := by linarith
  set C'' : ℝ := (2 + 8 * (Q : ℝ) * κ) * C' with hC''
  have hOneLeC2 : 1 ≤ C'' := by
    have : (0 : ℝ) ≤ 8 * (Q : ℝ) * κ := by positivity
    nlinarith
  have hlift : ∀ a w, N.toFun w (b (some a)) ≤ C'' * alpha a := by
    intro a w
    have h1 := hEmbeddingBound a w
    have h2 := (hIntegralBound a w).2
    have h3 := hFlatBound w
    have h4 := hLamLe a
    have hla := hLamEq a
    calc N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := h1
      _ ≤ 2 * (C' * alpha a) + κ * lam := by gcongr
      _ ≤ 2 * (C' * alpha a) + κ * (8 * Q * C' * alpha a) := by gcongr
      _ = C'' * alpha a := by rw [hC'']; ring
  set δ : ℝ := 2 ^ d * D with hδ
  have hδ1 : 1 ≤ δ := by
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  rw [hd] at hBoundFst hBoundSnd
  subst hBaseCoordNeZero
  have hBasisBound := lifted_coordinate_bounds K E N b N' b' alpha lam δ C' C'' hNSpec hbPrime hLamEq hLamBound hCPrimeNonneg (by linarith)
    hLamBound2 hBoundSnd hlift
  have hIntegralLe := lifted_denominator_bound K E M b b' I₁ I' hbMem hbPrime (fun a ha => hint a ((hIMem a).2 ha)) hint'
  rw [hcard] at hBasisBound
  set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with hCEq
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hDeltaLeC : δ ≤ C := by
    have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
    nlinarith
  have hOneLeC : 1 ≤ C := le_trans hδ1 hDeltaLeC
  have hCProdLe : ∀ a : ι, C' * C'' ≤ C := by
    intro a
    have hm1 : (1 : ℝ) ≤ m := by
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
      rw [hcard] at this
      exact_mod_cast this
    have h1 : C' * C'' ≤ (m : ℝ) * C' * C'' := by
      have : 0 ≤ C' * C'' := by positivity
      nlinarith
    have h2 : (m : ℝ) * C' * C'' ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    linarith
  have hCPrimeLeC : ∀ a : ι, C' ≤ C := fun a => by nlinarith [hCProdLe a]
  have hC2LeC : ∀ a : ι, C'' ≤ C := fun a => by nlinarith [hCProdLe a]
  have hN := N.nonneg2
  have hcs := final_constant_le_iterate hG (i := 6) (boundVal := G^[6] c) hdLeIter hmLeIter le_rfl hcLeIter
    (Int.natAbs_pos.mpr (discr_ne_zero K)) hKappaLe hCeilBound hOneLeCPrime hOutputSpec
  refine ⟨Option ι, inferInstance, b, fun o => o.elim lam alpha, I₁ * I', C,
    ⟨hbMem, ?_, ?_, ?_, ?_, ?_⟩, hOneLeC, ?_, ?_⟩
  · rintro (_ | a)
    · exact hLamBound
    · exact hLamEq a
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · exact hIntegralLe
  · rintro (_ | a) w
    · refine ⟨?_, ?_⟩
      · change lam / C ≤ N.toFun w (b none)
        rw [div_le_iff₀ (by linarith)]
        have h1 := hBoundSnd w
        have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
          mul_le_mul_of_nonneg_right hDeltaLeC (hN _ _)
        linarith
      · change N.toFun w (b none) ≤ C * lam
        have h1 := hFlatBound w
        have h2 : lam ≤ C * lam := le_mul_of_one_le_left hLamBound.le hOneLeC
        linarith
    · refine ⟨?_, ?_⟩
      · change alpha a / C ≤ N.toFun w (b (some a))
        have h1 := (hIntegralBound a w).1
        have h2 := hNSpec w (b (some a))
        rw [hbPrime a] at h2
        have h3 : alpha a / C ≤ alpha a / C' :=
          div_le_div_of_nonneg_left (hLamEq a).le (by linarith) (hCPrimeLeC a)
        linarith
      · change N.toFun w (b (some a)) ≤ C * alpha a
        exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (hC2LeC a) (hLamEq a).le)
  · rintro (_ | a) w s
    · exact (hBasisBound w s).1
    · change w (b.repr s (some a)) ≤ C * N.toFun w s / alpha a
      have h1 := (hBasisBound w s).2 a
      have h2 : C' * N.toFun w s / alpha a ≤ C * N.toFun w s / alpha a :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hCPrimeLeC a) (hN w s)) (hLamEq a).le
      linarith
  · have h := hcs.2
    have hI1Nonneg : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
    have hIPrimeNonneg : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
    rw [Nat.cast_mul]
    exact le_trans (mul_le_mul hBoundFst hIndexLe hIPrimeNonneg (by positivity)) h
  · have h := hcs.1
    exact h

end ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates
