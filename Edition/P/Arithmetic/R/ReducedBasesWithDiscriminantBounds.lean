/- Reading edition
Combines approximation, ideal, quotient norm, and lifting estimates to obtain reduced
bases with constants bounded polynomially in the absolute field discriminant for fixed
dimensions.
-/

module
public import P.Arithmetic.R.ReducedBasisComponentStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates

open NumberField Module
open scoped nonZeroDivisors

theorem PlaceNorm.nonneg2 {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E]
    [Module K E] (N : PlaceNorm K E) (w : InfinitePlace K) (s : E) : 0 ≤ N.toFun w s := by
  have h0 : N.toFun w 0 = 0 := by
    have := N.smul w 0 0
    simpa using this
  have hneg : N.toFun w (-s) = N.toFun w s := by
    have h1 : w (-1 : K) = 1 := by rw [← InfinitePlace.norm_embedding_eq]; simp
    have := N.smul w (-1) s
    rw [h1, one_mul, neg_one_smul] at this
    exact this
  have := N.add_le w s (-s)
  rw [add_neg_cancel, h0, hneg] at this
  linarith

theorem one_le_abs_discr2 (K : Type*) [Field K] [NumberField K] :
    (1 : ℝ) ≤ ((discr K).natAbs : ℝ) := by
  have : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  exact_mod_cast this

theorem approximation_constants_of_primitive (hP : smallPrimitiveElement) (hR : powerBasisInterpolation)
    (hW : integralApproxFromPrimitive) (hA : dirichletApproxFromPrimitive)
    (hS : residueRepsFromApprox) (hC : geometricSumPolyBound) : approximationConstantsExist := by
  choose c hc using hC
  refine ⟨c, fun K _ _ => ?_⟩
  obtain ⟨θ, hθ, hH⟩ := hP K
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hW' := hW hR K θ _ hθ hH
  refine ⟨1 + ∑ i ∈ Finset.range (finrank ℚ K),
    ((2 : ℝ) ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)) ^ i, ?_, ?_, hW',
    hA hR K θ _ hθ hH, hS K _ hW'⟩
  · have : 0 ≤ ∑ i ∈ Finset.range (finrank ℚ K),
        ((2 : ℝ) ^ (finrank ℚ K + 1) * ((discr K).natAbs : ℝ)) ^ i :=
      Finset.sum_nonneg fun i _ => by positivity
    linarith
  · exact hc (finrank ℚ K) _ hD

theorem reduced_basis_fixed_dimension (hMinkowski : minkowskiIdealPoint) (hApprox67 : approximationConstantsExist) (hCD : boundedDenominators)
    (hShortVector : ApproximateShortestVectorPrinciple) (hCoeffIdeal : coefficientIdealExists) (hMinimalVector : minimalVectorIdealBound) (hQuotientNorm : quotientNormExists)
    (hOffsetLower : offsetLowerBound) (hLiftedBasis : BoundedQuotientBasisLifting) (hLiftedCoordBound : liftedCoordinateBound) (hIntAux : liftedDenominatorBound)
    (hCS : finalConstantBound) (m : ℕ) : ∀ d : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K],
      finrank ℚ K = d → ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E], finrank K E = m →
      ∀ (N : PlaceNorm K E) (M : Submodule (𝓞 K) E), M.FG →
      Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        IsReducedBasis N M b lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c := by
  obtain ⟨cardBound, hCardFun⟩ := hApprox67
  induction m with
  | zero =>
    intro d
    refine ⟨1, fun K _ _ _ E _ _ _ _ _ hE N M _ _ => ?_⟩
    have hD := one_le_abs_discr2 K
    refine ⟨Fin 0, inferInstance, Module.finBasisOfFinrankEq K E hE, fun _ => 1, 1, 1,
      ⟨fun a => a.elim0, fun a => a.elim0, le_rfl, fun _ _ a => a.elim0, fun a => a.elim0,
        fun a => a.elim0⟩, le_rfl, ?_, ?_⟩ <;> simpa using hD
  | succ m ih =>
    intro d
    obtain ⟨c', hc'⟩ := ih d
    obtain ⟨c, hc⟩ := hCS d m (cardBound d) c'
    refine ⟨c, fun K _ _ hd E _ _ _ _ _ hE N M hFG hSpanTop22 => ?_⟩
    have hD := one_le_abs_discr2 K
    set D : ℝ := ((discr K).natAbs : ℝ) with hDDef
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
    obtain ⟨f, hfM, hfIntegral, lam, hWeightPos11, hFlatBound, hSemisimple⟩ := hShortVector hCD K E N M hFG hSpanTop22 hnt
    obtain ⟨I, I₁, hISub, hI₁, hnorm, hint⟩ := hCoeffIdeal hCD K E M f hFG hfM hfIntegral
    obtain ⟨hNormLe, hIntBound2⟩ := hMinimalVector hMinkowski K E N M f lam I I₁ hfIntegral hWeightPos11 hISub hnorm hFlatBound hSemisimple
    obtain ⟨N', hNSub, hNormInvLe⟩ := hQuotientNorm K E N f
    have hQuotRank : finrank K (E ⧸ Submodule.span K {f}) = m := by
      have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
      rw [finrank_span_singleton hfIntegral, hE] at h1
      omega
    have hImageFG : (quotientLattice M f).FG := hFG.map _
    have hSpanTop :
        Submodule.span K (quotientLattice M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
      have hcoe : (quotientLattice M f : Set (E ⧸ Submodule.span K {f})) =
          (Submodule.span K {f}).mkQ '' (M : Set E) := by
        simp [quotientLattice]
      rw [hcoe, Submodule.span_image, hSpanTop22, Submodule.map_top, Submodule.range_mkQ]
    obtain ⟨ι, hι, b', alpha, I', C', hReduction, hOneLeCPrime, hIndexLe, hOutputSpec⟩ :=
      hc' K hd (E ⧸ Submodule.span K {f}) hQuotRank N' (quotientLattice M f) hImageFG hSpanTop
    obtain ⟨hFirstProp, hLamEq, hLamProp, hint', hIntegralBound, hLamBound2⟩ := hReduction
    obtain ⟨κ, hKappaCard, hKappaLin, hSpanAux, hKappaSpan, -⟩ := hCardFun K
    rw [hd] at hKappaLin hKappaSpan
    have hcard : Fintype.card ι = m := by
      rw [← hQuotRank, Module.finrank_eq_card_basis b']
    obtain ⟨b, hBaseCoordNe, hbSpan, hBasisProp2, hbBound⟩ := hLiftedBasis K E N M f κ N' b' hSpanAux hfM hfIntegral hNormInvLe hFirstProp
    set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
    have hLamLe : ∀ a, lam ≤ 8 * Q * C' * alpha a := by
      intro a
      have hbaMem : b (some a) ∈ M := hBasisProp2 _
      have hsn : b (some a) ∉ Submodule.span K {f} := by
        intro hmem
        have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hmem
        rw [hbSpan a] at this
        exact b'.ne_zero a this
      choose t ht using fun w => hNormInvLe w (b (some a))
      obtain ⟨w, hw⟩ := hOffsetLower K E N M Q f lam hKappaSpan hfM hFlatBound hSemisimple (b (some a)) hbaMem hsn t
      have ht := ht w
      rw [hbSpan a] at ht
      have hIntBound3 := (hIntegralBound a w).2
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
      have h1 := hbBound a w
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
    rw [hd] at hNormLe hIntBound2
    subst hBaseCoordNe
    have hCoordBound18 := hLiftedCoordBound K E N b N' b' alpha lam δ C' C'' hNSub hbSpan hLamEq hWeightPos11 hCPrimeNonneg (by linarith)
      hLamBound2 hIntBound2 hlift
    have hIdealIncl := hIntAux K E M b b' I₁ I' hBasisProp2 hbSpan (fun a ha => hint a ((hISub a).2 ha)) hint'
    rw [hcard] at hCoordBound18
    set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with hCEq
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hDeltaLeC : δ ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    have hOneLeC17 : 1 ≤ C := le_trans hδ1 hDeltaLeC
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
    refine ⟨Option ι, inferInstance, b, fun o => o.elim lam alpha, I₁ * I', C,
      ⟨hBasisProp2, ?_, ?_, ?_, ?_, ?_⟩, hOneLeC17, ?_, ?_⟩
    · rintro (_ | a)
      · exact hWeightPos11
      · exact hLamEq a
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · exact hIdealIncl
    · rintro (_ | a) w
      · refine ⟨?_, ?_⟩
        · change lam / C ≤ N.toFun w (b none)
          rw [div_le_iff₀ (by linarith)]
          have h1 := hIntBound2 w
          have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
            mul_le_mul_of_nonneg_right hDeltaLeC (hN _ _)
          linarith
        · change N.toFun w (b none) ≤ C * lam
          have h1 := hFlatBound w
          have h2 : lam ≤ C * lam := le_mul_of_one_le_left hWeightPos11.le hOneLeC17
          linarith
      · refine ⟨?_, ?_⟩
        · change alpha a / C ≤ N.toFun w (b (some a))
          have h1 := (hIntegralBound a w).1
          have h2 := hNSub w (b (some a))
          rw [hbSpan a] at h2
          have h3 : alpha a / C ≤ alpha a / C' :=
            div_le_div_of_nonneg_left (hLamEq a).le (by linarith) (hCPrimeLeC a)
          linarith
        · change N.toFun w (b (some a)) ≤ C * alpha a
          exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (hC2LeC a) (hLamEq a).le)
    · rintro (_ | a) w s
      · exact (hCoordBound18 w s).1
      · change w (b.repr s (some a)) ≤ C * N.toFun w s / alpha a
        have h1 := (hCoordBound18 w s).2 a
        have h2 : C' * N.toFun w s / alpha a ≤ C * N.toFun w s / alpha a :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hCPrimeLeC a) (hN w s)) (hLamEq a).le
        linarith
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' hKappaCard hKappaLin hOneLeCPrime
        hOutputSpec).2
      have hI1Nonneg : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
      have hIPrimeNonneg : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
      rw [Nat.cast_mul]
      exact le_trans (mul_le_mul hNormLe hIndexLe hIPrimeNonneg (by positivity)) h
    · have h := (hc ((discr K).natAbs) (Int.natAbs_pos.mpr (discr_ne_zero K)) κ C' hKappaCard hKappaLin hOneLeCPrime
        hOutputSpec).1
      exact h

theorem reduced_basis_of_auxiliary_bounds (hMinkowski : minkowskiIdealPoint) (hApprox67 : approximationConstantsExist) (hCD : boundedDenominators)
    (hShortVector : ApproximateShortestVectorPrinciple) (hCoeffIdeal : coefficientIdealExists) (hMinimalVector : minimalVectorIdealBound) (hQuotientNorm : quotientNormExists)
    (hOffsetLower : offsetLowerBound) (hLiftedBasis : BoundedQuotientBasisLifting) (hLiftedCoordBound : liftedCoordinateBound) (hIntAux : liftedDenominatorBound)
    (hCS : finalConstantBound) : DiscriminantBoundedLatticeBasis := by
  have hMainResult := reduced_basis_fixed_dimension hMinkowski hApprox67 hCD hShortVector hCoeffIdeal hMinimalVector hQuotientNorm hOffsetLower hLiftedBasis hLiftedCoordBound hIntAux hCS
  choose c hc using hMainResult
  refine ⟨fun m d => c m d ^ 2 + 2 * c m d, fun K _ _ E _ _ _ _ _ N M hFG hSpanTop22 => ?_⟩
  have hD := one_le_abs_discr2 K
  obtain ⟨ι, hι, b, lam, N₀, C, hLamProp2, hOneLeC17, hN₀, hC⟩ :=
    hc (finrank K E) (finrank ℚ K) K rfl E rfl N M hFG hSpanTop22
  obtain ⟨hBasisProp2, hWeightPos11, hIdealBound, hint, hBoundAux, hCoordBound18⟩ := hLamProp2
  have hcard : Fintype.card ι = finrank K E := (Module.finrank_eq_card_basis b).symm
  let e : ι ≃ Fin (finrank K E) := Fintype.equivFinOfCardEq hcard
  set c₀ := c (finrank K E) (finrank ℚ K)
  have hDiscBound : (c₀ : ℝ) * ((discr K).natAbs : ℝ) ^ c₀ ≤
      ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
    have h1 : (c₀ : ℝ) ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by
      have : c₀ ≤ c₀ ^ 2 + 2 * c₀ := by nlinarith
      exact_mod_cast this
    have h2 : ((discr K).natAbs : ℝ) ^ c₀ ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
      pow_le_pow_right₀ hD (by nlinarith)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  refine ⟨b.reindex e, fun a => C * lam (e.symm a), N₀, C ^ 2, fun a => ?_, fun a => ?_,
    by omega, fun s hs a => ?_, fun a w => ?_, fun a w s => ?_, le_trans hN₀ hDiscBound, ?_⟩
  · rw [Basis.reindex_apply]; exact hBasisProp2 _
  · exact mul_pos (by linarith) (hWeightPos11 _)
  · rw [Basis.repr_reindex_apply]; exact hint s hs _
  · rw [Basis.reindex_apply]; exact (hBoundAux _ w).2
  · rw [Basis.repr_reindex_apply]
    have h := hCoordBound18 (e.symm a) w s
    have hl := hWeightPos11 (e.symm a)
    rw [le_div_iff₀ hl] at h
    have hCNonneg : (0 : ℝ) ≤ C := by linarith
    calc w (b.repr s (e.symm a)) * (C * lam (e.symm a))
        = C * (w (b.repr s (e.symm a)) * lam (e.symm a)) := by ring
      _ ≤ C * (C * N.toFun w s) := mul_le_mul_of_nonneg_left h hCNonneg
      _ = C ^ 2 * N.toFun w s := by ring
  · have hCNonneg : (0 : ℝ) ≤ C := by linarith
    have h1 : C ^ 2 ≤ ((c₀ : ℝ) *     ((discr K).natAbs : ℝ) ^ c₀) ^ 2 := pow_le_pow_left₀ hCNonneg hC 2
    have h2 : ((c₀ : ℝ) * ((discr     K).natAbs : ℝ) ^ c₀) ^ 2 ≤
        ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ)   * ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) := by
      rw [mul_pow, ← pow_mul]
      have h3 : ((c₀ : ℝ)) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by push_cast; nlinarith
      have h4 : ((discr K).natAbs     : ℝ) ^ (c₀ * 2) ≤ ((discr K).natAbs : ℝ) ^ (c₀ ^ 2 + 2 * c₀) :=
        pow_le_pow_right₀ hD (by nlinarith)
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    exact le_trans h1 h2

end ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates
