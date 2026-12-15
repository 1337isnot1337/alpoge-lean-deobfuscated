/- Reading edition
Relates positivity of vanishing order to valuation below one, and derives a ramification
estimate at primes where Fricke function values for two j-invariants are congruent under a
matrix of determinant one.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.T.TorsionInertiaAndLocalOrderBounds
public import P.Consequences.M.ModularReductionValuationEstimate
public import P.Consequences.L.LocalApproximationBoundAtSpecialJValues
public import P.Consequences.N.NormalizedValuationsInNumberFieldTowers

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma valuation_lt_one_of_order_pos {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (h : 0 < projectiveVanishingOrder v x) : v.valuation F x < 1 := by
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    simp [projectiveVanishingOrder, h0] at h
  unfold projectiveVanishingOrder at h
  rw [← WithZero.log_lt_log h0 one_ne_zero, WithZero.log_one]
  omega

private lemma order_pos_of_valuation_lt_one {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < projectiveVanishingOrder v x := by
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  unfold projectiveVanishingOrder
  omega

private lemma projective_vanishing_order_neg {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (x : F) : projectiveVanishingOrder v (-x) = projectiveVanishingOrder v x := by
  simp [projectiveVanishingOrder, Valuation.map_neg]

private lemma valuation_nat_cast_le_one {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact v.map_add_le ih (by simp)

theorem relative_ramification_bound {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = modularJ (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = frickeFunction k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (hComp41 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : CompatibleTorsionBasis L M W p κ ζ) (hJEq11 : jInv2 W = j 0) (γ₀ : SL(2, ℤ)) (hDetNe65 : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (hModular6 : ∀ c : ℕ, c = 0 ∨ c = 1728 → ContainsEllipticModularValues κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (hLocalForm2 : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (modularJ (ofComplex z) - modularJ (τ 1)) ^ e * H z)
    (ρ : M') (hρ : κ' ρ = H (τ 1)) (hRhoNonneg22 : ρ ≠ 0) (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (h₁ : LiesAbovePrime2 w' w'') (h₂ : LiesAbovePrime2 w'' w) (g : ℝ)
    (hw : projectiveVanishingOrder w (6 * p : L) = 0 ∧ 0 ≤ projectiveVanishingOrder w (j 0) ∧ 0 < g ∧ g ≤ projectiveVanishingOrder w (j 0 - j 1) ∧
      (∀ c : L, c = 0 ∨ c = 1728 → 0 < projectiveVanishingOrder w (j 0 - c) → g ≤ projectiveVanishingOrder w (j 0 - c)) ∧
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
        ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    ((relativeRamificationIndex (F := M) w' * relativeRamificationIndex (F := L) w'' : ℕ) : ℝ) * ⌈g⌉₊ *
      ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) ≤ projectiveVanishingOrder w' ρ := by
  obtain ⟨hOrderWSixP, hOrderJNonneg, hg, hGMul, hBotMem, S, hS, hTraceHeight, hXi⟩ := hw
  subst hκ'
  subst hComp41
  set K := κ'.fieldRange with hKDef
  obtain ⟨v', hvSpec, hv'⟩ := exists_normalized_extension_valuation κ' w'' w' h₁
  let f : L →+* K := κ'.rangeRestrictField.comp ((algebraMap M M').comp (algebraMap L M))
  have hfe : ∀ (x : L) (y : ℂ) (hy : y ∈ K), (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y →
      (⟨y, hy⟩ : K) = f x := fun x y hy h => Subtype.ext h.symm
  have hMemK : ∀ y : ℂ, ∀ x : L, (κ'.comp (algebraMap M M')).comp (algebraMap L M) x = y → y ∈ K :=
    fun y x h => h ▸ ⟨algebraMap M M' (algebraMap L M x), rfl⟩
  set e₂ := relativeRamificationIndex (F := L) w'' with heTwoDef
  set e₁ := relativeRamificationIndex (F := M) w' with heOneDef
  have he₂ : 0 < e₂ := w''.asIdeal.ramificationIdx_pos (𝓞 L)
  have he₁ : 0 < e₁ := w'.asIdeal.ramificationIdx_pos (𝓞 M)
  have hvf : ∀ x : L, x ≠ 0 → v' (f x) = (2 : ℝ≥0) ^ (-((e₂ : ℝ) * projectiveVanishingOrder w x)) := by
    intro x hx
    have h := hvSpec (algebraMap L M x) ((_root_.map_ne_zero _).2 hx)
    rw [vanishing_order_algebraMap_eq_mul_ramification h₂] at h
    refine h.trans ?_
    rw [← NNReal.rpow_intCast]
    push_cast
    rfl
  have hOrderLeMap : ∀ (x : L) (n : ℕ), (n : ℤ) ≤ projectiveVanishingOrder w x →
      v' (f x) ≤ (2 : ℝ≥0) ^ (-((e₂ : ℝ) * n)) := by
    intro x n hn
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (n : ℝ) ≤ projectiveVanishingOrder w x := by exact_mod_cast hn
    exact neg_le_neg (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _))
  have hMapLtOne : ∀ x : L, w.valuation L x < 1 → v' (f x) < 1 := by
    intro x hx1
    by_cases hx : x = 0
    · simp [hx]
    rw [hvf x hx]
    apply NNReal.rpow_lt_one_of_one_lt_of_neg one_lt_two
    have h1 : (0 : ℝ) < projectiveVanishingOrder w x := by exact_mod_cast order_pos_of_valuation_lt_one hx hx1
    have h2 : (0 : ℝ) < e₂ := by exact_mod_cast he₂
    exact neg_neg_of_pos (mul_pos h2 h1)
  have hceil : ∀ o : ℤ, g ≤ o → ((⌈g⌉₊ : ℕ) : ℤ) ≤ o := by
    intro o ho
    have h1 := Nat.ceil_lt_add_one hg.le
    have h2 : (((⌈g⌉₊ : ℕ) : ℤ) : ℝ) < ((o + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast h2)
  set ε : ℝ≥0 := (2 : ℝ≥0) ^ (-((e₂ : ℝ) * ⌈g⌉₊)) with hEpsDef
  have hε : 0 < ε := NNReal.rpow_pos two_pos
  have hEpsLe : ε ≤ 1 := by
    rw [hEpsDef, ← NNReal.rpow_zero 2]
    apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
    have : (0 : ℝ) ≤ (e₂ : ℝ) * ⌈g⌉₊ := by positivity
    linarith
  have hj0Mem : modularJ (τ 0) ∈ K := hMemK _ _ (hτ 0).1
  have hj₁ : modularJ (τ 1) ∈ K := hMemK _ _ (hτ 1).1
  have hFricke0Mem : ∀ k a, frickeFunction k p a (τ 0) ∈ K := fun k a => hMemK _ _ ((hτ 0).2.2.2 k a)
  have hFricke1Mem : ∀ k a, frickeFunction k p a (τ 1) ∈ K := fun k a => hMemK _ _ ((hτ 1).2.2.2 k a)
  have hHK : H (τ 1) ∈ K := hρ ▸ ⟨ρ, rfl⟩
  have hinj := ((κ'.comp (algebraMap M M')).comp (algebraMap L M)).injective
  have h0 : modularJ (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (_root_.map_ne_zero _).2 (hτ 1).2.1
  have h1728 : modularJ (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply hinj
    rw [h, map_ofNat]
  have hFrickeClose : ∀ k a, a ≠ 0 → v' (⟨_, hFricke1Mem k (S.mulVec a)⟩ - ⟨_, hFricke0Mem k a⟩) < 1 := by
    intro k a ha
    rw [hfe _ _ _ ((hτ 1).2.2.2 k _), hfe _ _ _ ((hτ 0).2.2.2 k a), ← map_sub]
    exact hMapLtOne _ (hXi k a ha)
  have hJClose : v' (⟨_, hj₁⟩ - ⟨_, hj0Mem⟩) ≤ ε := by
    rw [hfe _ _ _ (hτ 1).1, hfe _ _ _ (hτ 0).1, ← map_sub]
    apply hOrderLeMap
    rw [← neg_sub, projective_vanishing_order_neg]
    exact hceil _ hGMul
  have hbound : v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
    have hell : ∀ c : ℕ, (c = 0 ∨ c = 1728) → 0 < projectiveVanishingOrder w (j 0 - c) →
        v' ⟨H (τ 1), hHK⟩ ≤ ε ^ ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
      intro c hc hpos
      have hCCases : (c : L) = 0 ∨ (c : L) = 1728 := by
        rcases hc with rfl | rfl
        · simp
        · right; norm_num
      have hjc : w.valuation L (jInv2 W - c) < 1 := by
        rw [hJEq11]
        exact valuation_lt_one_of_order_pos hpos
      have hjZeroClose : v' (⟨_, hj0Mem⟩ - (c : K)) ≤ ε := by
        rw [hfe _ _ _ (hτ 0).1, ← map_natCast f c, ← map_sub]
        exact hOrderLeMap _ _ (hceil _ (hBotMem _ hCCases hpos))
      have hjOneClose : v' (⟨_, hj₁⟩ - (c : K)) ≤ ε := by
        have : (⟨_, hj₁⟩ - (c : K) : K) = (⟨_, hj₁⟩ - ⟨_, hj0Mem⟩) + (⟨_, hj0Mem⟩ - (c : K)) := by ring
        rw [this]
        exact v'.map_add_le hJClose hjZeroClose
      exact special_j_normalized_valuation_le hp hζ hΔ P h₂ hOrderWSixP hc hjc K
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' hvSpec (hModular6 c hc) hR ψ S hψ hS hTraceHeight (τ 0) (τ 1) γ₀
        hDetNe65 hj0Mem hj₁ h0 h1728 hFricke0Mem hFricke1Mem hFrickeClose ε hε hEpsLe hjZeroClose hjOneClose e hle H hH.continuousAt hLocalForm2 hHK
    by_cases hc0 : 0 < projectiveVanishingOrder w (j 0 - ((0 : ℕ) : L))
    · exact hell 0 (Or.inl rfl) hc0
    by_cases hc1 : 0 < projectiveVanishingOrder w (j 0 - ((1728 : ℕ) : L))
    · exact hell 1728 (Or.inr rfl) hc1
    simp only [Nat.cast_zero, sub_zero, not_lt] at hc0
    have hOrderJZero : projectiveVanishingOrder w (j 0) = 0 := le_antisymm hc0 hOrderJNonneg
    have hu : v' ⟨_, hj0Mem⟩ = 1 := by
      rw [hfe _ _ _ (hτ 0).1, hvf _ (hτ 0).2.1, hOrderJZero]
      simp
    have hu' : v' (⟨_, hj0Mem⟩ - 1728) = 1 := by
      have hJSubNe : j 0 - 1728 ≠ 0 := sub_ne_zero.2 (hτ 0).2.2.1
      have hf : (⟨_, hj0Mem⟩ - 1728 : K) = f (j 0 - 1728) := by
        rw [hfe _ _ _ (hτ 0).1, map_sub, map_ofNat]
      apply le_antisymm
      · rw [sub_eq_add_neg]
        apply v'.map_add_le (le_of_eq hu)
        rw [Valuation.map_neg]
        exact_mod_cast valuation_nat_cast_le_one v' 1728
      · rw [hf, hvf _ hJSubNe, ← NNReal.rpow_zero 2]
        apply NNReal.rpow_le_rpow_of_exponent_le one_le_two
        have : (projectiveVanishingOrder w (j 0 - 1728) : ℝ) ≤ 0 := by exact_mod_cast (not_lt.1 (by exact_mod_cast hc1))
        have : (0 : ℝ) ≤ e₂ := Nat.cast_nonneg _
        nlinarith
    have hValSixP : v' ((6 * p : ℕ) : K) = 1 := by
      have hSixPNe : (6 * p : L) ≠ 0 := by
        have : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Fact.out : p.Prime).pos; omega)
        exact_mod_cast this
      have : ((6 * p : ℕ) : K) = f (6 * p : L) := by rw [← map_natCast f]; push_cast; rfl
      rw [this, hvf _ hSixPNe, hOrderWSixP]
      simp
    have hcyc : ∀ x ∈ cyclotomicIntegers p, x ∈ K := by
      have hle : cyclotomicIntegers p ≤ K.toSubring := by
        rw [cyclotomicIntegers, Subring.closure_le, Set.singleton_subset_iff]
        have hprim : IsPrimitiveRoot ((κ'.comp (algebraMap M M')) ζ) p :=
          hζ.map_of_injective (κ'.comp (algebraMap M M')).injective
        have hCharPow : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
          rw [← AddChar.map_nsmul_eq_pow]
          simp
        obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hCharPow
        rw [← hi]
        exact pow_mem (⟨algebraMap M M' ζ, rfl⟩ : (κ'.comp (algebraMap M M')) ζ ∈ K) i
      exact fun x hx => hle hx
    have hgen := valuation_leading_factor_le hp K v' hcyc hValSixP hR ψ S hψ hS hTraceHeight (τ 0) (τ 1)
      hj0Mem hj₁ h0 h1728 hu hu' hFricke0Mem hFricke1Mem (hFrickeClose 0) ε hε hEpsLe hJClose e hle H hH.continuousAt hLocalForm2 hHK
    refine hgen.trans (NNReal.rpow_le_rpow_of_exponent_ge hε hEpsLe ?_)
    have : (0 : ℝ) ≤ (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) := by positivity
    linarith
  have hHEq : (⟨H (τ 1), hHK⟩ : K) = ⟨κ' ρ, ρ, rfl⟩ := Subtype.ext hρ.symm
  rw [hHEq, hv' ρ hRhoNonneg22, hEpsDef, ← NNReal.rpow_mul] at hbound
  set x : ℝ := (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e
  have heOnePos : (0 : ℝ) < e₁ := by exact_mod_cast he₁
  have hOrderLe : -(projectiveVanishingOrder w' ρ : ℝ) / e₁ ≤ -((e₂ : ℝ) * ⌈g⌉₊) * x := by
    by_contra hlt
    push Not at hlt
    exact absurd hbound (not_le.2 (NNReal.rpow_lt_rpow_of_exponent_lt one_lt_two hlt))
  rw [div_le_iff₀ heOnePos] at hOrderLe
  push_cast
  nlinarith

end ArithmeticResults.DegreeTheory
