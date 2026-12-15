/- Reading edition
Adds a cross product scaling identity, a ZMod scalar map rule, and positivity of vanishing
order for valuation below one, then combines them into a torsion reduction result.
-/

module
public import P.Consequences.B.BadReductionGaloisLineStabilizer

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module WeierstrassCurve Matrix
open scoped MatrixGroups

private def cross2 {R : Type} [CommRing R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

private lemma cross2_scaled_mul {R : Type} [CommRing R] (t : R) (G : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) :
    cross2 (![x 0, t * x 1] ᵥ* G) (![y 0, t * y 1] ᵥ* G) = G.det * t * cross2 x y := by
  simp [cross2, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma cross2_smul_add {R : Type} [CommRing R] (l s c : R) (u b : Fin 2 → R) :
    cross2 (l • u) (s • b + c • u) = l * s * cross2 u b := by
  simp [cross2]
  ring

private lemma exists_admissibleParams (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, admissibleParams p n s k := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hpModThree : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hpModEight : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨s, k, hsk⟩ : ∃ s k : ℕ, p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · exact ⟨17, 10, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨h, rfl, rfl⟩⟩
  unfold admissibleParams
  rcases hpModEight with h | h | h | h
  · exact ⟨7, s, k, by simp, by omega, hsk⟩
  · exact ⟨13, s, k, by simp, by omega, hsk⟩
  · exact ⟨19, s, k, by simp, by omega, hsk⟩
  · exact ⟨1, s, k, by simp, by omega, hsk⟩

private lemma isPrimitiveRoot_of_stdAddChar {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (ζ : AlgebraicClosure F)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ]
  have hCharPow : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p)) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hCharPow, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hCharPow, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma nonempty_closure_embedding (F : Type) [Field F] [NumberField F] :
    Nonempty (AlgebraicClosure F →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure F) (M := ℂ)).toRingHom⟩

private lemma map_zmod_smul {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M]
    (φ : (Fin 2 → ZMod p) →+ M) (r : ZMod p) (z : Fin 2 → ZMod p) :
    φ (r • z) = r.val • φ z := by
  rw [← map_nsmul]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

private lemma prime_smul_vec_eq_zero {p : ℕ} (z : Fin 2 → ZMod p) : p • z = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma vanishingOrder_pos_of_lt_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (hx : x ≠ 0) (h : w.valuation F x < 1) : 0 < projectiveVanishingOrder w x := by
  have h0 : w.valuation F x ≠ 0 := by simpa using hx
  have : WithZero.log (w.valuation F x) < WithZero.log (1 : WithZero (Multiplicative ℤ)) :=
    (WithZero.log_lt_log h0 one_ne_zero).2 h
  simp only [WithZero.log_one] at this
  unfold projectiveVanishingOrder
  omega

theorem torsion_reduction_result : GaloisScalarFromThetaInputs := by
  classical
  intro hValuationInput8 hExtensionInput hTS hWBound hExtension F _ _ W p _ w e hΔ hp20 hwp he hUpperEstimate S hS
  have hp : p.Prime := Fact.out
  obtain ⟨n, s₀, k, hType⟩ := exists_admissibleParams p hp (by omega)
  obtain ⟨κ, hκ⟩ := hTS n hType.1
  obtain ⟨ρ, hρ⟩ := hWBound p (by omega)
  obtain ⟨ι⟩ := nonempty_closure_embedding F
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hinj := (ι.comp (algebraMap F (AlgebraicClosure F))).injective
    have h1728 : (1728 : F) * W.Δ = 0 := by
      apply hinj
      simp only [RingHom.comp_apply, map_zero]
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    exact hΔ ((mul_eq_zero.1 h1728).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, hTauAction, -⟩ := hExtension _ _ hc
  obtain ⟨e', f, ζ, hCorootLie, -, hζ, hact⟩ := hExtensionInput F W p n s₀ k κ ρ ι τ μ hΔ hp20 hType hκ hρ hTauAction
  have hprim : IsPrimitiveRoot ζ p := isPrimitiveRoot_of_stdAddChar p ι ζ hζ
  obtain ⟨v, D, u', hDetermined, hu', hDivBound, hD, hConjugates⟩ := hValuationInput8 F W p w e' hΔ (by omega) hwp hCorootLie hUpperEstimate
  obtain ⟨σ, hSigmaDNe, t, g, htS, hSigmaAct⟩ : ∃ σ ∈ D, ∃ (t : ZMod p) (g : SL(2, ZMod p)), t ∉ S ∧
      ∀ a, galoisAction W σ (e' a) = e' (![a 0, t * a 1] ᵥ* g.1) := by
    by_contra hcon
    push Not at hcon
    have hsub : {y | ∃ σ ∈ D, σ ζ = y} ⊆
        ((S.image fun t : ZMod p => ζ ^ t.val : Finset (AlgebraicClosure F)) :
          Set (AlgebraicClosure F)) := by
      rintro y ⟨σ, hσ, rfl⟩
      obtain ⟨t, g, h1, h2, -⟩ := hact σ
      rw [Finset.coe_image]
      refine ⟨t, ?_, h1.symm⟩
      by_contra htS
      obtain ⟨a, ha⟩ := hcon σ hσ t g htS
      exact ha (h2 a)
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : (S.image fun t : ZMod p => ζ ^ t.val).card ≤ S.card := Finset.card_image_le
    have h3 := hConjugates ζ hprim
    have h4 : finrank ℚ F * {y | ∃ σ ∈ D, σ ζ = y}.ncard ≤ finrank ℚ F * S.card :=
      Nat.mul_le_mul_left _ (h1.trans h2)
    omega
  obtain ⟨s, hs, hsa⟩ := hD σ hSigmaDNe
  have hLinearAction : ∀ a, ∃ c : ZMod p, ![a 0, t * a 1] ᵥ* g.1 = s • a + c • u' := by
    intro a
    obtain ⟨c, hc⟩ := hsa a
    exact ⟨c, hCorootLie.1 ((hSigmaAct a).symm.trans hc)⟩
  obtain ⟨coeffU, hcu⟩ := hLinearAction u'
  have hlu : ![u' 0, t * u' 1] ᵥ* g.1 = (s + coeffU) • u' := by rw [hcu, add_smul]
  obtain ⟨b, hb⟩ : ∃ b : Fin 2 → ZMod p, cross2 u' b ≠ 0 := by
    by_cases h1 : u' 1 = 0
    · have h0 : u' 0 ≠ 0 := by
        intro h0
        apply hu'
        funext i
        fin_cases i <;> simp [h0, h1]
      exact ⟨![0, 1], by simpa [cross2] using h0⟩
    · exact ⟨![1, 0], by simpa [cross2] using h1⟩
  obtain ⟨coeffB, hcb⟩ := hLinearAction b
  have hCross := cross2_scaled_mul t g.1 u' b
  rw [hlu, hcb, cross2_smul_add, Matrix.SpecialLinearGroup.det_coe, one_mul] at hCross
  have hls : (s + coeffU) * s = t := mul_right_cancel₀ hb hCross
  have hSSq : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hlt : s + coeffU = t * s := by rw [← hls, mul_assoc, hSSq, mul_one]
  have hNsmulZero : ∀ x, p • e' x = 0 := fun x => by rw [← map_nsmul, prime_smul_vec_eq_zero, map_zero]
  obtain ⟨u, hu⟩ := he.2 _ (hNsmulZero u')
  refine ⟨σ, u, t, s, ?_, htS, hs, ?_, ?_, ?_⟩
  · rintro rfl
    apply hu'
    apply hCorootLie.1
    rw [← hu, map_zero, map_zero]
  · rw [hu, hSigmaAct, hlu, hlt, map_zmod_smul, map_zmod_smul e, hu]
  · intro a
    have hPSmulZero : p • e a = 0 := by rw [← map_nsmul, prime_smul_vec_eq_zero, map_zero]
    obtain ⟨x, hx⟩ := hCorootLie.2 _ hPSmulZero
    obtain ⟨c, hc⟩ := hsa x
    refine ⟨c, ?_⟩
    rw [← hx, hc]
    simp only [map_add, map_zmod_smul, hx, hu]
  · intro x y hx hy
    rw [hu]
    set r := normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (e' u')
    obtain ⟨hna, -, hNormGt, -, -⟩ := hDetermined
    have hN : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
      have h0 : Ideal.absNorm w.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot
      have h1 : Ideal.absNorm w.asIdeal ≠ 1 :=
        Ideal.absNorm_eq_one_iff.not.mpr w.isPrime.ne_top
      exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)
    have hMapValLtOne : ∀ z : F, w.valuation F z < 1 → v (algebraMap F _ z) < 1 := by
      intro z hz
      by_cases hzZero14 : z = 0
      · simp [hzZero14]
      rw [hNormGt z hzZero14]
      exact zpow_lt_one_of_neg₀ hN (by linarith [vanishingOrder_pos_of_lt_one w z hzZero14 hz])
    have hpos : 0 < projectiveVanishingOrder w (p : F) :=
      vanishingOrder_pos_of_lt_one w _ (Nat.cast_ne_zero.mpr hp.ne_zero) hwp
    have hJValNeg : projectiveVanishingOrder w (jInv2 W) < 0 := by
      by_contra hj
      push Not at hj
      have : (0 : ℤ) < (p : ℤ) ^ 2 - 1 := by
        have : (20 : ℤ) ≤ p := by exact_mod_cast hp20
        nlinarith
      nlinarith
    have hj0 : jInv2 W ≠ 0 := by
      intro h
      rw [h] at hJValNeg
      simp [projectiveVanishingOrder] at hJValNeg
    have hValJ : 1 < v (algebraMap F _ (jInv2 W)) := by
      rw [hNormGt _ hj0]
      exact one_lt_zpow₀ hN (by linarith)
    have hValR : 1 < v r := by
      have : v (algebraMap F _ (jInv2 W)) ≤ v (algebraMap F _ (jInv2 W)) ^ (p - 1) :=
        le_self_pow₀ hValJ.le (by omega)
      linarith
    intro heq
    have hQuadR : r ^ 2 = algebraMap F _ x * r + -algebraMap F _ y := by linear_combination heq
    have hle := hna (algebraMap F _ x * r) (-algebraMap F _ y)
    rw [← hQuadR, map_pow, map_mul, v.map_neg] at hle
    have hx' := hMapValLtOne x hx
    have hy' := hMapValLtOne y hy
    have h0 : 0 ≤ v (algebraMap F _ x) := v.nonneg _
    rcases le_max_iff.1 hle with h | h
    · nlinarith
    · nlinarith

end ArithmeticResults
