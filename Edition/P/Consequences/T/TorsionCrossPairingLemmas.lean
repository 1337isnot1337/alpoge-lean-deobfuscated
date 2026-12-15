/- Reading edition
Develops a 2×2 cross product pairing with bilinearity and scaling rules, primitive root
and embedding lemmas, and combines them into a Galois action result on p-torsion.
-/

module
public import P.Consequences.I.InertiaTorsionDegreeCorollaries

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Module WeierstrassCurve Matrix
open scoped MatrixGroups

private def cross2 {R : Type} [CommRing R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

private lemma cross2_scaled_mul {R : Type} [CommRing R] (t : R) (G : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) :
    cross2 (![x 0, t * x 1] ᵥ* G) (![y 0, t * y 1] ᵥ* G) = G.det * t * cross2 x y := by
  simp [cross2, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma cross2_add_left {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    cross2 (x + y) z = cross2 x z + cross2 y z := by
  simp [cross2]
  ring

private lemma cross2_add_right {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    cross2 x (y + z) = cross2 x y + cross2 x z := by
  simp [cross2]
  ring

private lemma cross2_smul_left {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    cross2 (r • x) y = r * cross2 x y := by
  simp [cross2]
  ring

private lemma cross2_smul_right {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    cross2 x (r • y) = r * cross2 x y := by
  simp [cross2]
  ring

private lemma cross2_self {R : Type} [CommRing R] (x : Fin 2 → R) : cross2 x x = 0 := by
  simp [cross2]
  ring

private lemma exists_cross2_ne_zero {p : ℕ} [Fact p.Prime] (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ∃ b : Fin 2 → ZMod p, cross2 u b ≠ 0 := by
  by_cases h1 : u 1 = 0
  · have h0 : u 0 ≠ 0 := by
      intro h0
      apply hu
      funext i
      fin_cases i <;> simp [h0, h1]
    exact ⟨![0, 1], by simpa [cross2] using h0⟩
  · exact ⟨![1, 0], by simpa [cross2] using h1⟩

private lemma cross2_scalar_map {p : ℕ} [Fact p.Prime] (L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hL : ∀ x, ∃ r : ZMod p, L x = r • x) (a : Fin 2 → ZMod p) (c : ZMod p) (ha : L a = c • a)
    (b : Fin 2 → ZMod p) (hb : cross2 a b ≠ 0) :
    cross2 (L a) (L b) = c ^ 2 * cross2 a b := by
  obtain ⟨l, hl⟩ := hL b
  obtain ⟨m, hm⟩ := hL (a + b)
  have hsum : c • a + l • b = m • a + m • b := by rw [← ha, ← hl, ← map_add, hm, smul_add]
  have h1 := congrArg (fun x => cross2 x b) hsum
  have h2 := congrArg (fun x => cross2 a x) hsum
  simp only [cross2_add_left, cross2_add_right, cross2_smul_left, cross2_smul_right,
    cross2_self] at h1 h2
  have hExpFactor : c = m := mul_right_cancel₀ hb (by linear_combination h1)
  have hlm : l = m := mul_right_cancel₀ hb (by linear_combination h2)
  rw [ha, hl, cross2_smul_left, cross2_smul_right, hlm, ← hExpFactor]
  ring

private lemma exists_admissibleParams (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, admissibleParams p n s k := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have hTLe : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hAuxBound : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨s, k, hsk⟩ : ∃ s k : ℕ, p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · exact ⟨17, 10, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨h, rfl, rfl⟩⟩
  unfold admissibleParams
  rcases hAuxBound with h | h | h | h
  · exact ⟨7, s, k, by simp, by omega, hsk⟩
  · exact ⟨13, s, k, by simp, by omega, hsk⟩
  · exact ⟨19, s, k, by simp, by omega, hsk⟩
  · exact ⟨1, s, k, by simp, by omega, hsk⟩

private lemma isPrimitiveRoot_of_stdAddChar {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (ζ : AlgebraicClosure F)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ]
  have hPowBound8 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p)) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hPowBound8, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hPowBound8, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma nonempty_closure_embedding (F : Type) [Field F] [NumberField F] :
    Nonempty (AlgebraicClosure F →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure F) (M := ℂ)).toRingHom⟩

private lemma prime_smul_vec_eq_zero {p : ℕ} (z : Fin 2 → ZMod p) : p • z = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma zsmul_map_eq {p : ℕ} {M : Type} [AddCommGroup M]
    (φ : (Fin 2 → ZMod p) →+ M) (n : ℤ) (z : Fin 2 → ZMod p) :
    n • φ z = φ ((n : ZMod p) • z) := by
  rw [← map_zsmul, Int.cast_smul_eq_zsmul]

theorem torsion_galois_pairing_result : InertiaDegreeBoundFromTheta := by
  classical
  intro hExtensionInput hTS hWBound hExtension3 hLocalBound25 F _ _ W p K w v D T hΔ hp hp20 hK hwp hDetermined2 hScalar hT hInertia4
  have : Fact p.Prime := ⟨hp⟩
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
  obtain ⟨τ, μ, -, hCongr3, -⟩ := hExtension3 _ _ hc
  obtain ⟨e, f, ζ, he, -, hζ, hact⟩ := hExtensionInput F W p n s₀ k κ ρ ι τ μ hΔ hp20 hType hκ hρ hCongr3
  have hprim : IsPrimitiveRoot ζ p := isPrimitiveRoot_of_stdAddChar p ι ζ hζ
  have hTorsion2 : ∀ x, p • e x = 0 := fun x => by rw [← map_nsmul, prime_smul_vec_eq_zero, map_zero]
  obtain ⟨hSumMem14, haSpec⟩ := he.2 T (by rw [← hT]; exact addOrderOf_nsmul_eq_zero T)
  have hParamNeZero : hSumMem14 ≠ 0 := by
    rintro rfl
    rw [map_zero] at haSpec
    have h1 : addOrderOf T = 1 := by rw [← haSpec, addOrderOf_zero]
    rw [hT] at h1
    exact hp.one_lt.ne' h1
  obtain ⟨b, hb⟩ := exists_cross2_ne_zero hSumMem14 hParamNeZero
  have hsub : {y | ∃ σ, isInertiaFixing K v σ ∧ σ ζ = y} ⊆
      (((Polynomial.nthRootsFinset 6 (1 : ZMod p)).image fun t : ZMod p => ζ ^ t.val :
        Finset (AlgebraicClosure F)) : Set (AlgebraicClosure F)) := by
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨c, hCLogT, hcPair⟩ := hInertia4 σ hσ
    obtain ⟨t, g, hSigmaZeta, hSigmaEq8, -⟩ := hact σ
    let L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := fun x => ![x 0, t * x 1] ᵥ* g.1
        map_zero' := by
          simp only [Pi.zero_apply, mul_zero]
          rw [show (![0, 0] : Fin 2 → ZMod p) = 0 by funext i; fin_cases i <;> rfl]
          exact Matrix.zero_vecMul _
        map_add' := fun x y => by
          rw [← Matrix.add_vecMul]
          congr 1
          funext i
          fin_cases i <;> simp [mul_add] }
    have hMain3 : ∀ x, galoisAction W σ (e x) = e (L x) := hSigmaEq8
    have hL : ∀ x, ∃ r : ZMod p, L x = r • x := by
      intro x
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hScalar σ hσ.1 (e x) (hTorsion2 x))
      refine ⟨(m : ZMod p), he.1 ?_⟩
      rw [← hMain3, ← hm, zsmul_map_eq]
    have haAux2 : L hSumMem14 = (c : ZMod p) • hSumMem14 := by
      apply he.1
      rw [← hMain3, haSpec, hCLogT, ← haSpec, zsmul_map_eq]
    have hDetAux4 := cross2_scaled_mul t g.1 hSumMem14 b
    rw [Matrix.SpecialLinearGroup.det_coe, one_mul] at hDetAux4
    have hdet' : cross2 (L hSumMem14) (L b) = t * cross2 hSumMem14 b := hDetAux4
    rw [cross2_scalar_map L hL hSumMem14 (c : ZMod p) haAux2 b hb] at hdet'
    have ht : t = (c : ZMod p) ^ 2 := (mul_right_cancel₀ hb hdet').symm
    rw [Finset.coe_image]
    refine ⟨t, ?_, hSigmaZeta.symm⟩
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by norm_num), ht, ← pow_mul]
    exact hcPair
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h6 : (Polynomial.nthRootsFinset 6 (1 : ZMod p)).card ≤ 6 :=
    by
      unfold Polynomial.nthRootsFinset
      convert (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 6 (1 : ZMod p))
  have h2 := h1.trans (Finset.card_image_le.trans h6)
  have h3 := hLocalBound25 F K w v D p ζ hp hK hwp hDetermined2 hprim
  calc p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, isInertiaFixing K v σ ∧ σ ζ = y}.ncard := h3
    _ ≤ finrank F K * finrank ℚ F * 6 := Nat.mul_le_mul_left _ h2
    _ = 6 * finrank F K * finrank ℚ F := by ring

end ArithmeticResults
