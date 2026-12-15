/- Reading edition
Splits the Cartan normalizer in SL(2, 𝔽_p) into antipodal sign representatives, doubles
the half-sum for (-1)-invariant ternary theta functions, and proves nonvanishing modulo
characteristic-p-free homomorphisms for huge primes.
-/

module
public import P.Consequences.D.DiscriminantRatiosAndThetaNonvanishing
import P.Consequences.T.TernaryThetaAndWeilActions

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical
open ArithmeticResults.TernaryThetaWeilTheory

variable {p : ℕ} [Fact p.Prime]

private def doubleExpTwo2 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma hugePrimeThreshold_eq_doubleExpTwo : hugePrimeThreshold = doubleExpTwo2 160 := rfl

private lemma hundred_le_doubleExpTwo (k : ℕ) (hk : 3 ≤ k) : 100 ≤ doubleExpTwo2 k := by
  unfold doubleExpTwo2
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 100 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

omit [Fact p.Prime] in
private lemma hundred_le_of_hugePrimeThreshold_le (h : hugePrimeThreshold ≤ p) : 100 ≤ p := by
  rw [hugePrimeThreshold_eq_doubleExpTwo] at h
  have := hundred_le_doubleExpTwo 160 (by norm_num)
  omega

private lemma map_jInv_mul_discriminant_eq_E4_cube {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (h : IsScaledEisensteinPair (φ W.c₄) (φ W.c₆) τ μ) :
    φ (jInv2 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, hSixDvd2⟩ := h
  have hrel := congrArg φ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  rw [h4, hSixDvd2] at hrel
  have hD := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
  have hDiscNeZero : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hDiscEq : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    rw [hD]; linear_combination hrel / 1728
  unfold jInv2
  rw [map_div₀, map_pow, hDiscEq, h4]
  field_simp

private def IsPosSignRep (g : SL(2, ZMod p)) : Prop :=
  (g 1 0).val < (-g 1 0).val ∨ g 1 0 = 0 ∧ (g 0 0).val < (-g 0 0).val

private noncomputable def posCartanNormalizer (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset SL(2, ZMod p) :=
  (cartanNormalizer J).filter IsPosSignRep

private lemma val_lt_neg_val_iff_not_neg_lt {t : ZMod p} (hp : 3 ≤ p) (ht : t ≠ 0) :
    t.val < (-t).val ↔ ¬ (-t).val < t.val := by
  have : NeZero t := ⟨ht⟩
  have hValNeg : (-t).val = p - t.val := ZMod.val_neg_of_ne_zero t
  have hlt : t.val < p := ZMod.val_lt t
  have hpos : 0 < t.val := by
    rcases Nat.eq_zero_or_pos t.val with h | h
    · exact absurd ((ZMod.val_eq_zero t).mp h) ht
    · exact h
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  rw [hValNeg]
  omega

private lemma isPosSignRep_neg_iff (hp : 3 ≤ p) (g : SL(2, ZMod p)) :
    IsPosSignRep (-g) ↔ ¬ IsPosSignRep g := by
  have hneg : ∀ i j, (-g) i j = -(g i j) := fun i j => by
    simp [SpecialLinearGroup.coe_neg]
  unfold IsPosSignRep
  rw [hneg, hneg, neg_neg, neg_neg]
  by_cases hJBottomLeftNe : g 1 0 = 0
  · have hUpperLeftNe : g 0 0 ≠ 0 := by
      intro h0
      have hd := g.2
      rw [Matrix.det_fin_two] at hd
      have : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = 0 := h0
      have h' : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := hJBottomLeftNe
      rw [this, h'] at hd
      simp at hd
    simp only [hJBottomLeftNe, neg_zero, lt_self_iff_false, false_or, true_and]
    have := val_lt_neg_val_iff_not_neg_lt hp hUpperLeftNe
    tauto
  · have := val_lt_neg_val_iff_not_neg_lt hp hJBottomLeftNe
    have hn : -g 1 0 ≠ 0 := neg_ne_zero.mpr hJBottomLeftNe
    simp only [hJBottomLeftNe, hn, false_and, or_false]
    tauto

private lemma neg_mem_cartanNormalizer {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ cartanNormalizer J) : -g ∈ cartanNormalizer J := by
  unfold cartanNormalizer at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  rw [SpecialLinearGroup.coe_neg]
  rcases hg with h | h
  · left
    rw [Matrix.neg_mul, Matrix.mul_neg, h]
  · right
    rw [Matrix.neg_mul, Matrix.mul_neg, h]

private lemma averageOverNormalizer_eq_two_smul_pos (hp : 3 ≤ p) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : (Fin 3 → ZMod p) → ℂ)
    (hf : tensorAction ρ (-1) f = f) :
    averageOverNormalizer ρ J f = 2 • ∑ g ∈ posCartanNormalizer J, tensorAction ρ g f := by
  have hF : ∀ g : SL(2, ZMod p), tensorAction ρ (-g) f = tensorAction ρ g f := fun g => by
    rw [← mul_neg_one, tensor_action_mul2, hf]
  unfold averageOverNormalizer posCartanNormalizer
  rw [← Finset.sum_filter_add_sum_filter_not (cartanNormalizer J) IsPosSignRep, two_nsmul]
  congr 1
  refine Finset.sum_nbij' (fun g => -g) (fun g => -g) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    exact ⟨neg_mem_cartanNormalizer hg.1, (isPosSignRep_neg_iff hp g).mpr hg.2⟩
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    refine ⟨neg_mem_cartanNormalizer hg.1, ?_⟩
    rw [isPosSignRep_neg_iff hp]
    exact not_not.mpr hg.2
  · intro g _
    simp
  · intro g _
    simp
  · intro g _
    exact (hF g).symm

private lemma tensorAction_neg_one_thetaComponent (hThetaEta2 : ThetaEtaTransformationAndExpansion) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hp : 20 ≤ p) (hT : admissibleParams p n s k)
    (hκ : IsTernaryThetaKernel n κ) (hρ : IsWeilRepresentation ρ) (τ : ℍ) :
    tensorAction ρ (-1) (thetaComponent κ τ) = thetaComponent κ τ := by
  have hk : Even k := by
    rcases hT with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> decide
  have hMapNegOne : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have he : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := (hThetaEta2 p n s k κ ρ hp hT hκ hρ).1 (-1) τ x
  rw [ModularForm.SL_slash_apply, hMapNegOne, ModularGroup.SL_neg_smul, one_smul] at h
  have hden : UpperHalfPlane.denom (SpecialLinearGroup.toGL
      ((SpecialLinearGroup.map (Int.castRingHom ℝ)) (-1 : SL(2, ℤ)))) (τ : ℂ) = -1 := by
    simp [UpperHalfPlane.denom]
  have hz : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := Even.neg_one_zpow ((Int.even_coe_nat k).2 hk).neg
  rw [hden, hz, mul_one] at h
  simp only [etaTwist, tensorAction] at h ⊢
  have h' : (∑ y, (∏ i, ρ (-1) (x i) (y i)) * thetaComponent κ τ y) * ModularForm.eta τ ^ s =
      thetaComponent κ τ x * ModularForm.eta τ ^ s := by
    rw [Finset.sum_mul, h]
    exact Finset.sum_congr rfl fun y _ => by ring
  exact mul_right_cancel₀ he h'

private lemma exists_nonzero_pos_normalizer_sum (hExistsPoint7 : SplitNormalizerCharacterNonvanishing) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hp : hugePrimeThreshold ≤ p) (hT : admissibleParams p n s k)
    (hκ : IsTernaryThetaKernel n κ) (hρ : IsWeilRepresentation ρ) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (haJ : a ᵥ* J = c • a) (hbEigen : b ᵥ* J = -c • b) (γ : SL(2, ZMod p))
    (hγ : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0) (K : Type) [Field K]
    (χ : cyclotomicIntegers p →+* K) (u : (Fin 3 → ZMod p) → cyclotomicIntegers p) (hχ : χ p ≠ 0)
    (hu : ∀ z, (u z : ℂ) = p ^ 6 *
      ∑ g ∈ posCartanNormalizer J, tensorAction ρ (g * γ) (fun y => (thetaShellSum n κ y : ℂ)) z) :
    ∃ z, χ (u z) ≠ 0 := by
  classical
  have hHundredLe2 := hundred_le_of_hugePrimeThreshold_le hp
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hT.1
  have hNLe19 : n ≤ 19 := by omega
  have h48NeZero : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_pos_lt (p := p) (m := 48) (by omega) (by omega)
  have hpNeZero : (p : K) ≠ 0 := by simpa using hχ
  obtain ⟨hTrace, hDet⟩ := trace_det_of_opposite_eigenvalues (by omega) hc ha hb haJ hbEigen
  have hInvMul : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hGammaInvMul : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  set J' : Matrix (Fin 2) (Fin 2) (ZMod p) := (γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1 with hJ'
  have hTraceJ : J'.trace = 0 := by
    rw [hJ', Matrix.trace_mul_comm, ← Matrix.mul_assoc, hInvMul, Matrix.one_mul, hTrace]
  have hdet' : J'.det = -c ^ 2 := by
    rw [hJ', Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hDet]
    ring
  have hsplit : IsSplitTraceless J' :=
    ⟨hTraceJ, by rw [hdet']; exact neg_ne_zero.2 (pow_ne_zero 2 hc), c, by rw [hdet']; ring⟩
  have hConjNormalizer : ∀ g ∈ cartanNormalizer J,
      (γ⁻¹ * g * γ : SL(2, ZMod p)) ∈ cartanNormalizer J' := fun g hg =>
    conj_mem_cartan_normalizer γ hg
  set R' : Finset SL(2, ZMod p) := (posCartanNormalizer J).image fun g => γ⁻¹ * g * γ with hR'
  have hSubset : R' ⊆ cartanNormalizer J' := fun g hg => by
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
    exact hConjNormalizer g₀ (Finset.mem_filter.1 hg₀).1
  have hRepresentatives2 : ∀ g ∈ cartanNormalizer J', g ∈ R' ∨ -g ∈ R' := by
    intro g hg
    have h0 := conj_mem_cartan_normalizer γ⁻¹ hg
    have hConjJ : ((γ⁻¹ : SL(2, ZMod p))⁻¹ : SL(2, ZMod p)).1 * J' * (γ⁻¹ : SL(2, ZMod p)).1 = J := by
      rw [inv_inv, hJ']
      rw [show γ.1 * ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) * (γ⁻¹ : SL(2, ZMod p)).1 =
        (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) * J * (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) by
          simp only [Matrix.mul_assoc], hInvMul, Matrix.one_mul, Matrix.mul_one]
    rw [hConjJ, inv_inv] at h0
    by_cases hf : IsPosSignRep (γ * g * γ⁻¹)
    · left
      refine Finset.mem_image.2 ⟨γ * g * γ⁻¹, Finset.mem_filter.2 ⟨h0, hf⟩, ?_⟩
      simp [mul_assoc]
    · right
      have hf' : IsPosSignRep (-(γ * g * γ⁻¹)) := (isPosSignRep_neg_iff (by omega) _).2 hf
      refine Finset.mem_image.2 ⟨-(γ * g * γ⁻¹),
        Finset.mem_filter.2 ⟨neg_mem_cartanNormalizer h0, hf'⟩, ?_⟩
      simp [mul_assoc]
  have hNegNotMem : ∀ g ∈ R', -g ∉ R' := by
    intro g hg hng
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨g₂, hg₂, he₂⟩ := Finset.mem_image.1 hng
    have h12 : g₂ = -g₁ := by
      have h' : γ⁻¹ * g₂ * γ = γ⁻¹ * (-g₁) * γ := by rw [he₂]; simp
      exact mul_left_cancel (mul_right_cancel h')
    rw [h12] at hg₂
    exact ((isPosSignRep_neg_iff (by omega) g₁).1 (Finset.mem_filter.1 hg₂).2)
      (Finset.mem_filter.1 hg₁).2
  set e : (Fin 3 → ZMod p) → ℂ := fun y => ((thetaShellSum n κ y : ℤ) : ℂ) with he
  set V : Finset (Fin 3 → ZMod p) := (boundedNormTriples n).image fun w i => (w i : ZMod p) with hV
  have hIntMem : ∀ x, e x ∈ cyclotomicIntegers p := fun x => intCast_mem _ _
  have hSupport : ∀ x ∉ V, e x = 0 := fun x hx => by
    simp only [he, theta_sum_eq_norm_finset_sum hNLe19 hκ x, Int.cast_eq_zero]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have hReduceNeZero : ∀ x ∈ V, extendedChar χ (e x) ≠ 0 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    have hKappaEq : thetaShellSum n κ (fun i => (w i : ZMod p)) = κ w := by
      rw [theta_sum_eq_norm_finset_sum hNLe19 hκ, Finset.sum_eq_single w]
      · simp
      · intro w' hw' hNonzero
        exact ite_eq_right_iff.2 fun hc' => absurd (vectors_of_norm_cast_injective (by omega) hw' hw hc') hNonzero
      · intro hw'
        exact absurd hw hw'
    simp only [he, hKappaEq, cyclotomic_eval_intCast]
    rcases theta_kernel_eq_one_or_neg_one hκ hw with h1 | h1 <;> simp [h1]
  have hVCardLe : V.card ≤ 36 := Finset.card_image_le.trans (vectors_of_norm_card_bounds hn).1
  have hVNonempty : V.Nonempty := (Finset.card_pos.1 (vectors_of_norm_card_bounds hn).2).image _
  set ν : ZMod p := 2 * n with hNuDef
  have hNormOnV : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (mem_vectors_of_norm_iff.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := natCast_ne_zero_of_pos_lt (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  let ψ : AddChar (ZMod p) K :=
    { toFun := fun t => extendedChar χ (scaledAddChar t)
      map_zero_eq_one' := by simp only [scaled_add_char_zero, extended_char_one]
      map_add_eq_mul' := fun a b => by
        simp only [scaled_add_char_add, extended_char_mul χ (scaled_add_char_mem_cyclotomic_integers a) (scaled_add_char_mem_cyclotomic_integers b)] }
  have hPsiDef5 : ∀ t, ψ t = extendedChar χ (scaledAddChar t) := fun t => rfl
  have hψ : ψ ≠ 1 := by
    intro h1
    have hReduceOne : ∀ t : ZMod p, extendedChar χ (scaledAddChar t) = 1 := fun t => by
      rw [← hPsiDef5, h1, AddChar.one_apply]
    have hsum := congrArg (extendedChar χ) (sum_scaled_phase_eq_zero h48NeZero)
    rw [cyclotomic_eval_sum χ _ _ fun t _ => scaled_add_char_mem_cyclotomic_integers t, extended_char_zero] at hsum
    simp only [hReduceOne, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    exact hpNeZero hsum
  have hScaledCharNe : ∀ t : ZMod p, extendedChar χ (scaledAddChar t) ≠ 0 := fun t h0 => by
    have h : extendedChar χ (scaledAddChar t * scaledAddChar (-t)) = extendedChar χ 1 := by rw [scaled_phase_mul_neg]
    rw [extended_char_mul χ (scaled_add_char_mem_cyclotomic_integers t) (scaled_add_char_mem_cyclotomic_integers (-t)), h0, zero_mul, extended_char_one] at h
    exact zero_ne_one h
  have hE : ∀ g x y, (p : ℂ) ^ 2 * ρ g x y ∈ cyclotomicIntegers p := hρ.2.1
  have hReduceEntry : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → extendedChar χ ((p : ℂ) ^ 2 * ρ g 0 0) ≠ 0 :=
    fun g hg h0 => by
    have hc' := weil_entry_norm_sq_mul_prime hρ hg
    have hm : ((p : ℂ) ^ 2 * ρ g 0 0) * ((p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0)) =
        ((p ^ 3 : ℕ) : ℂ) := by
      push_cast
      linear_combination (p : ℂ) ^ 3 * hc'
    have hConjMem : (p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0) ∈ cyclotomicIntegers p := by
      have := star_mem_cyclotomic_integers (hE g 0 0)
      simpa using this
    have h := congrArg (extendedChar χ) hm
    rw [extended_char_mul χ (hE g 0 0) hConjMem, h0, zero_mul, cyclotomic_eval_natCast] at h
    push_cast at h
    exact pow_ne_zero 3 hpNeZero h.symm
  set s' := R'.filter fun g => g 1 0 ≠ 0 with hsDef
  set Z := ((R'.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2 with hZDef
  have hZCardLe : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := normalizer_triangular_card_le_four hγ hSubset
    nlinarith
  have hNonempty : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := exists_nontriangular_normalizer (by omega) hTraceJ hγ
    rcases hRepresentatives2 g hg with hgMem | hgMem
    · exact ⟨g, Finset.mem_filter.2 ⟨hgMem, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨hgMem, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have hSProperties : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => hNegNotMem g hg.1 (Finset.mem_filter.1 hng).1⟩
  have hA : ∀ g y, (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * scaledAddChar (g 1 1 * ν / g 1 0) * e y ∈
      cyclotomicIntegers p := fun g y => by
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * scaledAddChar (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * scaledAddChar (g 1 1 * ν / g 1 0) * e y := by ring
    rw [h]
    exact mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (scaled_add_char_mem_cyclotomic_integers _)) (hIntMem y)
  set cc : SL(2, ZMod p) → (Fin 3 → ZMod p) → K :=
    fun g y => extendedChar χ ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * scaledAddChar (g 1 1 * ν / g 1 0) * e y)
    with hCcDef
  have hcc : ∀ g ∈ s', ∀ y ∈ V, cc g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * scaledAddChar (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * scaledAddChar (g 1 1 * ν / g 1 0) * e y := by ring
    simp only [hCcDef, h]
    rw [extended_char_mul χ (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (scaled_add_char_mem_cyclotomic_integers _)) (hIntMem y), extended_char_mul χ (mul_mem (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)) (scaled_add_char_mem_cyclotomic_integers _), extended_char_mul χ (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)]
    have hSixDvd2 : extendedChar χ ((p : ℂ) ^ 6) = (p : K) ^ 6 := by
      have := cyclotomic_eval_natCast χ (p ^ 6)
      push_cast at this
      exact this
    have h3 : extendedChar χ (((p : ℂ) ^ 2 * ρ g 0 0) ^ 3) =
        extendedChar χ ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 := by
      rw [pow_succ, pow_succ, pow_one, extended_char_mul χ (mul_mem (hE g 0 0) (hE g 0 0)) (hE g 0 0),
        extended_char_mul χ (hE g 0 0) (hE g 0 0)]
      ring
    rw [hSixDvd2, h3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hpNeZero)
      (pow_ne_zero 3 (hReduceEntry g hg10))) (hScaledCharNe _)) (hReduceNeZero y hy)
  obtain ⟨x, hxMem, hx⟩ := hExistsPoint7 p K ψ J' s' V Z ν cc hψ hp hsplit hγ
    ((Finset.filter_subset _ _).trans hSubset) hNonempty hSProperties hVNonempty hVCardLe hν hNormOnV hZCardLe hcc
  have hIntegral : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ cyclotomicIntegers p) →
      ∀ x, (p : ℂ) ^ 6 * tensorAction ρ g φ x ∈ cyclotomicIntegers p := fun g φ hφ x => by
    unfold tensorAction
    rw [Finset.mul_sum]
    refine sum_mem fun y _ => ?_
    have h : (p : ℂ) ^ 6 * ((∏ i, ρ g (x i) (y i)) * φ y) =
        (∏ i, (p : ℂ) ^ 2 * ρ g (x i) (y i)) * φ y := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [h]
    exact mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set M : (Fin 3 → ZMod p) → ℂ := fun y => ∑ g ∈ R', tensorAction ρ g e y with hMDef
  have hReduceM : extendedChar χ ((p : ℂ) ^ 12 * M x) ≠ 0 := by
    have hMEq : M x = ∑ g ∈ s', tensorAction ρ g e x := by
      rw [hMDef, hsDef, Finset.sum_filter_of_ne]
      intro g hg hNonzero hg10
      apply hNonzero
      refine tensor_action_zero_of_triangular hρ hg10 e x (hSupport _ fun hmem => hxMem ?_)
      have hDetOne : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have hUpperLeftNe : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at hDetOne
        simp at hDetOne
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ hUpperLeftNe]
    have hScaledEq : ∀ g ∈ s', (p : ℂ) ^ 12 * tensorAction ρ g e x = ∑ y ∈ V,
        ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * scaledAddChar (g 1 1 * ν / g 1 0) * e y) *
          scaledAddChar ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := fun g hg => by
      rw [tensor_action_on_norm_shell hρ (Finset.mem_filter.1 hg).2 V ν e hSupport hNormOnV x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hMEq, Finset.mul_sum, Finset.sum_congr rfl hScaledEq,
      cyclotomic_eval_sum χ _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (scaled_add_char_mem_cyclotomic_integers _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [cyclotomic_eval_sum χ _ _ fun y _ => mul_mem (hA g y) (scaled_add_char_mem_cyclotomic_integers _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [extended_char_mul χ (hA g y) (scaled_add_char_mem_cyclotomic_integers _)]
    rfl
  have hScaledM : (p : ℂ) ^ 12 * M x =
      ∑ y, (∏ i, (p : ℂ) ^ 2 * ρ γ⁻¹ (x i) (y i)) * (u y : ℂ) := by
    have hinj : Set.InjOn (fun g : SL(2, ZMod p) => γ⁻¹ * g * γ) (posCartanNormalizer J) :=
      fun g _ h _ e => by simpa using e
    set G : (Fin 3 → ZMod p) → ℂ :=
      fun y => ∑ g ∈ posCartanNormalizer J, tensorAction ρ (g * γ) e y with hG
    have hM' : M x = tensorAction ρ γ⁻¹ G x := by
      rw [hG, tensor_action_sum, hMDef]
      simp only [hR']
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← tensor_action_mul2, mul_assoc]
    have hW : tensorAction ρ γ⁻¹ G x = ∑ y, (∏ i, ρ γ⁻¹ (x i) (y i)) * G y := rfl
    rw [hM', hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hu y, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  by_contra hno
  push Not at hno
  apply hReduceM
  rw [hScaledM, cyclotomic_eval_sum χ _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (u y).2]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [extended_char_mul χ (prod_mem fun i _ => hE _ _ _) (u y).2, cyclotomic_eval_of_mem χ (u y).2]
  simp [hno y]

theorem cartan_normalizer_theta_nonvanishing : LocalThetaNonvanishingReduction := by
  intro hA hExistsPoint7 hThetaEta2 p n s k _ κ ρ J a b c F _ _ W φ τ μ x y w hp hT hκ hρ _ hc ha hb haJ hbEigen hNotMem
    hx hy hj hwp hwx hwy
  have hHundredLe := hundred_le_of_hugePrimeThreshold_le hp
  have hAux := hA p n s k κ ρ (posCartanNormalizer J) J a b c F φ (jInv2 W) x y τ w (by omega) hT hκ hρ
    hc ha hb haJ hbEigen
    (fun γ hγ K _ χ u hχ hu => exists_nonzero_pos_normalizer_sum hExistsPoint7 hp hT hκ hρ hc ha hb haJ hbEigen γ hγ K χ u hχ hu)
    (map_jInv_mul_discriminant_eq_E4_cube W φ τ μ hNotMem) hx hy hj hwp hwx hwy
  rw [averageOverNormalizer_eq_two_smul_pos (by omega) ρ J _ (tensorAction_neg_one_thetaComponent hThetaEta2 (by omega) hT hκ hρ τ)]
  intro h
  apply hAux
  funext z
  have := congrFun h z
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
  simpa using this

end ArithmeticResults
