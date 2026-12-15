/- Reading edition
Proves arithmetic lemmas about rational characteristics, roots of unity, residues modulo M
and block matrix automorphy factors, used to reduce theta values and transport
characteristic systems.
-/

module
public import P.AbelianHeights.T.ThetaModularFormVanishingRoadmap

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogForms2

open Matrix Complex

variable {g : ℕ}

lemma exp_pow_eq_one_of_mul_eq {z : ℂ} {N : ℕ} (k : ℤ)
    (h : (N : ℂ) * z = k * (2 * Real.pi * I)) : exp z ^ N = 1 := by
  rw [← Complex.exp_nat_mul, h, Complex.exp_int_mul_two_pi_mul_I]

lemma map_intCast_mul3 {R : Type*} [Ring R] {m n o : Type*} [Fintype n]
    (X : Matrix m n ℤ) (Y : Matrix n o ℤ) :
    (X * Y).map (Int.cast : ℤ → R) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

lemma map_intCast_mulVec_div {m : Type*} (X : Matrix m (Fin g) ℤ) (a : Fin g → ℤ) (M : ℕ) :
    X.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (a j : ℝ) / M) = fun i => ((X *ᵥ a) i : ℝ) / M := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma dot_div_div_eq (a b : Fin g → ℤ) (M : ℕ) :
    ((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (b j : ℝ) / M) = ((a ⬝ᵥ b : ℤ) : ℝ) / (M : ℝ) ^ 2 := by
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma dot_div_int_eq (a k : Fin g → ℤ) (M : ℕ) :
    ((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (k j : ℝ)) = ((a ⬝ᵥ k : ℤ) : ℝ) / M := by
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma exp_dot_int_pow_eq_one (M : ℕ) (a k : Fin g → ℤ) :
    exp (2 * Real.pi * I * (((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (k j : ℝ) : ℝ) : ℂ)) ^
      (8 * M ^ 2) = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine exp_pow_eq_one_of_mul_eq (8 * M * (a ⬝ᵥ k)) ?_
  rw [dot_div_int_eq]
  push_cast
  field_simp

def residueVec (M : ℕ) (hM : 0 < M) (p : Fin g → ℤ) : Fin g → Fin M :=
  fun j => ⟨(p j % M).toNat, by
    have h1 := Int.emod_nonneg (p j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (p j) (by exact_mod_cast hM : (0 : ℤ) < M)
    generalize p j % (M : ℤ) = r at h1 h2
    omega⟩

lemma residueVec_coe {M : ℕ} (hM : 0 < M) (p : Fin g → ℤ) (j : Fin g) :
    ((residueVec M hM p j : ℕ) : ℤ) = p j % M :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))

lemma fin_eq_of_dvd_sub {M : ℕ} {x y : Fin M} (h : (M : ℤ) ∣ ((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) :
    x = y := by
  have h' : ((y : ℕ) : ℤ) % M = ((x : ℕ) : ℤ) % M := Int.modEq_iff_dvd.mpr h
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast y.2),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.2)] at h'
  exact Fin.ext (by exact_mod_cast h'.symm)

lemma theta_eq_root_mul_reduced (hsym : thetaCharacteristicShifts) {M : ℕ} (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) :
    thetaRealCharacteristic τ (fun j => (p j : ℝ) / M) (fun j => (q j : ℝ) / M) =
      exp (2 * Real.pi * I * (((fun j => ((p j % M : ℤ) : ℝ) / M) ⬝ᵥ
          fun j => ((q j / M : ℤ) : ℝ) : ℝ) : ℂ)) *
        thetaConstant M τ (residueVec M hM p, residueVec M hM q) := by
  obtain ⟨h1, -, h3⟩ := hsym g
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have split : ∀ x : Fin g → ℤ, (fun j => (x j : ℝ) / M) =
      (fun j => ((x j % M : ℤ) : ℝ) / M) + fun j => ((x j / M : ℤ) : ℝ) := by
    intro x
    funext j
    have := congrArg (Int.cast : ℤ → ℝ) (Int.emod_def (x j) M)
    push_cast at this
    simp only [Pi.add_apply]
    field_simp
    linarith
  have e1 := (h1 τ (fun j => ((p j % M : ℤ) : ℝ) / M) (fun j => (q j : ℝ) / M)
    (fun j => p j / M)).1
  have e2 := (h1 τ (fun j => ((p j % M : ℤ) : ℝ) / M) (fun j => ((q j % M : ℤ) : ℝ) / M)
    (fun j => q j / M)).2
  rw [split p, e1, split q, e2, h3]
  have hNormalizedEq : ∀ x : Fin g → ℤ, (fun j => ((residueVec M hM x j : ℕ) : ℝ) / M) =
      fun j => ((x j % M : ℤ) : ℝ) / M := by
    intro x
    funext j
    rw [← Int.cast_natCast, residueVec_coe]
  rw [hNormalizedEq, hNormalizedEq]

lemma dvd_mulVec_of_dvd (X : Matrix (Fin g) (Fin g) ℤ) {x : Fin g → ℤ} {m : ℤ}
    (h : ∀ j, m ∣ x j) (i : Fin g) : m ∣ (X *ᵥ x) i := by
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => (h k).mul_left _

lemma dvd_of_dvd_mulVec_of_left_inv (X V : Matrix (Fin g) (Fin g) ℤ) (hLeftInv8 : V * X = 1)
    {x y : Fin g → ℤ} {m : ℤ} (h : ∀ j, m ∣ (X *ᵥ x) j - (X *ᵥ y) j) (j : Fin g) :
    m ∣ x j - y j := by
  have e : x - y = V *ᵥ (X *ᵥ x - X *ᵥ y) := by
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, hLeftInv8, one_mulVec, one_mulVec]
  have := congrFun e j
  simp only [Pi.sub_apply] at this
  rw [this]
  exact dvd_mulVec_of_dvd V (fun i => by simpa only [Pi.sub_apply] using h i) j

lemma mul_mulVec_apply (X : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) (c : ℤ)
    (j : Fin g) : c * (X *ᵥ v) j = (X *ᵥ fun k => c * v k) j := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma mulVec_div_apply (X : Matrix (Fin g) (Fin g) ℤ) {v : Fin g → ℤ} {m : ℤ} (hm : m ≠ 0)
    (h : ∀ k, m ∣ v k) (j : Fin g) : (X *ᵥ v) j / m = (X *ᵥ fun k => v k / m) j := by
  have e : (X *ᵥ v) j = m * (X *ᵥ fun k => v k / m) j := by
    rw [mul_mulVec_apply]
    exact congrFun (congrArg (X *ᵥ ·) (funext fun k => (Int.mul_ediv_cancel' (h k)).symm)) j
  rw [e, Int.mul_ediv_cancel_left _ hm]

lemma halfChar_fst_coe {M : ℕ} (c : ThetaCharacteristic g M) (j : Fin g) :
    (((quarterCharacteristicParity M c).1 j : ℕ) : ℤ) = 4 * ((c.1 j : ℕ) : ℤ) / M % 2 := by
  simp [quarterCharacteristicParity]

lemma halfChar_snd_coe {M : ℕ} (c : ThetaCharacteristic g M) (j : Fin g) :
    (((quarterCharacteristicParity M c).2 j : ℕ) : ℤ) = 4 * ((c.2 j : ℕ) : ℤ) / M % 2 := by
  simp [quarterCharacteristicParity]

lemma halfChar_eq_iff {M : ℕ} (c c' : ThetaCharacteristic g M) :
    quarterCharacteristicParity M c = quarterCharacteristicParity M c' ↔
      (∀ j, (2 : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) / M - 4 * ((c'.1 j : ℕ) : ℤ) / M) ∧
        ∀ j, (2 : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) / M - 4 * ((c'.2 j : ℕ) : ℤ) / M := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have e := congrArg (fun e => ((e.1 j : ℕ) : ℤ)) h
      simp only [halfChar_fst_coe] at e
      exact Int.ModEq.dvd e.symm
    · have e := congrArg (fun e => ((e.2 j : ℕ) : ℤ)) h
      simp only [halfChar_snd_coe] at e
      exact Int.ModEq.dvd e.symm
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · have e : (4 * ((c'.1 j : ℕ) : ℤ) / M) % 2 = (4 * ((c.1 j : ℕ) : ℤ) / M) % 2 :=
        Int.modEq_iff_dvd.mpr (h1 j)
      have := (halfChar_fst_coe c j).trans (e.symm.trans (halfChar_fst_coe c' j).symm)
      exact_mod_cast this
    · have e : (4 * ((c'.2 j : ℕ) : ℤ) / M) % 2 = (4 * ((c.2 j : ℕ) : ℤ) / M) % 2 :=
        Int.modEq_iff_dvd.mpr (h2 j)
      have := (halfChar_snd_coe c j).trans (e.symm.trans (halfChar_snd_coe c' j).symm)
      exact_mod_cast this

lemma dvd_four_mod_parity_eq {M : ℕ} (hM : 0 < M) {p : ℤ} (h : (M : ℤ) ∣ 4 * p) :
    (M : ℤ) ∣ 4 * (p % M) ∧ 4 * (p % M) / M % 2 = 4 * p / M % 2 := by
  obtain ⟨t, ht⟩ := h
  have hMNeZero : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : 4 * (p % M) = M * (t - 4 * (p / M)) := by
    rw [Int.emod_def]
    linear_combination ht
  refine ⟨⟨_, e⟩, ?_⟩
  rw [e, ht, Int.mul_ediv_cancel_left _ hMNeZero, Int.mul_ediv_cancel_left _ hMNeZero]
  omega

lemma image_preserves_charSystem {M : ℕ} (f : ThetaCharacteristic g M → ThetaCharacteristic g M)
    (finj : Function.Injective f) (hq : ∀ c, isQuarterCharacteristic M c → isQuarterCharacteristic M (f c))
    (hClosed4 : ∀ c c', isQuarterCharacteristic M c → isQuarterCharacteristic M c' → quarterCharacteristicParity M (f c) = quarterCharacteristicParity M (f c') →
      quarterCharacteristicParity M c = quarterCharacteristicParity M c')
    (T : Finset (ThetaCharacteristic g M)) (hT : isCompleteCharacteristicSystem M T) :
    isCompleteCharacteristicSystem M (T.image f) := by
  obtain ⟨hTLeft, hTRight⟩ := hT
  refine ⟨fun d hd => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    exact hq c (hTLeft c hc)
  rw [Finset.coe_image]
  have hinj : Set.InjOn (quarterCharacteristicParity M) (f '' T) := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
    rw [hTRight.injOn hc hc' (hClosed4 c c' (hTLeft c hc) (hTLeft c' hc') h)]
  have hmaps : Set.MapsTo (quarterCharacteristicParity M) (f '' T) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun e _ j => ⟨Nat.mod_lt _ two_pos, Nat.mod_lt _ two_pos⟩
  refine ⟨hmaps, hinj, ?_⟩
  have hS := hTRight.image_eq
  have hfin : ({e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} : Set ((Fin g → ℕ) × (Fin g → ℕ))).Finite :=
    hS ▸ (T.finite_toSet.image _)
  have heq := Set.eq_of_subset_of_ncard_le hmaps.image_subset (by
    rw [← hS, hTRight.injOn.ncard_image, hinj.ncard_image, Set.ncard_image_of_injective _ finj])
    hfin
  intro e he
  rw [← heq] at he
  exact he

lemma symm_preserves_charSystem {M : ℕ} (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (hσ : ∀ T : Finset (ThetaCharacteristic g M), isCompleteCharacteristicSystem M T →
      isCompleteCharacteristicSystem M (T.map σ.toEmbedding))
    (T : Finset (ThetaCharacteristic g M)) (hT : isCompleteCharacteristicSystem M T) :
    isCompleteCharacteristicSystem M (T.map σ.symm.toEmbedding) := by
  let F : {T : Finset (ThetaCharacteristic g M) // isCompleteCharacteristicSystem M T} →
      {T : Finset (ThetaCharacteristic g M) // isCompleteCharacteristicSystem M T} :=
    fun T => ⟨T.1.map σ.toEmbedding, hσ T.1 T.2⟩
  have hF : Function.Injective F := fun T T' h =>
    Subtype.ext (Finset.map_injective σ.toEmbedding (congrArg Subtype.val h))
  obtain ⟨T', hT'⟩ := Finite.injective_iff_surjective.mp hF ⟨T, hT⟩
  have e : T.map σ.symm.toEmbedding = T'.1 := by
    have hTMap : T'.1.map σ.toEmbedding = T := congrArg Subtype.val hT'
    rw [← hTMap]
    ext x
    simp [Finset.mem_map_equiv]
  rw [e]
  exact T'.2

lemma toBlocks21_mul2 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₂₁ = γ'.toBlocks₂₁ * γ.toBlocks₁₁ + γ'.toBlocks₂₂ * γ.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

lemma toBlocks22_mul2 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₂₂ = γ'.toBlocks₂₁ * γ.toBlocks₁₂ + γ'.toBlocks₂₂ * γ.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

lemma automorphy_factor_mul_identity (A B C D C' D' τ : Matrix (Fin g) (Fin g) ℂ)
    (h : (C * τ + D)⁻¹ * (C * τ + D) = 1) :
    (C' * A + D' * C) * τ + (C' * B + D' * D) =
      (C' * ((A * τ + B) * (C * τ + D)⁻¹) + D') * (C * τ + D) := by
  have e : C' * ((A * τ + B) * (C * τ + D)⁻¹) * (C * τ + D) = C' * (A * τ + B) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [Matrix.add_mul _ D', e]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

lemma automorphyFactor_mul (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : IsUnit (symplecticDenominator γ τ).det) :
    symplecticDenominator (γ' * γ) τ =
      symplecticDenominator γ' (symplecticAction2 γ τ) * symplecticDenominator γ τ := by
  have hinv := nonsing_inv_mul _ hτ
  simp only [symplecticDenominator, symplecticAction2, symplecticNumerator] at hinv ⊢
  rw [toBlocks21_mul2, toBlocks22_mul2, Matrix.map_add, Matrix.map_add, map_intCast_mul3,
    map_intCast_mul3, map_intCast_mul3, map_intCast_mul3]
  exact automorphy_factor_mul_identity _ _ _ _ _ _ _ hinv
  all_goals exact fun a b => Int.cast_add a b

lemma automorphy_factor_one (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticDenominator 1 τ = 1 := by
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j
    simp [toBlocks₂₁, one_apply]
  have hOneBottomRight : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j
    simp [toBlocks₂₂, one_apply]
  simp [symplecticDenominator, h21, hOneBottomRight]

lemma fin_cast_div_eq {M : ℕ} (a : Fin g → Fin M) :
    (fun j => ((a j : ℕ) : ℝ) / M) = fun j => (((a j : ℕ) : ℤ) : ℝ) / M := by
  simp only [Int.cast_natCast]

lemma exp_dot_div_pow_eq_one {M : ℕ} (hM : 0 < M) (a b : Fin g → ℤ) :
    exp (2 * Real.pi * I * (((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (b j : ℝ) / M : ℝ) : ℂ)) ^
      (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine exp_pow_eq_one_of_mul_eq (8 * (a ⬝ᵥ b)) ?_
  rw [dot_div_div_eq]
  push_cast
  field_simp

end ArithmeticCore.AbelianHeights2.LogForms2
