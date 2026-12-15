/- Reading edition
Tracks how gradient determinants, Cramer row polynomials and harmonic pairing products
transform under a theta transformation with phases and permutations of characteristics,
proving equality of fourth powers up to κ factors.
-/

import P.AbelianHeights.M.ModularThetaFormInterfaces

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open MvPolynomial Matrix PeriodLatticeRealization

namespace ModularityReduction

variable {g M : ℕ}

def characteristicPerm (S : CharacteristicPermutation g M) : Equiv.Perm (ThetaCharacteristic g M) :=
  Equiv.ofBijective S.map ⟨Finite.injective_iff_surjective.mpr S.surjective, S.surjective⟩

def harmonicIndexPerm (σ : Equiv.Perm (ThetaCharacteristic g M)) (π : Equiv.Perm (EvenChar g M)) (n D : ℕ) :
    Equiv.Perm ((Fin n → ThetaCharacteristic g M × ThetaCharacteristic g M) ×
      (Fin D → Fin n × (Fin g → EvenChar g M) × Fin g)) :=
  Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) (Equiv.prodCongr σ σ))
    (Equiv.arrowCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) π) (Equiv.refl _))))

def cramerRowScale (S : CharacteristicPermutation g M) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (q : (Fin g → EvenChar g M) × Fin g) : ℂ :=
  (∏ i ∈ Finset.univ.erase q.2, κ * S.phase (q.1 i).1) * A.det

def erasedPhaseProduct (S : CharacteristicPermutation g M) (q : (Fin g → EvenChar g M) × Fin g) : ℂ :=
  ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1

def harmonicPhaseFactor (S : CharacteristicPermutation g M) {n D : ℕ} (q : (Fin n → ThetaCharacteristic g M × ThetaCharacteristic g M) ×
    (Fin D → Fin n × (Fin g → EvenChar g M) × Fin g)) : ℂ :=
  (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) * ∏ i, erasedPhaseProduct S (q.2 i).2

variable {S : CharacteristicPermutation g M} {Ω W : Matrix (Fin g) (Fin g) ℂ} {κ : ℂ} {A : Matrix (Fin g) (Fin g) ℂ}
  {π : Equiv.Perm (EvenChar g M)}

theorem gradient_matrix_transform (h : ThetaTransformationLaws S Ω W κ A) (E : Fin g → ThetaCharacteristic g M) :
    (of fun i j => weightedThetaSeries2 {j} M Ω 0 (E i)) =
      diagonal (fun i => κ * S.phase (E i)) * (of fun i j => weightedThetaSeries2 {j} M W 0 (S.map (E i))) * A := by
  rw [Matrix.mul_assoc]
  ext i j
  rw [diagonal_mul]
  simp only [of_apply, h.gradient, mul_apply, Finset.mul_sum, mul_assoc]

theorem gradientDet_pow_four_transform (h : ThetaTransformationLaws S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (E : Fin g → EvenChar g M) :
    gradientDet M Ω E ^ 4 =
      κ ^ (4 * (g + 2)) * ((∏ i, S.phase (E i).1) * gradientDet M W (π ∘ E)) ^ 4 := by
  have hW : gradientDet M W (π ∘ E) = (of fun i j => weightedThetaSeries2 {j} M W 0 (S.map (E i).1)).det := by
    simp only [gradientDet, gradientThetaDet, Function.comp_apply, hπ]
  have hPos22 : gradientDet M Ω E = (of fun i j => weightedThetaSeries2 {j} M Ω 0 (E i).1).det := rfl
  rw [hW, hPos22, gradient_matrix_transform h fun i => (E i).1, det_mul, det_mul, det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linear_combination (κ ^ g * (∏ i, S.phase (E i).1) *
    (of fun i j => weightedThetaSeries2 {j} M W 0 (S.map (E i).1)).det) ^ 4 * h.det

theorem cramerRowPoly_linear_subst (h : ThetaTransformationLaws S Ω W κ A) (hπ : ∀ e, (π e).1 = S.map e.1)
    (q : (Fin g → EvenChar g M) × Fin g) :
    aeval (fun j => ∑ i, X i * C (A i j)) (cramerRowPoly Ω q) =
      C (cramerRowScale S κ A q) * cramerRowPoly W (π ∘ q.1, q.2) := by
  obtain ⟨E, r⟩ := q
  have hMap : (aeval (R := ℂ) fun j => ∑ i, X i * C (A i j)).mapMatrix
      ((of fun i l => C (thetaGradient2 Ω (E i) l)).updateRow r fun l => X l) =
      diagonal (Function.update (fun i => C (κ * S.phase (E i).1)) r 1) *
        (of fun i l => C (thetaGradient2 W ((π ∘ E) i) l)).updateRow r (fun l => X l) * A.map C := by
    rw [Matrix.mul_assoc]
    refine Matrix.ext fun i l => ?_
    rw [diagonal_mul]
    rcases eq_or_ne i r with rfl | hi
    · simp [updateRow_self, mul_apply]
    · simp [updateRow_ne hi, mul_apply, Function.update_of_ne hi, thetaGradient2, h.gradient, hπ,
        map_sum, Finset.mul_sum, mul_assoc]
  simp only [cramerRowPoly]
  rw [AlgHom.map_det, hMap, det_mul, det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ r),
    Finset.sdiff_singleton_eq_erase, ← RingHom.mapMatrix_apply, ← RingHom.map_det, cramerRowScale, map_mul,
    map_prod]
  ring

theorem cramerRowScale_pow_four (h : ThetaTransformationLaws S Ω W κ A) (q : (Fin g → EvenChar g M) × Fin g) :
    cramerRowScale S κ A q ^ 4 = κ ^ (4 * (g + 1)) * erasedPhaseProduct S q ^ 4 := by
  have hg : g = (g - 1) + 1 := by have := q.2.isLt; omega
  have hcard : (Finset.univ.erase q.2).card = g - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [cramerRowScale, erasedPhaseProduct, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hPowSplit : κ ^ (4 * (g + 1)) = κ ^ (4 * (g - 1)) * κ ^ 8 := by
    rw [← pow_add]
    congr 1
    omega
  rw [hPowSplit]
  linear_combination (κ ^ (g - 1) * ∏ i ∈ Finset.univ.erase q.2, S.phase (q.1 i).1) ^ 4 * h.det

theorem harmonicPairing_prod_transform (hLinearCoeff2 : ∀ c : ThetaCharacteristic g M × ThetaCharacteristic g M, IsLinearMap ℂ (harmonicPairing W c)) (h : ThetaTransformationLaws S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) (c : ThetaCharacteristic g M × ThetaCharacteristic g M) {ι : Type} (t : Finset ι)
    (F : ι → (Fin g → EvenChar g M) × Fin g) :
    harmonicPairing Ω c (∏ i ∈ t, cramerRowPoly Ω (F i)) =
      κ ^ 2 * (S.phase c.1 * S.phase c.2) * (∏ i ∈ t, cramerRowScale S κ A (F i)) *
        harmonicPairing W (S.map c.1, S.map c.2) (∏ i ∈ t, cramerRowPoly W (π ∘ (F i).1, (F i).2)) := by
  rw [h.harmonic, map_prod]
  simp only [cramerRowPoly_linear_subst h hπ]
  rw [Finset.prod_mul_distrib, ← map_prod, ← smul_eq_C_mul, (hLinearCoeff2 _).map_smul, smul_eq_mul]
  ring

theorem harmonicProduct_pow_four_transform (hLinearCoeff2 : ∀ c : ThetaCharacteristic g M × ThetaCharacteristic g M, IsLinearMap ℂ (harmonicPairing W c)) (h : ThetaTransformationLaws S Ω W κ A)
    (hπ : ∀ e, (π e).1 = S.map e.1) {n D : ℕ} (q : (Fin n → ThetaCharacteristic g M × ThetaCharacteristic g M) ×
      (Fin D → Fin n × (Fin g → EvenChar g M) × Fin g)) :
    harmonicProduct Ω q ^ 4 = κ ^ (4 * (D * (g + 1) + 2 * n)) *
      (harmonicPhaseFactor S q * harmonicProduct W (harmonicIndexPerm (characteristicPerm S) π n D q)) ^ 4 := by
  have hW : harmonicProduct W (harmonicIndexPerm (characteristicPerm S) π n D q) = ∏ j, harmonicPairing W
      (S.map (q.1 j).1, S.map (q.1 j).2) (∏ i with (q.2 i).1 = j, cramerRowPoly W (π ∘ (q.2 i).2.1, (q.2 i).2.2)) := by
    rfl
  rw [hW, harmonicProduct, Finset.prod_congr rfl fun j _ => harmonicPairing_prod_transform hLinearCoeff2 h hπ (q.1 j)
    (Finset.univ.filter fun i => (q.2 i).1 = j) fun i => (q.2 i).2, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_fiberwise]
  have hA : (∏ j : Fin n, κ ^ 2 * (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 =
      κ ^ (8 * n) * (∏ j, (S.phase (q.1 j).1 * S.phase (q.1 j).2)) ^ 4 := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hB : (∏ i, cramerRowScale S κ A (q.2 i).2) ^ 4 = κ ^ (4 * (g + 1) * D) * (∏ i, erasedPhaseProduct S (q.2 i).2) ^ 4 := by
    rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ => cramerRowScale_pow_four h (q.2 i).2,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
    ring
  rw [harmonicPhaseFactor, mul_pow, mul_pow, hA, hB]
  ring

end ModularityReduction

open ModularityReduction in
theorem modularityReduction_holds : ModularityReduction := by
  intro hAux hFiberAux4 g M hM h4
  refine ⟨fun T => ?_, fun n D T => ?_⟩
  · obtain ⟨S, π, hπ, hT⟩ := hAux g M hM h4 T
    refine ⟨S, Equiv.arrowCongr (Equiv.refl _) π, fun E => ∏ i, S.phase (E i).1, fun E => ?_,
      fun Ω W κ hPos22 hW hG => ?_⟩
    · simp [← Finset.prod_pow, S.hPhasePow]
    · obtain ⟨A, hA⟩ := hT Ω W κ hPos22 hW hG
      exact ⟨hA.null, fun E => gradientDet_pow_four_transform hA hπ E⟩
  · obtain ⟨S, π, hπ, hT⟩ := hAux g M hM h4 T
    refine ⟨S, harmonicIndexPerm (characteristicPerm S) π n D, harmonicPhaseFactor S, fun q => ?_, fun Ω W κ hPos22 hW hG => ?_⟩
    · simp [harmonicPhaseFactor, erasedPhaseProduct, mul_pow, ← Finset.prod_pow, S.hPhasePow]
    · obtain ⟨A, hA⟩ := hT Ω W κ hPos22 hW hG
      exact ⟨hA.null, fun q => harmonicProduct_pow_four_transform (fun c => (hFiberAux4 g M W c hW).1) hA hπ q⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
