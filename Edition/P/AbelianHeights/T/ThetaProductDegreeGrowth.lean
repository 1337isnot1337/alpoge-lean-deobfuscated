/- Reading edition
Bounds the total degree of theta coordinate products by 4^g and shows both 4^g and the
number of characteristic maps are dominated by iterates of a growth function.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.AbelianHeights.W.WeightedThetaPresentationPolynomials

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

variable {g M : ℕ}

theorem BoundedPresentation2.exists_bounded_generators_up_to_factorial {G : ℕ → ℕ} (hG : IsAdmissibleGrowth G) {P : NormalThetaPresentation g M} {s : ℕ}
    (hP : BoundedPresentation2 P s) : ∃ f : Fin (G s) → MvPolynomial P.PresentationVariable2 ℤ,
      (∀ j, f j ∈ P.relationIdeal2 ∧ Bounded2 (G s) (f j)) ∧
        ∀ F ∈ P.relationIdeal2, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f) := by
  obtain ⟨τ, _, y, h, hcard, hι, hw⟩ := hP.sized
  have hFiberEval : (IndependentParameterField.mk (ThetaFiberFractionField g) τ y h).StructuralData s fun l => baseFractionToFiberField g (P.generator4 l) := by
    refine ⟨hcard, ?_, fun l => hw (Sum.inl l)⟩
    rw [Fintype.card_sum] at hι
    exact le_trans (Nat.le_add_right _ _) hι
  obtain ⟨f, hf, hfProp⟩ := hG.2.2.1 (IndependentParameterField.mk (ThetaFiberFractionField g) τ y h) s P.PresentationVariable2 (fun l => baseFractionToFiberField g (P.generator4 l)) hFiberEval
  have hcomp : ∀ F : MvPolynomial P.PresentationVariable2 ℤ,
      aeval (fun l => baseFractionToFiberField g (P.generator4 l)) F = baseFractionToFiberField g (aeval P.generator4 F) := by
    intro F
    exact (comp_aeval_apply P.generator4 (baseFractionToFiberField g).toIntAlgHom F).symm
  have hrel : differenceChartEquations (fun l => baseFractionToFiberField g (P.generator4 l)) = P.relationIdeal2 := by
    ext F
    rw [RingHom.mem_ker, NormalThetaPresentation.relationIdeal2, RingHom.mem_ker]
    rw [hcomp]
    exact map_eq_zero_iff _ (baseFractionToFiberField g).injective
  rw [hrel] at hf hfProp
  exact ⟨f, hf, hfProp⟩

theorem thetaProduct_totalDegree_le {η : Type} (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) :
    (selectedThetaMonomial (η := η) σ).totalDegree ≤ 4 ^ g := by
  unfold selectedThetaMonomial
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_of_eq ?_
  calc ∑ i : ThetaCharacteristic g 2, (X (Sum.inl (σ i)) : MvPolynomial (ThetaCharacteristic g M ⊕ η) ℤ).totalDegree
      = ∑ _i : ThetaCharacteristic g 2, 1 := by simp [totalDegree_X]
    _ = 4 ^ g := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ThetaCharacteristic,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
      norm_num

private theorem four_pow_mul_two_mul_add_one_le (n : ℕ) : 4 ^ n * (2 * n + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by nlinarith)

theorem four_pow_le_growth_of_le {G : ℕ → ℕ} (hG : Good G) {s : ℕ} (hs : g ≤ s) : 4 ^ g ≤ G s := by
  have h := four_pow_mul_two_mul_add_one_le s
  calc 4 ^ g ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    _ ≤ 4 ^ s * (2 * s + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (s + 2) ^ (s + 2) := h
    _ ≤ G s := hG.2 s

theorem card_characteristic_maps_le_growth {G : ℕ → ℕ} (hG : Good G) {s : ℕ} (hs : g + M ≤ s) :
    card (ThetaCharacteristic g 2 → ThetaCharacteristic g M) ≤ G (G s) := by
  set B := G s
  have hB : (s + 2) ^ (s + 2) ≤ B := hG.2 s
  have hsB : s ≤ B := le_trans (le_trans (Nat.le_add_right s 2) (Nat.le_self_pow (by omega) _)) hB
  have he : 2 * g * 4 ^ g ≤ B + 2 := by
    have h1 : 2 * g * 4 ^ g ≤ 4 ^ s * (2 * s + 1) := by
      calc 2 * g * 4 ^ g ≤ (2 * s + 1) * 4 ^ s :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 4 ^ s * (2 * s + 1) := mul_comm _ _
    have := four_pow_mul_two_mul_add_one_le s
    omega
  have hcard : card (ThetaCharacteristic g 2 → ThetaCharacteristic g M) = M ^ (2 * g * 4 ^ g) := by
    simp only [ThetaCharacteristic, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← mul_pow]
    rw [← pow_two, ← pow_mul, ← pow_mul]
    ring_nf
  rw [hcard]
  calc M ^ (2 * g * 4 ^ g) ≤ (B + 2) ^ (2 * g * 4 ^ g) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) he
    _ ≤ G B := hG.2 B

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
