/- Reading edition
Computes the product index cardinality as three times |G1|·|G|, bounds fibered permutation
levels, and combines these estimates to obtain a transfer step with loss factor 192λ + 24.
-/

module

public import P.Auxiliary.T.TransferStepBudgetComposition
public import P.Auxiliary.L.LiftedPermutationExpansionTransfer

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop}

lemma card_productIndex (G₁ G : Type) [Fintype G₁] [Fintype G] :
    card (PointedDifferentialAlgebra G₁ G) = 3 * (card G₁ * card G) := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  simp [productMultiplicity, Fintype.sum_sum_type] <;> ring

private lemma levelIndex_permuted {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {level4 s : ℕ}
    {π' : D → Equiv.Perm X'} (h : LevelIndex level4 s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'}
    (fl : Q → Equiv.Perm H) (hPermValues : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) :
    LevelIndex (card H * level4) s fun q => fiberPerm ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, hY, hc⟩ := h
  refine ⟨H × Y, inferInstance, (Equiv.prodAssoc _ _ _).trans ((Equiv.prodComm _ _).trans
    ((e.prodCongr (Equiv.refl H)).trans ε)), by simpa using Nat.mul_le_mul_left _ hY,
    fun q => mem_fiberTranslationCentralizer_iff.2 ?_⟩
  choose σ v hWitness using fun u => show ∃ σ, ∃ v : Y → BinaryVector s, ∀ y w,
      pm q u (e (y, w)) = e (σ y, w + v y) from (hPermValues q u).elim
    (fun h1 => ⟨id, 0, by simp [h1]⟩) fun ⟨i, hi⟩ => by rw [hi]; exact mem_fiberTranslationCentralizer_iff.1 (hc i)
  exact ⟨fun p => (fl q p.1, σ p.1 p.2), fun p => v p.1 p.2, fun ⟨u, y⟩ w => by simp [hWitness]⟩

private lemma potential_product_le {x d h c t lam : ℕ} {g y Ψ leftMap2 Φ realBound : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d)
    (hx : x ≤ realBound) (hy0 : 0 ≤ y) (hy : y ≤ realBound) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (hAuxBound20 : g * leftMap2 ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * leftMap2 ≤ (192 * lam + 24) * Φ + t * realBound ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have h3 : (x : ℝ) * x ≤ realBound ^ 2 := by nlinarith
  have h4 : (x : ℝ) * y ≤ realBound ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hh : (h : ℝ) ≤ 4 * d) (by positivity : (0 : ℝ) ≤ 16 * lam + 2)) hΨ
  calc (x : ℝ) * (3 * g) * leftMap2 = 3 * x * (g * leftMap2) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c * x +           c * y) :=
      mul_le_mul_of_nonneg_left (hAuxBound20.trans (by linarith))     (by positivity)
    _ = (192 * lam + 24) * (x * d * Ψ) + 3 * c * (x * x)          + 3 * c * (x * y) := by ring
    _ ≤ (192 * lam + 24) * Φ + 3 * c * realBound ^ 2 + 3 * c *      realBound ^ 2 := by gcongr
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast    ht : (6 * c : ℝ) ≤ t) (sq_nonneg realBound)]

lemma exists_product_transfer (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁]
    [Nonempty G] {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ BinaryVector k)
    {f₁ : G₁ → Equiv.Perm (BinaryVector k)} {fl : G → Equiv.Perm (BinaryVector k)}
    (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasTranslationFactorizations 𝓕 p j fl β ld) (hR : HasBoundedTranslationRouting f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, transferStep hyp D (PointedDifferentialAlgebra G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', hc'⟩ := product_step D fl port hR c
  refine ⟨6 * c' + 4 * card D + 1, Module.finrank (ZMod 2) (BinaryVector k),
    fun 𝒜 nR N K level4 s B realBound Φ ok hy hYAux sd hΦ hPermExpansion => ?_⟩
  obtain ⟨X, _, _, π, Ψ, hPsiSpec, sym, state, hStateSpec⟩ := hPermExpansion
  have hXB : card X ≤ B := by exact_mod_cast hPsiSpec.trans sd.nodes
  have hσ : 𝒜.σ₁ ≤ B := by
    have h1 : 𝒜.z * 𝒜.σ₁ ≤ B := by exact_mod_cast (sd.active_bool_bit_count_le (by omega)).trans sd.nodes
    nlinarith [𝒜.hz.out]
  have hH : card (BinaryVector k) ≤ 4 * card D := by simpa [BinaryVector] using hk
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    unfold sym ((Nat.mul_le_mul_right level4 (by omega)).trans_lt sd.hNodesLt)
  obtain ⟨pm, hPmSpec, leftMap2, hPermValues, st, hStepSpec⟩ := hc' 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) state (sd.load_of_le (by omega)) (hStateSpec.trans hΦ)
    sd.index_le (sd.size_le_of_le (by nlinarith) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := levelIndex_permuted sym' ε hPmSpec hPermValues
  refine ⟨X, _, ‹_›, fun q => fiberPerm ε (pm q) (hPmSpec q), leftMap2, by simpa using hPsiSpec,
    ⟨Y, _, e, hY.trans (Nat.mul_le_mul_right _ (by omega)), hc⟩,
    st.mono (by omega) (by gcongr; omega) (by nlinarith) (Nat.mul_le_mul_right _ (by omega)) le_rfl,
    ?_⟩
  simp only [card_productIndex, Nat.cast_mul, Nat.cast_ofNat]
  exact potential_product_le state.nonneg2 hH hPsiSpec (by positivity) (sd.active_bool_bit_count_le (by omega)) hStateSpec (by omega) hStepSpec

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
