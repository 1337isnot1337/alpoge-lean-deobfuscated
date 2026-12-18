/- Reading edition
Proves |productIndex G1 G| = 3|G1||G|, lifts HasBinaryTranslationFibers by |H|, and from 2^k
≤ 4|D|, a port, translation factorizations, and λ-routing gives a (192λ+24) transferStep.
-/

module

public import P.Auxiliary.T.TransferStepComposition
public import P.Auxiliary.G.GroupProductStep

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

lemma card_productIndex (G₁ G : Type) [Fintype G₁] [Fintype G] : card (productIndex G₁ G) = 3 * (card G₁ * card G) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simp [productMultiplicity]
  ring

private lemma fiberPerm_translationFibers {D Q X X' H : Type} [Fintype X] [Fintype X'] [Fintype H] {level4 s : ℕ}
    {π' : D → Equiv.Perm X'} (h : HasBinaryTranslationFibers level4 s π') (ε : X' × H ≃ X) {pm : Q → H → Equiv.Perm X'} (fl : Q → Equiv.Perm H)
    (hPmMem : ∀ q u, pm q u = 1 ∨ ∃ i, pm q u = π' i) : HasBinaryTranslationFibers (card H * level4) s fun q => fiberPerm ε (pm q) (fl q) := by
  obtain ⟨Y, _, e, hCardLe31, comm⟩ := h
  refine ⟨H × Y, inferInstance, ((Equiv.prodAssoc ..).trans
    ((Equiv.prodComm ..).trans (e.prodCongr (.refl _)))).trans ε, ?_, fun q => ?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_le_mul_left _ hCardLe31
  · have mem : ∀ u, pm q u ∈ fiberTranslationCentralizer e := fun u => by
      rcases hPmMem q u with h | ⟨i, h⟩ <;> rw [h]
      exacts [one_mem _, comm i]
    choose σ v hWitness using fun u => mem_fiberTranslationCentralizer_iff.1 (mem u)
    exact mem_fiberTranslationCentralizer_iff.2 ⟨fun y => (fl q y.1, σ y.1 y.2), fun y => v y.1 y.2, fun y w => by simp [hWitness]⟩

private lemma potential_product_le {x d h c t lam : ℕ} {g y Ψ psiNext Φ realBound : ℝ} (hΨ : 0 ≤ Ψ) (hh : h ≤ 4 * d) (hx : x ≤ realBound)
    (hy0 : 0 ≤ y) (hy : y ≤ realBound) (hΦ : x * d * Ψ ≤ Φ) (ht : 6 * c ≤ t)
    (hProductBound22 : g * psiNext ≤ (16 * lam + 2) * h * Ψ + c * x + c * y) :
    x * (3 * g) * psiNext ≤ (192 * lam + 24) * Φ + t * realBound ^ 2 := by
  have hh' : (h : ℝ) ≤ 4 * d := by exact_mod_cast hh
  have ht' : (6 * c : ℝ) ≤ t := by exact_mod_cast ht
  have hX : 0 ≤ realBound := hy0.trans hy
  calc x * (3 * g) * psiNext = 3 * x * (g * psiNext) := by ring
    _ ≤ 3 * x * ((16 * lam + 2) * h * Ψ + c * x +           c * y) := by gcongr
    _ ≤ 3 * x * ((16 * lam + 2) * (4 * d) * Ψ + c           * realBound + c * realBound) := by gcongr
    _ = (192 * lam + 24) * (x * d * Ψ) + 6 * c * (x         * realBound) := by ring
    _ ≤ (192 * lam + 24) * Φ + t * (realBound * realBound) := by gcongr
    _ = (192 * lam + 24) * Φ + t * realBound ^ 2 := by ring

lemma exists_product_transfer (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ BinaryVector k) {f₁ : G₁ → Equiv.Perm (BinaryVector k)}
    {fl : G → Equiv.Perm (BinaryVector k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → HasTranslationFactorizations 𝓕 p j fl β ld)
    (hR : HasBoundedTranslationRouting f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ t f, transferStep hyp D (productIndex G₁ G) 1 (192 * lam + 24) 1 c t f := by
  obtain ⟨c', h⟩ := product_step D fl port hR c
  obtain ⟨t, hc, hd, h1⟩ : ∃ t, 6 * c' ≤ t ∧ 4 * card D ≤ t ∧ 1 ≤ t :=
    ⟨6 * c' + 4 * card D + 1, by omega, by omega, by omega⟩
  refine ⟨t, Module.finrank (ZMod 2) (BinaryVector k), fun 𝒜 nR N K level4 s B realBound Φ ok hy hLiftAux sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, hCardXLe, sym, state, hStateAux⟩ := H
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ := unfold sym (sd.levelBound_of_le (by omega))
  have hXB : card X ≤ B := by exact_mod_cast hCardXLe.trans sd.nodes
  have hUnitWeightLe := sd.unit_weight_lower h1
  have hσ : 𝒜.σ₁ ≤ B := by
    have hz : 0 < 𝒜.z := lt_of_lt_of_le two_pos 𝒜.hz.out
    exact (Nat.le_mul_of_pos_left _ hz).trans (by exact_mod_cast hUnitWeightLe.trans sd.nodes)
  have count : c' * (B + card X + 𝒜.σ₁) ≤ t * B :=
    calc c' * (B + card X + 𝒜.σ₁) ≤ c' * (6 * B) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * c' * B := by ring
      _ ≤ t * B := Nat.mul_le_mul_right _ hc
  obtain ⟨pm, flProd, psiNext, hPmMem, state', hStatePrimeAux⟩ := h 𝒜 X X' π π' ε v nR N K B Ψ lift ok (by omega)
    (hh _ _ _ (hy _ (Nat.le_add_right _ _) (by omega))) state (sd.load_of_le (by omega)) (hStateAux.trans hΦ)
    sd.index_le (sd.size_le_of_le (le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) count) (by omega))
  have hCardEqTwoPow : card (BinaryVector k) = 2 ^ k := by simp
  obtain ⟨Y, _, e, hCardLe31, comm⟩ := fiberPerm_translationFibers sym' ε flProd hPmMem
  refine ⟨X, _, ‹_›, _, psiNext, by rwa [one_mul], ⟨Y, _, e, hCardLe31.trans (Nat.mul_le_mul_right _ (by omega)), comm⟩,
    state'.mono (by omega) (by gcongr; omega) (Nat.add_le_add_left count _) (Nat.mul_le_mul_right _ (by omega))
      le_rfl, ?_⟩
  rw [card_productIndex]
  push_cast
  exact potential_product_le state.nonneg2 (hCardEqTwoPow ▸ hk) hCardXLe (by positivity) hUnitWeightLe hStateAux hc hStatePrimeAux

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
