/- Reading edition
Defines embedTwoSlot and vanishing spaces. In char p, localVanishingSpace and weight
bounds decompose embedTwoSlot P * R into truncated vanishing and high slot-6 terms.
-/

module
public import P.CoordinateModels.L.LocalJetsAndAuxiliaryPolynomialSpaces
public import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.CoordinateModels.P.ParameterSlotAndRhoPolynomial

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def embedTwoSlot : CoordPolynomial K (constantDepth 2 (m + 1)) →ₐ[K] CoordPolynomial K (sevenSlotDepth (m + 1)) :=
  ev K _ ![wittVariables p (sevenSlotDepth (m + 1)) K 0, wittVariables p (sevenSlotDepth (m + 1)) K 1]

def signatureVanishingSpace (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (CoordPolynomial K (sevenSlotDepth (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, translatedWeightAbove _ K (integerWittPoint p K (sig v e z)) (indicatorWeight2 activeSlots) θ

def pairSignatureVanishingSpace (v : Fin 3) (θ : ℝ) : Submodule K (CoordPolynomial K (sevenSlotDepth (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, translatedWeightAbove _ K (integerWittPoint p K (pairSignature v z)) (indicatorWeight2 Finset.univ) θ

variable {p K m}

omit [Fact p.Prime] in
private theorem embedTwoSlot_eq_ev : embedTwoSlot p K m = ev K _ fun k => wittVariables p (sevenSlotDepth (m +
    1)) K (SevenSlotEmbedding.selectedCoordinates k) := by
  rw [embedTwoSlot]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem embedTwoSlot_mem_weight_le {ω : Fin 7 → ℝ} {γ : ℝ} {P : CoordPolynomial K (constantDepth 2 (m + 1))} (h :
    P ∈ weightAtMost p _ K ![ω 0, ω 1] γ) :
    embedTwoSlot p K m P ∈ weightAtMost p _ K ω γ := by
  have hω : ![ω 0, ω 1] = fun k => ω (SevenSlotEmbedding.selectedCoordinates k) := by funext k; fin_cases k <;> rfl
  rw [embedTwoSlot_eq_ev, SevenSlotEmbedding.ev_genericWitt_eq_rename (SevenSlotEmbedding.constantDepth_eq_rootSlot (m + 1))]
  exact SevenSlotEmbedding.rename_mem_weightedSubmodule _ (hω ▸ h)

theorem embedTwoSlot_mul_mem_vanishing_sup_weight_gt [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N :
    ℝ} {P : CoordPolynomial K (constantDepth 2 (m + 1))}
    {R : CoordPolynomial K (sevenSlotDepth (m + 1))} (hP : P ∈ localVanishingSpace p K m v e g₀) (hδ :
        P ∈ weightAtMost p _ K 1 δ) (hR : R ∈ weightAtMost p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    embedTwoSlot p K m P * R ∈ (signatureVanishingSpace p K m v e θ ⊓ truncatedSpace p _ K N) ⊔ (weightAbove p _ K
        (indicatorWeight2 {6}) g ⊓ truncatedSpace p _ K N) := by
  rw [embedTwoSlot_eq_ev, SevenSlotEmbedding.ev_eq_sum_deriv_mul v e, Finset.sum_mul]
  refine sum_mem fun I _ => ?_
  have hDegCalc := SevenSlotEmbedding.mem_weightBelow_of_atMost (mul_mem_weightAtMost
      (SevenSlotEmbedding.deriv_term_mem_weightAtMost v e hδ I) hR) hN
  by_cases hI : θ < indexWeight p 1 I
  ·
    refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hDegCalc⟩
    rw [mul_comm (SevenSlotEmbedding.embedCoordPoly K m v _), mul_assoc]
    exact mul_mem_vanishing_space (SevenSlotEmbedding.indicatorWeight_nonneg _)
        (SevenSlotEmbedding.signatureDiff_monomial_mem_translatedAbove v e z hI) _
  ·
    obtain ⟨B, hB⟩ := SevenSlotEmbedding.parameter_pow_dvd_embed v (mem_local_jet_space_iff.1 hP I)
    have hk : g + θ < ⌊g₀ - (e + m + 1) * indexWeight p 1 I⌋₊ := by
      have h1 : (e + m + 1 : ℝ) * indexWeight p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith [Nat.sub_one_lt_floor (g₀ - (e + m + 1) * indexWeight p 1 I)]
    rw [hB, mul_assoc, mul_assoc] at hDegCalc ⊢
    exact SevenSlotEmbedding.split v e hk hDegCalc

end AuxiliaryTheory.CoordinateModels.WittPolynomials
