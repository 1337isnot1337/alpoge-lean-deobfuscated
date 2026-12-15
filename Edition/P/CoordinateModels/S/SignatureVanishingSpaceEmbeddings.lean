/- Reading edition
Defines the two-to-seven-slot Witt polynomial embedding and signature vanishing subspaces,
proves weight preservation under the embedding, and decomposes products of locally
vanishing polynomials into truncated signature-vanishing and last-slot high-weight parts.
-/

module
public import P.CoordinateModels.L.LocalJetVanishingAndAuxiliarySpaces
public import P.CoordinateModels.F.FrobeniusDepthReductionAndDerivativeIdeals
import P.CoordinateModels.P.ParameterSlotRhoSplitting

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def copyIndex : CoordPolynomial K (constantDepth 2 (m + 1)) →ₐ[K] CoordPolynomial K (sevenSlotDepth (m + 1)) :=
  ev K _ ![wittVariables p (sevenSlotDepth (m + 1)) K 0, wittVariables p (sevenSlotDepth (m + 1)) K 1]

def signatureVanishingSpace (v : Fin 3) (e : ℕ) (θ : ℝ) : Submodule K (CoordPolynomial K (sevenSlotDepth (m + 1))) :=
  ⨅ z : Fin 3 → ℤ, translatedWeightAbove _ K (integerWittPoint p K (sig v e z)) (indicatorWeight2 one2) θ

def pairSignatureVanishingSpace (v : Fin 3) (θ : ℝ) : Submodule K (CoordPolynomial K (sevenSlotDepth (m + 1))) :=
  ⨅ z : Fin 2 → ℤ, translatedWeightAbove _ K (integerWittPoint p K (pairSignature v z)) (indicatorWeight2 Finset.univ) θ

variable {p K m}

omit [Fact p.Prime] in
private theorem copy_index_eq_ev : copyIndex p K m = ev K _ fun k => wittVariables p (sevenSlotDepth (m + 1)) K (SevenSlotEmbedding.selectedCoordinates k) := by
  unfold copyIndex
  congr 1
  funext k
  fin_cases k <;> rfl

theorem copy_index_mem_weight_le {ω : Fin 7 → ℝ} {γ : ℝ} {P : CoordPolynomial K (constantDepth 2 (m + 1))} (h : P ∈ weightAtMost p _ K ![ω 0, ω 1] γ) :
    copyIndex p K m P ∈ weightAtMost p _ K ω γ := by
  have hω : (fun k => ω (SevenSlotEmbedding.selectedCoordinates k)) = ![ω 0, ω 1] := by
    funext k
    fin_cases k <;> rfl
  rw [copy_index_eq_ev, SevenSlotEmbedding.ev_genericWitt_eq_rename (SevenSlotEmbedding.constantDepth_eq_rootSlot (m + 1))]
  exact SevenSlotEmbedding.rename_mem_weightedSubmodule _ (hω ▸ h)

theorem copy_mul_mem_vanishing_sup_weight_gt [CharP K p] {v : Fin 3} {e : ℕ} (he : 1 ≤ e) {g₀ g θ δ ρ N : ℝ} {P : CoordPolynomial K (constantDepth 2 (m + 1))}
    {R : CoordPolynomial K (sevenSlotDepth (m + 1))} (hP : P ∈ vanishingConditions p K m v e g₀) (hδ : P ∈ weightAtMost p _ K 1 δ) (hR : R ∈ weightAtMost p _ K 1 ρ)
    (hθ : 0 ≤ θ) (hg : g + θ + (e + m + 1) * θ + 1 ≤ g₀) (hN : (e + 1) * δ + ρ < N) :
    copyIndex p K m P * R ∈ (signatureVanishingSpace p K m v e θ ⊓ truncatedSpace p _ K N) ⊔ (weightAbove p _ K (indicatorWeight2 {6}) g ⊓ truncatedSpace p _ K N) := by
  open SevenSlotEmbedding in
  rw [copy_index_eq_ev, ev_eq_sum_deriv_mul v e P, Finset.sum_mul]
  refine Submodule.sum_mem _ fun I _ => ?_
  have hProd : coordLevel K m v (ev K _ (localJetTuple p K m v e) (D p K I P)) *
      ev K _ (etaOfScale p K m v e) (monomial I 1) * R ∈ truncatedSpace p _ K N := mem_weightBelow_of_atMost (mul_mem_weightAtMost (deriv_term_mem_weightAtMost v e hδ I) hR) hN
  by_cases hI : θ < indexWeight p 1 I
  ·
    refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, hProd⟩
    rw [mul_comm (coordLevel K m v _), mul_assoc]
    exact mul_mem_vanishing_space (indicatorWeight_nonneg one2) (scaleEta_monomial_mem_translatedAbove v e z hI) _
  ·
    set s := g₀ - (e + m + 1) * indexWeight p 1 I
    have hs : g + θ + 1 ≤ s := by
      have : ((e : ℝ) + m + 1) * indexWeight p 1 I ≤ (e + m + 1) * θ :=
        mul_le_mul_of_nonneg_left (not_lt.1 hI) (by positivity)
      linarith
    have hk : g + θ < (⌊s⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one s]
    obtain ⟨B, hB⟩ := parameter_pow_dvd_embed v ((mem_vanishingConditions_iff.1 hP) I)
    rw [hB, mul_assoc, mul_assoc] at hProd ⊢
    exact split v e hk hProd

end AuxiliaryTheory.CoordinateModels.WittPolynomials
