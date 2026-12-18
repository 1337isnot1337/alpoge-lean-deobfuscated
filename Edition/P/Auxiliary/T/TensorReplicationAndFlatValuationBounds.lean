/- Reading edition
Uses replication to prove spread gains for products, powers and nonempty diagonals. For chained
symmetric data, gives a trapezoid valuation bound and a uniform spread gain under error bounds.
-/

module

public import P.Auxiliary.S.SpreadGainAndChainedConfigurations
import P.Auxiliary.T.TriangularLabelGrowthEstimates

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section replicate3
variable {A : Type} [Fintype A]

open Classical in
private theorem replicate_eq_of_basepoint (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    replicate3 T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [replicate3, sum_eq_single fun v => z (v, a₀)]
  · exact SupportQuotientGeometry.ite_eq_of_iff Prod.forall
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

private theorem replicate_ne_zero [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : replicate3 T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [replicate_eq_of_basepoint T (Classical.arbitrary A)] using hx

private theorem replicate_tensor [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    replicate3 (tensor2 S T) A = tensor2 (replicate3 S A) (replicate3 T A) := by
  funext z
  simp only [tensor2, replicate_eq_of_basepoint _ (Classical.arbitrary A), ite_zero_mul_ite_zero]
  exact SupportQuotientGeometry.ite_eq_of_iff ⟨fun h => ⟨fun v a => congrArg Prod.fst (h v a), fun v a => congrArg Prod.snd (h v a)⟩,
    fun h v a => Prod.ext (h.1 v a) (h.2 v a)⟩

private theorem replicate_tensor_pow [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) : replicate3 (tensorPow n T) A = tensorPow n (replicate3 T A) := by
  funext z
  simp only [tensorPow, replicate_eq_of_basepoint _ (Classical.arbitrary A), prod_ite_zero]
  exact SupportQuotientGeometry.ite_eq_of_iff ⟨fun h i _ v a => congrFun (h v a) i, fun h v a => funext fun i => h i (mem_univ i) v a⟩

end replicate3

private theorem prod_indicator_eq_indicator {ι : Type} [Fintype ι] {p : ι → Prop} {_ : DecidablePred p} {q : Prop}
    {_ : Decidable q} (h : (∀ i, p i) ↔ q) : (∏ i, if p i then (1 : ℚ) else 0) = if q then 1 else 0 :=
  Fintype.prod_boole.trans (SupportQuotientGeometry.ite_eq_of_iff h)

theorem HasSpreadGain.tensor2 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c c' : ℝ} (hS : S ≠ 0)
    (hT : T ≠ 0) (h : HasSpreadGain G S y c) (h' : HasSpreadGain G T y c') : HasSpreadGain G (tensor2 S T) y (c + c') := by
  intro A _ _ _ k
  rw [replicate_tensor, G.mul _ _ _ hS hT, G.mul _ _ _ (replicate_ne_zero hS) (replicate_ne_zero hT)]
  linarith [h A k, h' A k]

theorem HasSpreadGain.tensorPow {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c : ℝ} (hT : T ≠ 0) (h : HasSpreadGain G T y c)
    (n : ℕ) : HasSpreadGain G (tensorPow n T) y (n * c) := by
  have _ := hT
  intro A _ _ _ k
  rw [replicate_tensor_pow, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) n.cast_nonneg]

theorem diagonal_indicator_growth_bound (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {S : Finset V}
    (hS : S.Nonempty) (y : V → EuclideanPlane) :
    HasSpreadGain G (diagonalIndicator (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  let D : Option ↥Sᶜ → Finset V := fun i => i.elim S fun v => {v.1}
  have hD : ∀ i, (D i).Nonempty := by rintro (_ | v); exacts [hS, singleton_nonempty _]
  let idx : V → Option ↥Sᶜ := fun v => if hWitness : v ∈ S then none else some ⟨v, mem_compl.2 hWitness⟩
  have hidx : ∀ i v, v ∈ D i ↔ idx v = i := by
    rintro (_ | u) v <;> by_cases hWitness : v ∈ S <;> simp [D, idx, hWitness, Subtype.ext_iff]
    exact fun h => mem_compl.1 u.2 (h ▸ hWitness)
  have block : ∀ i, G.val (mkLabeled (diagonalIndicator (A := M) (D i ×ˢ univ)) fun p : V × A => y p.1 + k p.2) =
      (SupportQuotientGeometry.imageHalfSupportIntegral y (D i) + halfSupportIntegral k) * Real.log (Fintype.card M) := fun i => by
    rw [G.val_uniform, SupportQuotientGeometry.g_eq_image_half_support G (fun p : V × A => y p.1 + k p.2) ((hD i).product univ_nonempty),
      SupportQuotientGeometry.imageHalfSupportIntegral_product_add y k (hD i) univ_nonempty, halfSupport_eq_halfPerimeter, ← Set.image_univ, ← coe_univ]
    rfl
  have res : RatRestricts (bigTensor (X := fun _ _ => M) fun i => diagonalIndicator (A := M) (D i ×ˢ (univ : Finset A)))
      (replicate3 (diagonalIndicator (A := M) S) A) := RatRestricts.sub' (fun p z => z (idx p.1)) fun z => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    simp only [bigTensor, replicate_eq_of_basepoint _ a₀, diagonalIndicator, ← ite_and]
    refine prod_indicator_eq_indicator ⟨fun h => ⟨fun v a => ?_, fun u hu v hWitness => ?_⟩, fun h i p hp p' hp' => ?_⟩
    · exact h (idx v) _ (by simp [hidx]) _ (by simp [hidx])
    · rw [(hidx none u).1 hu, (hidx none v).1 hWitness]
      exact h none _ (by simpa) _ (by simpa)
    · have hi := (hidx i _).1 (mem_product.1 hp).1
      have hi' := (hidx i _).1 (mem_product.1 hp').1
      have h1 := h.1 p.1 p.2
      have h2 := h.1 p'.1 p'.2
      rw [hi] at h1
      rw [hi'] at h2
      rw [h1, h2]
      rcases i with _ | u
      · simpa only [hi, hi'] using h.2 _ (mem_product.1 hp).1 _ (mem_product.1 hp').1
      · rw [mem_singleton.1 (mem_product.1 hp).1, mem_singleton.1 (mem_product.1 hp').1]
  refine le_trans (le_of_eq ?_) (G.val_le_of_ratRestricts res _)
  have hSingletonVolumeZero : ∀ v, SupportQuotientGeometry.imageHalfSupportIntegral y {v} = 0 := fun v => by rw [SupportQuotientGeometry.imageHalfSupportIntegral, coe_singleton, Set.image_singleton, halfPerimeter_singleton]
  rw [G.bigTensor _ fun i => diagonal_ne_zero _, G.val_uniform, SupportQuotientGeometry.g_eq_image_half_support G y hS, sum_congr rfl fun i _ => block i]
  simp only [Fintype.sum_option, D, Option.elim, hSingletonVolumeZero, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem HasSpreadGain.extend2 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v)) (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : HasSpreadGain G S y c ↔ HasSpreadGain G T y c := by
  classical
  have base := G.congr ⟨IntRestricts.extend2 e he h h0, IntRestricts.sub' e fun z => (h z).symm⟩ y
  refine forall₄_congr fun A _ _ _ => forall_congr' fun k => ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h' : ∀ z : ∀ p : V × A, Y p.1, replicate3 S A (fun p => e p.1 (z p)) = replicate3 T A z := fun z => by
    simp only [replicate_eq_of_basepoint _ a₀, h]
    exact SupportQuotientGeometry.ite_eq_of_iff (forall₂_congr fun v _ => (he v).eq_iff)
  have hCoordMemRange : ∀ z, replicate3 S A z ≠ 0 → ∀ p, z p ∈ Set.range (e p.1) := fun z hz p => by
    rw [replicate_eq_of_basepoint _ a₀, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    exact (hz.1 p.1 p.2).symm ▸ h0 _ hz.2 p.1
  have hEquiv : Equivalent (replicate3 S A) (replicate3 T A) := ⟨IntRestricts.extend2 (fun p : V × A => e p.1) (fun p => he p.1) h' hCoordMemRange,
    IntRestricts.sub' (fun p : V × A => e p.1) fun z => (h' z).symm⟩
  rw [base, G.congr hEquiv]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem ChainedSymmetricConfig.flat_val_le_support_bound (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (mkLabeled T (trapezoidPositions ξ L)) ≤ (L - 1) * logCoordSupportCard T (.inl true) + logCoordSupportCard T (.inl false) + layerIntegral T ξ +
      logCoordSupportCard T (.inl false) * Y ^ 2 / 4 := SupportQuotientGeometry.triangle_value_le_of_one_le h G hL

theorem ChainedSymmetricConfig.uniform_spread_gain (h : ChainedSymmetricConfig T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hLogFiberLe : logCoordSupportCard T (.inl false) ≤ logCoordSupportCard T (.inl true) + δ) (hQ : ∀ s, logCoordSupportCard T (.inl s) * Y ^ 2 ≤ Q) :
    HasUniformSpreadGain T (trapezoidPositions ξ L) (L * logCoordSupportCard T (.inl true) + layerIntegral T ξ - D)
      (logCoordSupportCard T (.inl true) - 4 * (D + δ + Q) / L) := fun G hf => SupportQuotientGeometry.triangle_growth_of_error_bounds h G hL hLogFiberLe hQ hf hD hδ
end chain

end AuxiliaryTheory.PlanarValuation
