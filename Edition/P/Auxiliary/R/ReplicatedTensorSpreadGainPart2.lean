/- Reading edition
Shows replication of a tensor over copies preserves nonvanishing and commutes with tensor
products and powers, then proves spread gain is additive under products, scales under
powers, and holds for diagonal indicators and chained configurations.
-/

module

public import P.Auxiliary.S.SpreadGainAndChainedConfigurationsPart3
import P.Auxiliary.T.TrapezoidSpreadGainEstimatePart2
import P.Auxiliary.R.ReplicationAndSupportIntegralsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open Flat (halfSupportIntegral)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section replicate3
variable {A : Type} [Fintype A]

private theorem replicate_ne_zero [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    replicate3 T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [FlatValuationAveraging.replicated_tensor_apply T (Classical.arbitrary A)] using hx

private theorem replicate_tensor [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    replicate3 (tensor2 S T) A = tensor2 (replicate3 S A) (replicate3 T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [tensor2, FlatValuationAveraging.replicated_tensor_apply _ a₀]
  split_ifs <;> first | rfl | (simp only [Prod.ext_iff, forall_and] at *; tauto) | simp

private theorem replicate_tensor_pow [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) :
    replicate3 (scale2 n T) A = scale2 n (replicate3 T A) := by
  funext z
  obtain ⟨a₀⟩ := ‹Nonempty A›
  simp only [scale2, FlatValuationAveraging.replicated_tensor_apply _ a₀]
  split_ifs with h
  · exact prod_congr rfl fun i _ => (if_pos fun v a => congrFun (h v a) i).symm
  · push_neg at h
    obtain ⟨v, a, hva⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hva
    exact (prod_eq_zero (mem_univ i) (if_neg fun h' => hi (h' v a))).symm

end replicate3

theorem HasSpreadGain.tensor2 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c c' : ℝ}
    (hS : S ≠ 0) (hT : T ≠ 0) (h : HasSpreadGain G S y c) (h' : HasSpreadGain G T y c') :
    HasSpreadGain G (tensor2 S T) y (c + c') := by
  intro A _ _ _ k
  rw [replicate_tensor, G.mul _ _ _ hS hT, G.mul _ _ _ (replicate_ne_zero hS) (replicate_ne_zero hT)]
  linarith [h A k, h' A k]

theorem HasSpreadGain.scale2 {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c : ℝ} (hT : T ≠ 0)
    (h : HasSpreadGain G T y c) (n : ℕ) : HasSpreadGain G (scale2 n T) y (n * c) := by
  intro A _ _ _ k
  rw [replicate_tensor_pow, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) (Nat.cast_nonneg (α := ℝ) n)]

theorem diagonal_indicator_growth_bound (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    {S : Finset V} (hS : S.Nonempty) (y : V → EuclideanPlane) :
    HasSpreadGain G (diagonalIndicator (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let D : Option (Sᶜ : Finset V) → Finset V := fun i => i.elim S fun v => {v.1}
  let idx : V → Option (Sᶜ : Finset V) := fun v =>
    if hWitness : v ∈ S then none else some ⟨v, mem_compl.2 hWitness⟩
  have hIdxNone : ∀ v ∈ S, idx v = none := fun v hWitness => dif_pos hWitness
  have hout : ∀ v (hWitness : v ∉ S), idx v = some ⟨v, mem_compl.2 hWitness⟩ := fun v hWitness => dif_neg hWitness
  have hm : ∀ v (a : A), (v, a) ∈ D (idx v) ×ˢ univ := fun v a => mem_product.2 ⟨by
    by_cases hWitness : v ∈ S
    · rwa [hIdxNone v hWitness]
    · rw [hout v hWitness]; exact mem_singleton_self _, mem_univ _⟩
  have hD : ∀ i, (D i).Nonempty := fun i => i.rec hS fun _ => singleton_nonempty _
  have hres : RatRestricts (bigTensor fun i => diagonalIndicator (A := M) (D i ×ˢ (univ : Finset A)))
      (replicate3 (diagonalIndicator (A := M) S) A) := by
    refine RatRestricts.sub' (fun p w => w (idx p.1)) fun x => ?_
    rw [bigTensor, FlatValuationAveraging.replicated_tensor_apply _ a₀]
    simp only [diagonalIndicator]
    split_ifs with hP hQ
    · refine prod_eq_one fun i _ => if_pos ?_
      rcases i with _ | v
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        have hu' : u ∈ S := (mem_product.1 hu).1
        have hw' : w ∈ S := (mem_product.1 hw).1
        have e := (hP u a).trans ((hQ u hu' w hw').trans (hP w b).symm)
        rwa [hIdxNone u hu', hIdxNone w hw'] at e
      · rintro ⟨u, a⟩ hu ⟨w, b⟩ hw
        obtain rfl : u = v.1 := mem_singleton.1 (mem_product.1 hu).1
        obtain rfl : w = v.1 := mem_singleton.1 (mem_product.1 hw).1
        have e := (hP v.1 a).trans (hP v.1 b).symm
        rwa [hout v.1 (mem_compl.1 v.2)] at e
    · refine prod_eq_zero (mem_univ none) (if_neg fun h => hQ fun u hu w hw => ?_)
      rw [hIdxNone u hu, hIdxNone w hw]
      exact h (u, a₀) (mem_product.2 ⟨hu, mem_univ _⟩) (w, a₀) (mem_product.2 ⟨hw, mem_univ _⟩)
    · push_neg at hP
      obtain ⟨v, a, hva⟩ := hP
      exact prod_eq_zero (mem_univ (idx v)) (if_neg fun h => hva (h _ (hm v a) _ (hm v a₀)))
  have hk : Measure2.imageHalfSupportIntegral k (univ : Finset A) = halfSupportIntegral k := by simp [Measure2.imageHalfSupportIntegral, halfSupport_eq_halfPerimeter]
  have hGValEq : ∀ i, G.val (mkLabeled (diagonalIndicator (A := M) (D i ×ˢ (univ : Finset A)))
      fun p : V × A => y p.1 + k p.2) =
        (Measure2.imageHalfSupportIntegral y (D i) + halfSupportIntegral k) * Real.log (Fintype.card M) :=
    fun i => by
      rw [G.val_uniform, Measure2.g_eq_volume G (fun p : V × A => y p.1 + k p.2)
        ((hD i).product univ_nonempty),
        Measure2.volume_product_add y k (hD i) univ_nonempty, hk]
  have hle := G.upper_companion hres fun p : V × A => y p.1 + k p.2
  rw [G.bigTensor _ (fun i => diagonal_ne_zero _) _, Fintype.sum_option] at hle
  simp only [hGValEq] at hle
  simp only [D, Option.elim, Measure2.imageHalfSupportIntegral, coe_singleton, Set.image_singleton, halfPerimeter_singleton,
    zero_add, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hle
  rw [G.val_uniform, Measure2.g_eq_volume G y hS, Measure2.imageHalfSupportIntegral]
  linarith

theorem HasSpreadGain.extend2 {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v))
    (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : HasSpreadGain G S y c ↔ HasSpreadGain G T y c := by
  have hE : Equivalent S T := ⟨IntRestricts.extend2 e he h h0, IntRestricts.sub' e fun z => (h z).symm⟩
  have hA : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A],
      Equivalent (replicate3 S A) (replicate3 T A) := by
    intro A _ _ _
    obtain ⟨a₀⟩ := ‹Nonempty A›
    have h' : ∀ z, replicate3 S A (fun p => e p.1 (z p)) = replicate3 T A z := fun z => by
      rw [FlatValuationAveraging.replicated_tensor_apply _ a₀, FlatValuationAveraging.replicated_tensor_apply _ a₀, h]
      exact Measure2.ite_eq_of_iff (forall_congr' fun v => forall_congr' fun _ => (he v).eq_iff)
    have hRangeMem : ∀ x, replicate3 S A x ≠ 0 → ∀ p, x p ∈ Set.range (e p.1) := by
      rintro x hx ⟨v, a⟩
      rw [FlatValuationAveraging.replicated_tensor_apply _ a₀] at hx
      split_ifs at hx with hc
      · exact hc v a ▸ h0 _ hx v
      · exact (hx rfl).elim
    exact ⟨IntRestricts.extend2 (fun p => e p.1) (fun p => he p.1) h' hRangeMem,
      IntRestricts.sub' (fun p => e p.1) fun z => (h' z).symm⟩
  exact forall_congr' fun A => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun k => by rw [G.congr hE, G.congr (hA A)]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem ChainedSymmetricConfig.flat_val_le_support_bound (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (mkLabeled T (trapezoidPositions ξ L)) ≤ (L - 1) * logFiberCard T (.inl true) + logFiberCard T (.inl false) +
      layerIntegral T ξ + logFiberCard T (.inl false) * Y ^ 2 / 4 :=
  Measure2.triangle_value_le_of_one_le h G hL

theorem ChainedSymmetricConfig.shifted_config_bound (h : ChainedSymmetricConfig T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D)
    (hδ : 0 ≤ δ) (hLogFiberLe2 : logFiberCard T (.inl false) ≤ logFiberCard T (.inl true) + δ)
    (hQ : ∀ s, logFiberCard T (.inl s) * Y ^ 2 ≤ Q) :
    HasUniformSpreadGain T (trapezoidPositions ξ L) (L * logFiberCard T (.inl true) + layerIntegral T ξ - D)
      (logFiberCard T (.inl true) - 4 * (D + δ + Q) / L) :=
  fun G hf => Measure2.triangle_growth_of_error_bounds h G hL hLogFiberLe2 hQ hf hD hδ
end chain

end AuxiliaryTheory.PlanarValuation
