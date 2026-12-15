/- Reading edition
Counts residue pairs whose coordinates borrow under extension, then combines transfer
bounds for both factors to control the shear action on the paired family.
-/

module
public import P.Zeta.T.TieredSupplyProfiles
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.ApproximateActionPerturbation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply.ShearedProductTransfer

theorem card_val_lt_mul_le {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {Q q : ℕ}
    [NeZero Q] [NeZero q] (α : σ) (β : τ) (s : Finset ((σ → ZMod Q) × (τ → ZMod q)))
    (hs : ∀ p ∈ s, (p.1 α).val < (p.2 β).val) :
    s.card * Q ≤ q * Fintype.card ((σ → ZMod Q) × (τ → ZMod q)) := by
  classical
  let e : (σ → ZMod Q) × (τ → ZMod q) ≃
      (ZMod Q × ZMod q) × (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) :=
    ((Equiv.piSplitAt α _).prodCongr (Equiv.piSplitAt β _)).trans (Equiv.prodProdProdComm _ _ _ _)
  have he : ∀ p, (e p).1 = (p.1 α, p.2 β) := fun p => rfl
  let A : Finset (ZMod Q × ZMod q) := Finset.univ.filter fun x => x.1.val < x.2.val
  have hA : A.card ≤ q * q := by
    calc A.card ≤ ((Finset.range q) ×ˢ (Finset.range q)).card := by
          refine Finset.card_le_card_of_injOn (fun x : ZMod Q × ZMod q => (x.1.val, x.2.val)) ?_ ?_
          · intro x hx
            have hx' : x.1.val < x.2.val := by simpa [A] using hx
            have h2 : x.2.val < q := ZMod.val_lt x.2
            simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, Finset.mem_product,
              Finset.mem_range]
            exact ⟨by omega, h2⟩
          · intro x _ y _ hxy
            simp only [Prod.mk.injEq] at hxy
            exact Prod.ext (ZMod.val_injective _ hxy.1) (ZMod.val_injective _ hxy.2)
      _ = q * q := by simp
  have hsub : s.map e.toEmbedding ⊆ A ×ˢ Finset.univ := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hx
    refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
    have hp' : (e p).1 = (p.1 α, p.2 β) := he p
    simp only [Equiv.coe_toEmbedding, hp', A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hs p hp
  have hcard : s.card ≤ A.card * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_map, Finset.card_product, Finset.card_univ] at h
  have hP : Fintype.card ((σ → ZMod Q) × (τ → ZMod q)) =
      Q * q * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
  rw [hP]
  calc s.card * Q ≤ A.card * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) * Q :=
        Nat.mul_le_mul_right _ hcard
    _ ≤ q * q * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q)) * Q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA)
    _ = q * (Q * q * Fintype.card (({j // j ≠ α} → ZMod Q) × ({j // j ≠ β} → ZMod q))) := by ring

theorem card_filter_snd_le (κ m k : ℕ) :
    (Finset.univ.filter fun α : Filter.CoordIndex2 κ m => (α.2 : ℕ) ≤ k).card ≤ κ * (k + 1) := by
  calc (Finset.univ.filter fun α : Filter.CoordIndex2 κ m => (α.2 : ℕ) ≤ k).card
        ≤ ((Finset.univ : Finset (Fin κ)) ×ˢ Finset.range (k + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun α : Filter.CoordIndex2 κ m => (α.1, (α.2 : ℕ))) ?_ ?_
          · intro α hα
            have hα' : (α.2 : ℕ) ≤ k := by simpa using hα
            simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, Finset.mem_product,
              Finset.mem_range, Finset.coe_univ, Set.mem_univ, Finset.mem_univ, true_and]
            omega
          · intro x _ y _ hxy
            simp only [Prod.mk.injEq] at hxy
            exact Prod.ext hxy.1 (Fin.ext hxy.2)
    _ = κ * (k + 1) := by simp

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem shear_coord_of_no_borrow {κ m k N Q q' : ℕ} [NeZero Q] {𝓔 : Finset (CoordIndex2 κ m → ℤ)} (x : weightedSimplex 𝓔 N)
    (p : (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q'))
    (hp : ∀ α, BlockIndex3.extendByZero15 (m := m) k (fun β => ((p.2 β).val : ℤ)) α ≤ ((p.1 α).val : ℤ)) :
    BlockIndex3.translate5 (k := k) 𝓔 N (residualShiftAct (N₁ := Q) x (Supply.subExtensionEquiv (κ := κ) (m := m) (k := k) Q q' p).1)
      (Supply.subExtensionEquiv (κ := κ) (m := m) (k := k) Q q' p).2 = residualShiftAct (N₁ := Q) x p.1 := by
  refine Prod.ext rfl (funext fun α => ?_)
  have hα := hp α
  simp only [BlockIndex3.translate5, residualShiftAct, liftAdd, Supply.subExtensionEquiv, Equiv.coe_fn_mk]
  unfold BlockIndex3.extendByZero15 at hα ⊢
  split_ifs at hα ⊢ with h
  · beta_reduce at hα ⊢
    generalize (p.2 (α.1, ⟨(α.2 : ℕ), Nat.lt_succ_of_le h⟩)).val = n at hα ⊢
    generalize p.1 α = a at hα ⊢
    have hn : n ≤ a.val := by exact_mod_cast hα
    have hNLtQ : n < Q := lt_of_le_of_lt hn (ZMod.val_lt a)
    have hNatCastVal : (n : ZMod Q).val = n := ZMod.val_natCast_of_lt hNLtQ
    have hsub : (a - (n : ZMod Q)).val = a.val - n := by
      rw [ZMod.val_sub (by rw [hNatCastVal]; exact hn), hNatCastVal]
    simp only [Int.cast_natCast]
    rw [hsub, Nat.cast_sub hn]
    ring
  · simp

theorem card_wraparound_le_abs {κ m k N Q q' : ℕ} [NeZero N] [NeZero Q] [NeZero q'] {𝓔 : Finset (CoordIndex2 κ m → ℤ)}
    (s : Finset (weightedSimplex 𝓔 N × ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q'))))
    (hs : ∀ x ∈ s, ∃ α, ((x.2.1 α).val : ℤ) < BlockIndex3.extendByZero15 (m := m) k (fun β => ((x.2.2 β).val : ℤ)) α) :
    s.card * Q ≤ Fintype.card (weightedSimplex 𝓔 N) *
      (κ * (k + 1) * q' * Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q'))) := by
  classical
  let F : CoordIndex2 κ m → Finset ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) := fun α =>
    Finset.univ.filter fun p => ((p.1 α).val : ℤ) < BlockIndex3.extendByZero15 (m := m) k (fun β => ((p.2 β).val : ℤ)) α
  have hF : ∀ α, (F α).card * Q ≤
      (if (α.2 : ℕ) ≤ k then q' else 0) * Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) := by
    intro α
    by_cases h : (α.2 : ℕ) ≤ k
    · rw [if_pos h]
      refine card_val_lt_mul_le α (α.1, ⟨(α.2 : ℕ), Nat.lt_succ_of_le h⟩) (F α) fun p hp => ?_
      have hp' := (Finset.mem_filter.1 hp).2
      rw [BlockIndex3.extendByZero15, dif_pos h] at hp'
      exact_mod_cast hp'
    · rw [if_neg h, zero_mul]
      have hsub : F α ⊆ ∅ := by
        intro p hp
        have hp' := (Finset.mem_filter.1 hp).2
        rw [BlockIndex3.extendByZero15, dif_neg h] at hp'
        omega
      have h0 := Finset.card_le_card hsub
      rw [Finset.card_empty, Nat.le_zero] at h0
      rw [h0, zero_mul]
  have hB : (Finset.univ.biUnion F).card * Q ≤
      κ * (k + 1) * q' * Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) := by
    calc (Finset.univ.biUnion F).card * Q ≤ (∑ α, (F α).card) * Q :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ α, (F α).card * Q := Finset.sum_mul _ _ _
      _ ≤ ∑ α : CoordIndex2 κ m, (if (α.2 : ℕ) ≤ k then q' else 0) *
            Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) :=
          Finset.sum_le_sum fun α _ => hF α
      _ = (Finset.univ.filter fun α : CoordIndex2 κ m => (α.2 : ℕ) ≤ k).card * q' *
            Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) := by
          rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ ≤ κ * (k + 1) * q' * Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_filter_snd_le κ m k))
  have hs' : s ⊆ Finset.univ ×ˢ Finset.univ.biUnion F := by
    intro x hx
    obtain ⟨α, hα⟩ := hs x hx
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨α, Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hα⟩⟩⟩
  have hc := Finset.card_le_card hs'
  rw [Finset.card_product, Finset.card_univ] at hc
  calc s.card * Q ≤ Fintype.card (weightedSimplex 𝓔 N) * (Finset.univ.biUnion F).card * Q := Nat.mul_le_mul_right _ hc
    _ = Fintype.card (weightedSimplex 𝓔 N) * ((Finset.univ.biUnion F).card * Q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hB

end ZetaTheory.BlockIndex3.Supply.ShearedProductTransfer

namespace ZetaTheory.BlockIndex3.Supply

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem le_sheared_product_of_le {w : ZeroEstimates.Setup2} {κ m k N Q q' : ℕ} [NeZero N] [NeZero Q] [NeZero q']
    {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {ξ : StructuralData w (weightedSimplex 𝓔 N)} {y₁ : StructuralData w (CoordIndex2 κ m → ZMod Q)}
    {y₂ : StructuralData w (CoordIndex2 κ k → ZMod q')} {δ₁ δ₂ S Λ e τ : ℝ}
    (h₁ : Le (residualShiftAct (𝓔 := 𝓔) (N₁ := Q)) ξ y₁ δ₁) (h₂ : Le (translate5 (k := k) 𝓔 N (N₁ := q')) ξ y₂ δ₂)
    (hM : TransferCertificate.AsympMonotone ξ S Λ e) (hSmallTermBound : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hτ : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * Q) :
    Le (residualShiftAct (𝓔 := 𝓔) (N₁ := Q)) ξ (shearedSum2 y₁ y₂) (δ₁ + δ₂ + e + Λ * hKBound6 τ S) := by
  have H1 : Le (fun (a : weightedSimplex 𝓔 N) (p : (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) => residualShiftAct (N₁ := Q) a p.1)
      ξ (pairFamily2 y₁ y₂) δ₁ :=
    TransferCertificate.le_add_right2 (TransferCertificate.le_comap_right h₁ (TransferCertificate.fst_isBalanced (Φ := CoordIndex2 κ k → ZMod q')))
      (TransferCertificate.comap2 Prod.snd (TransferCertificate.snd_isBalanced (Φ := CoordIndex2 κ m → ZMod Q)) y₂)
  have H2 : Le (fun (a : weightedSimplex 𝓔 N) (p : (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) =>
      translate5 (k := k) 𝓔 N a p.2) ξ (pairFamily2 y₁ y₂) δ₂ := by
    obtain ⟨hb, hd⟩ := TransferCertificate.le_add_right2 (TransferCertificate.le_comap_right h₂ (TransferCertificate.snd_isBalanced (Φ := CoordIndex2 κ m → ZMod Q)))
      (TransferCertificate.comap2 Prod.fst (TransferCertificate.fst_isBalanced (Φ := CoordIndex2 κ k → ZMod q')) y₁)
    refine ⟨hb, fun A X hX => ?_⟩
    have hY : (pairFamily2 y₁ y₂).Y X = (TransferCertificate.add (TransferCertificate.comap2 Prod.snd (TransferCertificate.snd_isBalanced (Φ := CoordIndex2 κ m → ZMod Q)) y₂)
        (TransferCertificate.comap2 Prod.fst (TransferCertificate.fst_isBalanced (Φ := CoordIndex2 κ k → ZMod q')) y₁)).Y X :=
      MetricCone.box_comm _ _
    rw [hY]
    exact hd A X hX
  have hTransferCombined := TransferCertificate.le_comap_right (TransferCertificate.le_comp H1 H2)
    (TransferCertificate.uniform_fibers_equiv (subExtensionEquiv (κ := κ) (m := m) (k := k) Q q'))
  refine TransferCertificate.le_push_right
    (act := fun (a : weightedSimplex 𝓔 N) (p : (CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) => residualShiftAct (N₁ := Q) a p.1)
    (actPair := residualShiftAct (𝓔 := 𝓔) (N₁ := Q)) (fun _ _ => rfl)
    (TransferCertificate.le_of_action_mostly_eq hTransferCombined (fun p => h₁.1 p.1) hSmallTermBound hτ₁ ?_ hM)
  have key : ∀ s : Finset (weightedSimplex 𝓔 N × ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q'))),
      (∀ x ∈ s, residualShiftAct (N₁ := Q) x.1 x.2.1 ≠ translate5 (k := k) 𝓔 N
        (residualShiftAct (N₁ := Q) x.1 (subExtensionEquiv (κ := κ) (m := m) (k := k) Q q' x.2).1)
        (subExtensionEquiv (κ := κ) (m := m) (k := k) Q q' x.2).2) →
      (s.card : ℝ) ≤ τ * (Fintype.card (weightedSimplex 𝓔 N) * Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q'))) := by
    intro s hs
    have hc := ShearedProductTransfer.card_wraparound_le_abs s fun x hx => by
      by_contra hno
      push_neg at hno
      exact hs x hx (ShearedProductTransfer.shear_coord_of_no_borrow x.1 x.2 hno).symm
    have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hΓ : (0 : ℝ) ≤ Fintype.card (weightedSimplex 𝓔 N) := Nat.cast_nonneg _
    have hP : (0 : ℝ) ≤ Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) := Nat.cast_nonneg _
    have hc' : (s.card : ℝ) * Q ≤ (Fintype.card (weightedSimplex 𝓔 N) : ℝ) *
        (((κ * (k + 1) * q' : ℕ) : ℝ) * Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q'))) := by
      exact_mod_cast hc
    have h1 : (Fintype.card (weightedSimplex 𝓔 N) : ℝ) *
        (((κ * (k + 1) * q' : ℕ) : ℝ) * Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q'))) ≤
        Fintype.card (weightedSimplex 𝓔 N) * (τ * Q * Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q'))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ hP) hΓ
    have h2 : (s.card : ℝ) * Q ≤
        τ * (Fintype.card (weightedSimplex 𝓔 N) * Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q'))) * Q := by
      calc (s.card : ℝ) * Q ≤ _ := hc'.trans h1
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hQ
  have gen : ∀ {pairConsistencyIndicator : weightedSimplex 𝓔 N × ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q')) → Prop} {inst : DecidablePred pairConsistencyIndicator},
      (∀ x, pairConsistencyIndicator x → residualShiftAct (N₁ := Q) x.1 x.2.1 ≠ translate5 (k := k) 𝓔 N
        (residualShiftAct (N₁ := Q) x.1 (subExtensionEquiv (κ := κ) (m := m) (k := k) Q q' x.2).1)
        (subExtensionEquiv (κ := κ) (m := m) (k := k) Q q' x.2).2) →
      ((@Finset.filter _ pairConsistencyIndicator inst Finset.univ).card : ℝ) ≤
        τ * (Fintype.card (weightedSimplex 𝓔 N) * Fintype.card ((CoordIndex2 κ m → ZMod Q) × (CoordIndex2 κ k → ZMod q'))) :=
    fun hOnFilter => key _ fun x hx => hOnFilter x (Finset.mem_filter.1 hx).2
  exact gen fun _ h => h

end ZetaTheory.BlockIndex3.Supply
