/- Reading edition
Combines near-optimal slice estimates with transport entropy bounds to control slice base
values, take ultrafilter limits of transports, and bound prime-weighted differences of
normalized scheme values.
-/

module

public import P.Auxiliary.N.NearOptimalSliceTransportsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeTransport
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ}
  {s : PathScheme BinaryIndex ρ κ}

theorem NearOptimalSlice.sliceBaseValue_lower_bound [Nonempty ρ] {φ : WeightedValuationBounds (SchemeVertex E)} {j n : ℕ} {L K : ℝ}
    {τ : SchemeVertex E → κ ⊕ ρ → ℕ}
    (h : NearOptimalSlice φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ normalizedSchemeValue φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ sliceBaseValue φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := exists_sliceTransport h.ne
  have hβ := (hπ.of_sliceTransport h.pos h.ne).weighted_col_sum_le_sum_abs s.β
  simp only [hπ.normalized_col_sum] at hβ
  have hc : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have h1 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have hA : -|K| ≤ sliceBaseValue φ s I j L n τ + ∑ i, colCount τ i / n * s.β i + 1 / L := by
    nlinarith [h.top, mul_nonneg (sub_nonneg.2 hc) (abs_nonneg K), le_abs_self K]
  linarith

theorem sliceBaseValue_le_entropy_penalty (hs : s.IsStandard (Local2 I E)) :
    ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → typeModel s I E j n τ ≠ 0 → IsSliceTransport s.v τ π →
    sliceBaseValue (ofFlat F.toTensorValuation (schemeLabels E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - rowEntropy (normalizeTransport π n)) := by
  classical
  obtain ⟨K, hK⟩ := exists_val_upper_bound hs
  refine ⟨K, fun F j n L τ π hj hL hn h hπ => ?_⟩
  rw [sliceBaseValue, ofFlat_val, hπ.normalized_row_entropy, sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.2 hn)]
  linarith [hK F j n L τ hj hL hn h]

theorem exists_transport_entropy_approximation [Nonempty ρ] (F : Flat) (hs : s.IsStandard (Local2 I E))
    (Φ : ℕ × ℕ → WeightedValuationBounds (SchemeVertex E))
    (hΦ : ∀ p {X : SchemeVertex E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (mkLabeled T (schemeLabels E p.2 p.1)))
    (J : Functional BinaryIndex)
    (hIndexJ : ∀ β, Tendsto (fun p => normalizedSchemeValue (Φ p) (s.withShifts β) I p.2 p.1) ingredientsUltrafilter (𝓝 (J (s.withShifts β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → SchemeVertex E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in ingredientsUltrafilter, NearOptimalSlice (Φ p) s I p.2 p.1 (n p) (τ p) ∧ IsSliceTransport s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, IsTransport s.v (fun i => ∑ r, w r i) w ∧ IsSubgradient J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (transportEntropy s.v (normalizeTransport (π p) (n p)) -
        rowEntropy (normalizeTransport (π p) (n p)))) ingredientsUltrafilter
        (𝓝 (transportEntropy s.v w)) := by
  classical
  obtain ⟨K, hK⟩ := sliceBaseValue_le_entropy_penalty hs
  have hs0 : Tendsto (fun p => normalizedSchemeValue (Φ p) s I p.2 p.1) ingredientsUltrafilter (𝓝 (J s)) := hIndexJ s.β
  have hEventually : ∀ᶠ p in ingredientsUltrafilter, IsProbabilityTransport s.v (normalizeTransport (π p) (n p)) ∧ (p.1 : ℝ) *
      (Real.log (Fintype.card ρ) - rowEntropy (normalizeTransport (π p) (n p))) ≤
        K + |1 - J s| + ∑ i, |s.β i| + 1 := by
    filter_upwards [h, scheme_ultrafilter_le (eventually_scale_and_size_bounds (I := I)),
      hs0.eventually (lt_mem_nhds (sub_one_lt _))]
      with p ⟨ht, hπ⟩ ⟨hL, hj⟩ hJPrime
    have h1 := ht.sliceBaseValue_lower_bound (K := |1 - J s|) (by linarith) (by linarith [le_abs_self (1 - J s)])
    rw [abs_abs] at h1
    exact ⟨hπ.of_sliceTransport ht.pos ht.ne, by linarith [h1.trans (le_trans (by
      unfold sliceBaseValue; gcongr; exact hΦ p _ (integral_frequencySlice _ (tensorModel_integral s p.2) _ _) ht.ne)
      (hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ))]⟩
  obtain ⟨w, hw, hcol, hLimit⟩ := exists_transport_of_entropy_gap ingredientsUltrafilter (tendsto_fst_atTop.mono_left scheme_ultrafilter_le) hEventually
  refine ⟨w, hw, fun β => ?_, hLimit⟩
  have hlim := (hs0.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    (tendsto_const_div_fst (Fintype.card ρ))
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (hIndexJ β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  simp only [hπ.normalized_col_sum, mul_sub, sum_sub_distrib, mul_assoc, ← mul_sum]
  linarith [slice_le_shifted_normalizedValue (Φ p) s p.1 ht.pos ht.ne β, ht.top, mul_one_div (Fintype.card ρ : ℝ) p.1]

theorem exists_slice_prime_loss_bound [Nonempty ρ] (C : MinimalFlatLiouvilleData) (hs : s.IsStandard (Local2 I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L →
      -K₀ ≤ normalizedSchemeValue (ofFlat C.F.toTensorValuation (schemeLabels E j L)) s I j L →
      ∃ n τ π, NearOptimalSlice (ofFlat C.F.toTensorValuation (schemeLabels E j L)) s I j L n τ ∧ IsSliceTransport s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → WeightedValuationBounds (SchemeVertex E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (SchemeVertex E → Fin n → SchemeAlphabet ρ κ I j) → ℚ,
            (ψ ℓ).val T = diagonalStabilizedCost C.F.toTensorValuation ℓ (Flat.halfSupportIntegral (schemeLabels E j L)) T (schemeLabels E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (normalizedSchemeValue (ofFlat C.F.toTensorValuation (schemeLabels E j L)) s I j L -
            normalizedSchemeValue (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (transportEntropy s.v (normalizeTransport π n) - rowEntropy (normalizeTransport π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := exists_coupling_prime_sum_bound C hs
  refine ⟨1 + K * (|K₀| + ∑ i, |s.β i| + 2), fun j L hj hL h0 => ?_⟩
  obtain ⟨n, τ, ht, hTau⟩ := exists_nearOptimalSlice (L := L) (ofFlat C.F.toTensorValuation (schemeLabels E j L)) hs hj
    (by linarith) K
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 ht.pos
  have hD := ht.sliceBaseValue_lower_bound (by linarith) h0
  rw [sliceBaseValue, ofFlat_val, le_sub_iff_add_le, le_div_iff₀ hn] at hD
  obtain ⟨π, hsupp, hBound, hcol, hd⟩ := hK j n L (n * (|K₀| + ∑ i, |s.β i| + 1)) τ hj hL ht.pos
    (by positivity) ht.ne (by linarith)
  have hπ : IsSliceTransport s.v τ π := ⟨hsupp, hBound, hcol⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  specialize hd P hP
  rw [← hπ.normalized_row_entropy] at hd
  change _ ≤ n * (transportEntropy s.v (normalizeTransport π n) - rowEntropy (normalizeTransport π n)) + _ + _ at hd
  have hper : ∀ ℓ ∈ P, Real.log ℓ * (normalizedSchemeValue (ofFlat C.F.toTensorValuation (schemeLabels E j L)) s I j L -
      normalizedSchemeValue (ψ ℓ) s I j L) ≤
      Fintype.card ρ / n * (Real.log ℓ * (C.F.val (mkLabeled (typeModel s I E j n τ) (schemeLabels E j L)) -
        diagonalStabilizedCost C.F.toTensorValuation ℓ (Flat.halfSupportIntegral (schemeLabels E j L)) (typeModel s I E j n τ) (schemeLabels E j L))) +
        Fintype.card ρ / L * Real.log ℓ := by
    intro ℓ hℓ
    have h1 : _ ≤ normalizedSchemeValue (ψ ℓ) s I j L := slice_le_shifted_normalizedValue (ψ ℓ) s L ht.pos ht.ne s.β
    calc _ ≤ Real.log ℓ * (Fintype.card ρ *
          (sliceBaseValue (ofFlat C.F.toTensorValuation (schemeLabels E j L)) s I j L n τ -
          sliceBaseValue (ψ ℓ) s I j L n τ + 1 / L)) :=
          mul_le_mul_of_nonneg_left (by linarith [ht.top]) (Real.log_natCast_nonneg ℓ)
      _ = _ := by simp only [sliceBaseValue, ofFlat_val, hψ ℓ hℓ]; ring
  have hsum := sum_le_sum hper
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  calc _ ≤ _ := hsum
    _ ≤ Fintype.card ρ / n * (n * (transportEntropy s.v (normalizeTransport π n) - rowEntropy (normalizeTransport π n)) + n / L +
          K * (n * (|K₀| + ∑ i, |s.β i| + 1) + n) / L) +
          Fintype.card ρ / L * ∑ ℓ ∈ P, Real.log ℓ := by
      gcongr; linarith
    _ = _ := by field_simp; ring

end AuxiliaryTheory.PlanarValuation.SchemeTransport
