/- Reading edition
Combines bounds on nearly optimal slices with entropy estimates to obtain transport
subgradients and control weighted scheme value losses over finite prime sets.
-/

module

public import P.Auxiliary.S.SchemeSliceTransportWitnesses

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeTransport
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {s : Scheme2 BinaryIndex ρ κ}

theorem NearOptimalSlice.sliceBaseValue_lower_bound [Nonempty ρ] {φ : WeightedValuationBounds (SchemeVertex E)} {j n : ℕ} {L K : ℝ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}
    (h : NearOptimalSlice φ s I j L n τ) (hL : 1 ≤ L) (hK : -K ≤ normalizedSchemeValue φ s I j L) :
    -(|K| + ∑ i, |s.β i| + 1) ≤ sliceBaseValue φ s I j L n τ := by
  obtain ⟨π, hπ⟩ := exists_sliceTransport h.ne
  have h1 := (hπ.normalized_isProbabilityTransport h.pos h.ne).weighted_col_sum_le_sum_abs s.β
  simp only [hπ.normalized_col_sum] at h1
  have hb : (1 : ℝ) ≤ Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  have h2 : 1 / L ≤ 1 := (div_le_one (by linarith)).2 hL
  have h3 : Fintype.card ρ * -|K| ≤
      Fintype.card ρ * (sliceBaseValue φ s I j L n τ + ∑ i, colCount τ i / n * s.β i + 1 / L) := by
    nlinarith [h.top, le_abs_self K, abs_nonneg K]
  linarith [le_of_mul_le_mul_left h3 (by linarith)]

theorem sliceBaseValue_le_entropy_penalty (hs : s.IsStandard (Local2 I E)) : ∃ K : ℝ, ∀ (F : Flat) (j n : ℕ) (L : ℝ) τ (π : ρ → κ → ℕ),
    #I ≤ j → 1 ≤ L → 0 < n → typeModel s I E j n τ ≠ 0 → IsSliceTransport s.v τ π →
    sliceBaseValue (ofFlat F.toTensorValuation (schemeLabels E j L)) s I j L n τ ≤
      K - L * (Real.log (Fintype.card ρ) - rowEntropy (normalizeTransport π n)) := by
  classical
  obtain ⟨K, hK⟩ := exists_val_upper_bound hs
  refine ⟨K, fun F j n L τ π hj hL hn h0 hπ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sliceBaseValue, hπ.normalized_row_entropy, sub_le_iff_le_add, div_le_iff₀' hn', ofFlat_val]
  linarith [hK F j n L τ hj hL hn h0]

theorem exists_transport_entropy_approximation [Nonempty ρ] (F : Flat) (hs : s.IsStandard (Local2 I E)) (Φ : ℕ × ℕ → WeightedValuationBounds (SchemeVertex E))
    (hΦ : ∀ p {X : SchemeVertex E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
      (Φ p).val T ≤ F.val (mkLabeled T (schemeLabels E p.2 p.1)))
    (J : Functional BinaryIndex)
    (hIndexJ : ∀ β, Tendsto (fun p => normalizedSchemeValue (Φ p) (s.withShifts β) I p.2 p.1) ingredientsUltrafilter (𝓝 (J (s.withShifts β))))
    {n : ℕ × ℕ → ℕ} {τ : ℕ × ℕ → SchemeVertex E → κ ⊕ ρ → ℕ} {π : ℕ × ℕ → ρ → κ → ℕ}
    (h : ∀ᶠ p in ingredientsUltrafilter, NearOptimalSlice (Φ p) s I p.2 p.1 (n p) (τ p) ∧ IsSliceTransport s.v (τ p) (π p)) :
    ∃ w : Matrix ρ κ ℝ, IsTransport s.v (fun i => ∑ r, w r i) w ∧ IsSubgradient J s (fun i => ∑ r, w r i) ∧
      Tendsto (fun p => Fintype.card ρ * (transportEntropy s.v (normalizeTransport (π p) (n p)) - rowEntropy (normalizeTransport (π p) (n p)))) ingredientsUltrafilter
        (𝓝 (transportEntropy s.v w)) := by
  obtain ⟨K, hK⟩ := sliceBaseValue_le_entropy_penalty hs
  have hJs : Tendsto (fun p => normalizedSchemeValue (Φ p) s I p.2 p.1) ingredientsUltrafilter (𝓝 (J s)) := hIndexJ s.β
  obtain ⟨w, hw, hcol, hBound⟩ := exists_transport_of_entropy_gap (v := s.v) ingredientsUltrafilter (π := fun p => normalizeTransport (π p) (n p))
    (tendsto_fst_atTop.mono_left scheme_ultrafilter_le) (K := K + (|1 - J s| + ∑ i, |s.β i| + 1)) (by
      filter_upwards [h, scheme_ultrafilter_le (eventually_scale_and_size_bounds (I := I)),
        hJs.eventually (lt_mem_nhds (sub_one_lt (J s)))] with p ⟨ht, hπ⟩ ⟨hL, hj⟩ affine_height_le_projection_add_const
      refine ⟨hπ.normalized_isProbabilityTransport ht.pos ht.ne, ?_⟩
      have h1 := ht.sliceBaseValue_lower_bound (K := 1 - J s) (by linarith) (by linarith)
      have h2 := hK F p.2 (n p) p.1 (τ p) (π p) hj (by linarith) ht.pos ht.ne hπ
      have h3 : sliceBaseValue (Φ p) s I p.2 p.1 (n p) (τ p) ≤
          sliceBaseValue (ofFlat F.toTensorValuation (schemeLabels E p.2 p.1)) s I p.2 p.1 (n p) (τ p) := by
        classical
        have := hΦ p _ (integral_frequencySlice _ (tensorModel_integral s p.2) (n p) (τ p)) ht.ne
        simp only [sliceBaseValue, ofFlat_val]
        gcongr
      linarith)
  refine ⟨w, hw, fun β => ?_, hBound⟩
  have hlim := (hJs.add (tendsto_finsetSum univ fun i _ => (hcol i).mul_const (β i - s.β i))).sub
    ((tendsto_const_div_fst 1).const_mul (Fintype.card ρ : ℝ))
  rw [mul_zero, sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (hIndexJ β) ?_
  filter_upwards [h] with p ⟨ht, hπ⟩
  have h1 := slice_le_shifted_normalizedValue (Φ p) s p.1 ht.pos ht.ne β
  have h2 := ht.top
  simp only [hπ.normalized_col_sum, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib]
  linarith

theorem exists_slice_prime_loss_bound [Nonempty ρ] (C : MinimalFlatLiouvilleData) (hs : s.IsStandard (Local2 I E)) (K₀ : ℝ) :
    ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), #I ≤ j → 2 ≤ L → -K₀ ≤ normalizedSchemeValue (ofFlat C.F.toTensorValuation (schemeLabels E j L)) s I j L →
      ∃ n τ π, NearOptimalSlice (ofFlat C.F.toTensorValuation (schemeLabels E j L)) s I j L n τ ∧ IsSliceTransport s.v τ π ∧
        ∀ (P : Finset ℕ) (ψ : ℕ → WeightedValuationBounds (SchemeVertex E)), (∀ ℓ ∈ P, ℓ.Prime) →
          (∀ ℓ ∈ P, ∀ T : (SchemeVertex E → Fin n → SchemeAlphabet ρ κ I j) → ℚ,
            (ψ ℓ).val T = diagonalStabilizedCost C.F.toTensorValuation ℓ (Flat.halfSupportIntegral (schemeLabels E j L)) T (schemeLabels E j L)) →
          ∑ ℓ ∈ P, Real.log ℓ * (normalizedSchemeValue (ofFlat C.F.toTensorValuation (schemeLabels E j L)) s I j L - normalizedSchemeValue (ψ ℓ) s I j L) ≤
            Fintype.card ρ * (transportEntropy s.v (normalizeTransport π n) - rowEntropy (normalizeTransport π n)) +
              Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ) / L := by
  classical
  obtain ⟨K, hK⟩ := exists_coupling_prime_sum_bound C hs
  set D := |K₀| + ∑ i, |s.β i| + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨1 + K * (D + 1), fun j L hj hL affine_height_le_projection_add_const => ?_⟩
  have hLPos : 0 < L := by linarith
  obtain ⟨n, τ, ht, hSlice2⟩ := exists_nearOptimalSlice (ofFlat C.F.toTensorValuation (schemeLabels E j L)) hs hj hLPos K
  have hn : (0 : ℝ) < n := by exact_mod_cast ht.pos
  have hSliceBound := ht.sliceBaseValue_lower_bound (by linarith) affine_height_le_projection_add_const
  rw [sliceBaseValue, le_sub_iff_add_le, le_div_iff₀' hn, ofFlat_val] at hSliceBound
  obtain ⟨π, h1, h2, h3, hPiProp⟩ := hK j n L (n * D) τ hj hL ht.pos (by positivity) ht.ne (by linarith)
  have hπ : IsSliceTransport s.v τ π := ⟨h1, h2, h3⟩
  refine ⟨n, τ, π, ht, hπ, fun P ψ hP hψ => ?_⟩
  set x := typeModel s I E j n τ
  have hValueDiff (ℓ : ℕ) (hℓ : ℓ ∈ P) :
      normalizedSchemeValue (ofFlat C.F.toTensorValuation (schemeLabels E j L)) s I j L - normalizedSchemeValue (ψ ℓ) s I j L ≤ Fintype.card ρ *
        ((C.F.val (mkLabeled x (schemeLabels E j L)) -
          diagonalStabilizedCost C.F.toTensorValuation ℓ (Flat.halfSupportIntegral (schemeLabels E j L)) x (schemeLabels E j L)) / n + 1 / L) := by
    have a1 := ht.top
    have a2 : _ ≤ normalizedSchemeValue (ψ ℓ) s I j L := slice_le_shifted_normalizedValue (ψ ℓ) s L ht.pos ht.ne s.β
    simp only [sliceBaseValue, ofFlat_val, hψ ℓ hℓ, sub_div] at a1 a2 ⊢
    linarith
  have hsum := (div_le_iff₀' hn).2 ((hPiProp P hP).trans (le_of_le_of_eq (add_le_add_left (add_le_add_right hSlice2 _) _)
    (c := n * (transportEntropy s.v (normalizeTransport π n) - rowEntropy (normalizeTransport π n) + (1 + K * (D + 1)) / L)) (by
      rw [hπ.normalized_row_entropy]
      simp only [transportEntropy, normalizeTransport]
      ring)))
  refine (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (hValueDiff ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans ?_
  simp only [mul_left_comm _ (Fintype.card ρ : ℝ), ← mul_sum, mul_add (Real.log _), sum_add_distrib, ← mul_div_assoc,
    ← sum_div, mul_one]
  rw [mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [add_div _ (∑ ℓ ∈ P, _)]
  linarith

end AuxiliaryTheory.PlanarValuation.SchemeTransport
