/- Reading edition
Constructs prime valuation families from stabilized costs at labelled geometries, proves
boundedness, shift covariance and domination by the integrated column dimension, and
derives a defect entropy bound summed over primes.
-/

module

public import P.Auxiliary.S.SchemeFunctionalAxiomsPart2
import P.Auxiliary.S.SliceBoundsViaTransportEntropyPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open SchemeTransport
variable {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ}

private theorem tendsto_value_eq_zero_of_empty_rows {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {l : Filter (ℕ × ℕ)}
    [l.NeBot] {φ : ℕ × ℕ → WeightedValuationBounds (SchemeVertex E)} {s : PathScheme BinaryIndex ρ κ} {a : ℝ}
    (h : Tendsto (fun p => normalizedSchemeValue (φ p) s I p.2 p.1) l (𝓝 a)) : a = 0 :=
  tendsto_nhds_unique h (by simp only [normalizedValue_eq_zero_of_isEmpty]; exact tendsto_const_nhds)

private theorem transport_subgradient_of_empty_rows {ρ κ : Type} [Fintype ρ] [IsEmpty ρ] [Fintype κ] {s : PathScheme BinaryIndex ρ κ}
    {J : Functional BinaryIndex} (hIndexJ : ∀ β, J (s.withShifts β) = J s) : IsTransport s.v 0 0 ∧ IsSubgradient J s 0 :=
  ⟨⟨fun _ _ => le_rfl, fun _ _ _ => rfl, isEmptyElim, fun _ => by simp⟩, fun β => by simp [hIndexJ]⟩

private theorem BoundedValuationFamily.exists_shift_of_standard_local (Φ : BoundedValuationFamily F I E) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) :
    ∃ sh w, IsTransport s.v sh w ∧ IsSubgradient Φ.q s sh := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, 0, transport_subgradient_of_empty_rows fun β =>
      (tendsto_value_eq_zero_of_empty_rows (Φ.tendsto_score_q (isStandard_withShifts hs β))).trans (tendsto_value_eq_zero_of_empty_rows (Φ.tendsto_score_q hs)).symm⟩
  have h : ∀ᶠ p in atTopCurryHyperfilter, ∃ x : ℕ × _ × _,
      NearOptimalSlice (Φ.Φ p) s I p.2 p.1 x.1 x.2.1 ∧ IsSliceTransport s.v x.2.1 x.2.2 :=
    (eventually_scale_and_size_bounds (I := I)).mono fun p hp => by
      obtain ⟨n, τ, h1, -⟩ := exists_nearOptimalSlice (Φ.Φ p) hs hp.2 (L := p.1) (by linarith [hp.1]) 0
      obtain ⟨π, h2⟩ := exists_sliceTransport h1.ne
      exact ⟨(n, τ, π), h1, h2⟩
  obtain ⟨f, hf⟩ := h.choice
  obtain ⟨w, hw, hSum18, -⟩ := exists_transport_entropy_approximation (π := fun p => (f p).2.2) F hs Φ.Φ
    Φ.le Φ.q (fun β => Φ.tendsto_score_q (isStandard_withShifts hs β))
    (hf.filter_mono scheme_ultrafilter_le)
  exact ⟨_, w, hw, hSum18⟩

private theorem is_standard_sum2 {ρ κ ρ' κ' : Type} [DecidableEq ρ] [DecidableEq ρ']
    {Q : PartitionPath BinaryIndex → Prop} {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} (hs : s.IsStandard Q)
    (hs' : s'.IsStandard Q) : (s.directSum s').IsStandard Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · cases i <;> simp [PathScheme.directSum, PathScheme.glueWith, hs.1 _, hs'.1 _]
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := hs.2 j
      exact ⟨.inl i, fun j' => by cases j' <;> simp [PathScheme.directSum, PathScheme.glueWith, hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 j
      exact ⟨.inr i, fun j' => by cases j' <;> simp [PathScheme.directSum, PathScheme.glueWith, hi]⟩

private theorem transport_left_mass_eq_card {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
    {s : PathScheme BinaryIndex ρ κ} {s' : PathScheme BinaryIndex ρ' κ'} {sh w} (h : IsTransport (s.directSum s').v sh w) :
    ∑ i, sh (.inl i) = Fintype.card ρ := by
  have h1 : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ (by simp [PathScheme.directSum, PathScheme.glueWith])
  have h2 : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ (by simp [PathScheme.directSum, PathScheme.glueWith])
  simp_rw [← h.col, Fintype.sum_sum_type, h1, sum_const_zero, add_zero]
  rw [sum_comm]
  have h3 := fun j => h.row (.inl j)
  simp only [Fintype.sum_sum_type, h2, sum_const_zero, add_zero] at h3
  simp [h3]

private theorem BoundedValuationFamily.q_add_card_mul_le_shift_left (Φ : BoundedValuationFamily F I E) {ρ κ ρ' κ' : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : PathScheme BinaryIndex ρ κ}
    {s' : PathScheme BinaryIndex ρ' κ'} (c : ℝ) (hs : s.IsStandard (Local2 I E)) (hs' : s'.IsStandard (Local2 I E)) :
    Φ.q (s.directSum s') + Fintype.card ρ * c ≤ Φ.q ((s.withShifts fun i => s.β i + c).directSum s') := by
  obtain ⟨sh, w, hw, hSum18⟩ := Φ.exists_shift_of_standard_local (is_standard_sum2 hs hs')
  have h : ∑ i, sh i * (Sum.elim (fun i => s.β i + c) s'.β i - (s.directSum s').β i) =
      Fintype.card ρ * c := by
    rw [Fintype.sum_sum_type, ← transport_left_mass_eq_card hw, sum_mul]
    simp [PathScheme.directSum, PathScheme.glueWith]
  rw [← h]
  exact hSum18 _

theorem BoundedValuationFamily.q_shift_left (Φ : BoundedValuationFamily F I E) : IsShiftCovariant I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ ⟨v, x, β⟩ s' c hs hs'
  have h := Φ.q_add_card_mul_le_shift_left (s := ⟨v, x, fun i => β i + c⟩) (-c) hs hs'
  have := Φ.q_add_card_mul_le_shift_left c hs hs'
  simp only [PathScheme.withShifts, add_neg_cancel_right] at h this ⊢
  linarith

theorem BoundedValuationFamily.q_le_integrated_column_dimension (Φ : BoundedValuationFamily F I E) (Z : SchemeDimensionModel F) : IsBoundedAboveBy I E Φ.q (integratedColumnDimension Z.F) := by
  intro ρ κ _ _ _ s hs
  exact le_of_tendsto_of_tendsto (Φ.tendsto_score_q hs) ((Z.link s I E hs).mono_left scheme_ultrafilter_le)
    (((eventually_scale_and_size_bounds (I := I)).filter_mono scheme_ultrafilter_le).mono fun p hp =>
      normalizedValue_mono hs hp.2 _ (Φ.le p))

variable (C : MinimalFlatLiouvilleData) {ℓ : ℕ} (hℓ : ℓ.Prime)

def primeValuation (E : Finset ℝ) (p : ℕ × ℕ) : WeightedValuationBounds (SchemeVertex E) :=
  if h : 0 < Flat.halfSupportIntegral (schemeLabels E p.2 p.1) then C.primeLocalFunctional hℓ _ h
  else ofFlat C.F.toTensorValuation (schemeLabels E p.2 p.1)

theorem prime_valuation_G (p : ℕ × ℕ) : (primeValuation C hℓ E p).G = Flat.halfSupportIntegral (schemeLabels E p.2 p.1) := by
  unfold primeValuation
  split_ifs
  · rfl
  · exact C.F.g_eq_half_support_integral _

theorem prime_valuation_g (p : ℕ × ℕ) (S : Finset (SchemeVertex E)) :
    (primeValuation C hℓ E p).g S = C.F.g fun v : S => schemeLabels E p.2 p.1 v := by
  unfold primeValuation
  split_ifs <;> rfl

theorem prime_valuation_le_flat (p : ℕ × ℕ) {X : SchemeVertex E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ)
    (hT : Integral T) (h0 : T ≠ 0) :
    (primeValuation C hℓ E p).val T ≤ C.F.val (mkLabeled T (schemeLabels E p.2 p.1)) := by
  unfold primeValuation
  split_ifs with h
  · exact stabilized_cost_le_val hℓ (C.F.g_eq_half_support_integral _).le h (pairModel_property C hℓ _ le_rfl h) hT h0
  · exact le_rfl

private theorem half_support_integral_pos (F : Flat) (j : ℕ) {L : ℝ} (hL : 0 < L) :
    0 < Flat.halfSupportIntegral (schemeLabels E j L) := by
  rw [← F.g_eq_half_support_integral]
  refine lt_of_lt_of_le ?_
    (F.g_mono_of_range_subset (y := ![0, !₂[0, L]]) ?_)
  · change 0 < F.toTensorValuation.d _ _
    rw [F.distEq]
    simp [schemeLabels, EuclideanSpace.dist_eq, abs_of_pos hL, hL]
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨.inl false, by simp [schemeLabels]⟩, ⟨.inl true, by simp [schemeLabels]⟩]

theorem prime_valuation_smul_prime (p : ℕ × ℕ) (hp : 0 < p.1) {X : SchemeVertex E → Type} [∀ v, Fintype (X v)]
    (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0) :
    (primeValuation C hℓ E p).val ((ℓ : ℚ) • T) = (primeValuation C hℓ E p).val T - 1 := by
  have h := half_support_integral_pos (E := E) C.F p.2 (Nat.cast_pos.2 hp)
  rw [primeValuation, dif_pos h]
  exact stabilized_cost_smul_prime hℓ (C.F.g_eq_half_support_integral _).le h (pairModel_property C hℓ _ le_rfl h) h0

private theorem sum_diff_le_card_mul (Z : SchemeDimensionModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
    [Fintype κ] [Nonempty ρ] {s : PathScheme BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) {P : Finset ℕ}
    (hP : ∀ ℓ ∈ P, ℓ.Prime) (ψ : ℕ → ℕ × ℕ → WeightedValuationBounds (SchemeVertex E))
    (hψ : ∀ ℓ (h : ℓ ∈ P), ψ ℓ = primeValuation C (hP ℓ h) E) :
    ∃ K : ℝ, ∀ᶠ p in atTopCurryHyperfilter, ∃ x : ℕ × _ × _,
      (NearOptimalSlice (ofFlat C.F.toTensorValuation (schemeLabels E p.2 p.1)) s I p.2 p.1 x.1 x.2.1 ∧
        IsSliceTransport s.v x.2.1 x.2.2) ∧
      ∑ ℓ ∈ P, Real.log ℓ * (normalizedSchemeValue (ofFlat C.F.toTensorValuation (schemeLabels E p.2 p.1)) s I p.2 p.1 -
          normalizedSchemeValue (ψ ℓ p) s I p.2 p.1) ≤
        Fintype.card ρ * (transportEntropy s.v (normalizeTransport x.2.2 x.1) - rowEntropy (normalizeTransport x.2.2 x.1)) + K / p.1 := by
  obtain ⟨K, hK⟩ := exists_slice_prime_loss_bound C hs (1 - integratedColumnDimension Z.F s)
  refine ⟨Fintype.card ρ * (K + ∑ ℓ ∈ P, Real.log ℓ), ?_⟩
  filter_upwards [eventually_scale_and_size_bounds (I := I),
    (Z.link s I E hs).eventually (lt_mem_nhds (sub_one_lt _))] with p hp hlt
  obtain ⟨n, τ, π, h1, h2, h3⟩ := hK p.2 p.1 hp.2 hp.1 ((neg_sub _ _).le.trans hlt.le)
  refine ⟨(n, τ, π), ⟨h1, h2⟩, h3 P (fun ℓ => ψ ℓ p) hP fun ℓ hℓ T => ?_⟩
  show (ψ ℓ p).val T = _
  rw [hψ ℓ hℓ, primeValuation, dif_pos (half_support_integral_pos C.F _ (L := p.1) (by linarith [hp.1]))]
  rfl

theorem prime_score_eventually_bounded (Z : SchemeDimensionModel C.F) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : PathScheme BinaryIndex ρ κ) (hs : s.IsStandard (Local2 I E)) :
    ∃ K : ℝ, ∀ᶠ p in atTopCurryHyperfilter, |normalizedSchemeValue (primeValuation C hℓ E p) s I p.2 p.1| ≤ K := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ⟨0, Eventually.of_forall fun p => by simp [normalizedValue_eq_zero_of_isEmpty]⟩
  obtain ⟨K, hK⟩ := sum_diff_le_card_mul C Z hs (P := {ℓ}) (fun _ h => mem_singleton.1 h ▸ hℓ)
    (fun _ => primeValuation C hℓ E) fun _ h => by obtain rfl := mem_singleton.1 h; rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ π (a : ℝ), IsProbabilityTransport s.v π →
      Real.log ℓ * a ≤ Fintype.card ρ * (transportEntropy s.v π - rowEntropy π) + 1 → a ≤ M :=
    ⟨_, fun π a hπ h => (le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))).2
      (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hπ.entropy_sub_rowEntropy_le (Nat.cast_nonneg _)) 1))⟩
  refine ⟨|integratedColumnDimension Z.F s| + 1 + |M|, ?_⟩
  filter_upwards [hK, eventually_scale_and_size_bounds (I := I),
    (Tendsto.div_atTop (a := K) tendsto_const_nhds tendsto_fst_atTop).eventually (gt_mem_nhds one_pos),
    (Z.link s I E hs).eventually (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))]
    with p ⟨x, ⟨h1, h2⟩, h3⟩ hp hK1 ⟨hd, hu⟩
  simp only [sum_singleton] at h3
  have h4 := hM _ _ (h2.of_sliceTransport h1.pos h1.ne) (h3.trans (by linarith))
  have := normalizedValue_mono (φ := primeValuation C hℓ E p) (ψ := ofFlat C.F.toTensorValuation (schemeLabels E p.2 p.1))
    hs hp.2 p.1 (prime_valuation_le_flat C hℓ p)
  exact abs_le.2 ⟨by linarith [le_abs_self M, neg_abs_le (integratedColumnDimension Z.F s)],
    by linarith [le_abs_self (integratedColumnDimension Z.F s), abs_nonneg M]⟩

def primeValuationFamily (Z : SchemeDimensionModel C.F) (I : Finset BinaryIndex) (E : Finset ℝ) : BoundedValuationFamily C.F I E where
  Φ := primeValuation C hℓ E
  bigGEq p _ := prime_valuation_G C hℓ p
  gEq := prime_valuation_g C hℓ
  le := prime_valuation_le_flat C hℓ
  bdd := prime_score_eventually_bounded C hℓ Z

open Classical in
def primeFunctional (Z : SchemeDimensionModel C.F) (I : Finset BinaryIndex) (E : Finset ℝ) (ℓ : ℕ) : Functional BinaryIndex :=
  if h : ℓ.Prime then (primeValuationFamily C h Z I E).q else fun _ => 0

theorem prime_functional_eq_q (Z : SchemeDimensionModel C.F) :
    @primeFunctional C Z I E ℓ = @BoundedValuationFamily.q _ _ _ (primeValuationFamily C hℓ Z I E) := by
  delta primeFunctional
  simp [hℓ]

theorem prime_functional_entropy_bound (Z : SchemeDimensionModel C.F) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    HasDefectEntropyBound I E (integratedColumnDimension Z.F) P (primeFunctional C Z I E) := by
  intro ρ κ _ _ _ s hs ε hε
  beta_reduce
  let ψ := fun ℓ => if h : Nat.Prime ℓ then primeValuation C h E else primeValuation C Nat.prime_two E
  have hq : ∀ ℓ ∈ P, Tendsto (fun p => normalizedSchemeValue (ψ ℓ p) s I p.2 p.1) ingredientsUltrafilter
      (𝓝 (primeFunctional C Z I E ℓ s)) := fun ℓ h => by
    rw [prime_functional_eq_q C (hP ℓ h)]
    simpa [ψ, dif_pos (hP ℓ h), primeValuationFamily] using (primeValuationFamily C (hP ℓ h) Z I E).tendsto_score_q hs
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have h0 := tendsto_value_eq_zero_of_empty_rows (Z.link s I E hs)
    obtain ⟨h1, h2⟩ := transport_subgradient_of_empty_rows (s := s) (J := integratedColumnDimension Z.F) fun β =>
      (tendsto_value_eq_zero_of_empty_rows (Z.link _ I E (isStandard_withShifts hs β))).trans h0.symm
    refine ⟨0, 0, h2, h1, ?_⟩
    refine (sum_eq_zero fun ℓ h => ?_).trans_le (by simp [transportEntropy, hε.le])
    simp [tendsto_value_eq_zero_of_empty_rows (hq ℓ h), h0]
  obtain ⟨K, hK⟩ := sum_diff_le_card_mul C Z hs hP ψ fun ℓ h => dif_pos (hP ℓ h)
  obtain ⟨f, hf⟩ := hK.choice
  obtain ⟨w, hw, hSum18, hc⟩ := exists_transport_entropy_approximation (π := fun p => (f p).2.2) C.F hs
    (fun p => ofFlat C.F.toTensorValuation (schemeLabels E p.2 p.1)) (fun _ _ _ _ _ _ => le_rfl) (integratedColumnDimension Z.F)
    (fun β => (Z.link _ I E (isStandard_withShifts hs β)).mono_left scheme_ultrafilter_le)
    ((hf.filter_mono scheme_ultrafilter_le).mono fun _ h => h.1)
  refine ⟨_, w, hSum18, hw, ?_⟩
  have := le_of_tendsto_of_tendsto (tendsto_finsetSum P fun ℓ h =>
    (((Z.link s I E hs).mono_left scheme_ultrafilter_le).sub (hq ℓ h)).const_mul (Real.log ℓ))
    (hc.add (tendsto_const_div_fst K)) ((hf.filter_mono scheme_ultrafilter_le).mono fun _ h => h.2)
  linarith

end AuxiliaryTheory.PlanarValuation
