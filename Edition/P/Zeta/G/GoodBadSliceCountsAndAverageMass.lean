/- Reading edition
Counts good and bad slice indices and their product totals, bounds bad by sixty times good
when g ≥ 10, checks that shifted profiles stay admissible, and lower-bounds the average
mass of the good shifted profiles.
-/

module

public import P.Zeta.L.LocalRealizabilityBudgets

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le

open ZetaTheory ZetaTheory.GridApproximation

theorem card_goodSliceIndex_eq (n g : ℕ) :
    Fintype.card (GoodSliceIndex n g) = (goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n)).card :=
  Fintype.card_coe _

theorem card_badSliceIndex_eq (n g : ℕ) :
    Fintype.card (BadSliceIndex n g) = (Finset.univ \ goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n)).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp

theorem card_good_add_card_bad (n g : ℕ) :
    Fintype.card (GoodSliceIndex n g) + Fintype.card (BadSliceIndex n g) = (fiftyTimes n + 1) * 2 ^ g := by
  rw [card_goodSliceIndex_eq, card_badSliceIndex_eq, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem goodSliceCard_eq (N n M g : ℕ) : goodSliceCard N n M g = N * n * M * Fintype.card (GoodSliceIndex n g) := by
  simp only [goodSliceCard, Fintype.card_prod, Fintype.card_fin]
  ring

theorem badSliceCard_eq (N n M g : ℕ) : badSliceCard N n M g = N * n * M * Fintype.card (BadSliceIndex n g) := by
  simp only [badSliceCard, Fintype.card_prod, Fintype.card_fin]
  ring

theorem goodSliceCard_add_badSliceCard (N n M g : ℕ) :
    goodSliceCard N n M g + badSliceCard N n M g = N * n * M * ((fiftyTimes n + 1) * 2 ^ g) := by
  rw [goodSliceCard_eq, badSliceCard_eq, ← card_good_add_card_bad, mul_add]

theorem badSliceCard_le_sixty_mul_good (N n M : ℕ) {g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : badSliceCard N n M g ≤ 60 * goodSliceCard N n M g := by
  have hD : 2 ^ 10 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have h := card_bad_slices_le (k := n) (r := fiftyTimes n) hn rfl hD
  rw [badSliceCard_eq, goodSliceCard_eq, card_badSliceIndex_eq, card_goodSliceIndex_eq]
  calc N * n * M * (Finset.univ \ goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n)).card
      ≤ N * n * M * (60 * (goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n)).card) := Nat.mul_le_mul_left _ h
    _ = 60 * (N * n * M * (goodSliceSet n (fiftyTimes n) (2 ^ g) (64 * n)).card) := by ring

theorem one_le_card_goodSliceIndex {n g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : 1 ≤ Fintype.card (GoodSliceIndex n g) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 10 := ⟨g - 10, by omega⟩
  have hlt : 352 * 2 ^ m < 2 ^ (m + 10) := by
    rw [pow_add, show (2 : ℕ) ^ 10 = 1024 by norm_num]
    have := Nat.one_le_two_pow (n := m)
    omega
  refine Fintype.card_pos_iff.mpr ⟨⟨((0 : Fin (fiftyTimes n + 1)), ⟨352 * 2 ^ m, hlt⟩), ?_⟩⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  have hP1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hnm : (n : ℝ) ≤ 2 ^ m * n := le_mul_of_one_le_left (by positivity) hP1
  have hCastTwoPowAddTen : (((2 ^ (m + 10) : ℕ) : ℝ)) = 2 ^ m * 1024 := by push_cast; rw [pow_add]; norm_num
  simp only [goodSliceSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, mul_zero, zero_le,
    hCastTwoPowAddTen]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith

theorem one_le_goodSliceCard {N n M g : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hg : 10 ≤ g) :
    1 ≤ goodSliceCard N n M g := by
  rw [goodSliceCard_eq]
  have h := one_le_card_goodSliceIndex hn hg
  have h1 : 1 ≤ N * n * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

theorem goodShiftedProfiles_admissible {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η : ℝ}
    (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η n (f t)) (t : Fin (goodSliceCard N n M g)) :
    isAdmissibleProfile β₀ η n (goodShiftedProfiles (n := n) (M := M) f g t) := by
  obtain ⟨h1, h2⟩ := hAdmissible22 ((Fintype.equivFin _).symm t).1.1
  refine ⟨fun k => ?_, fun k hk => h2 k ?_⟩
  · exact le_trans (Nat.sub_le _ _) (h1 k)
  · intro h0
    apply hk
    simp only [goodShiftedProfiles, h0, Nat.zero_sub]

theorem badSliceProfiles_admissible {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ}
    (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η n (f t)) (hFrickeTransform : β₀ ≤ 1 / 100) (hη : 0 < η) (hEtaLeInvD : η ≤ 1 / (2 : ℝ) ^ g)
    (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (t : Fin (badSliceCard N n M g)) (b : Bool) :
    isAdmissibleProfile β₀ η n (badSliceProfiles (n := n) (M := M) f g η x t b) := by
  have hD : 0 < 2 ^ g := by positivity
  have hEtaLe : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact hEtaLeInvD
  have hNLeCeilX : n ≤ ⌈x⌉₊ := by
    have := Nat.le_ceil x
    exact_mod_cast hnx.trans this
  exact (sum_slice_subspaceDist_bound (k := n) (h := 1) f hAdmissible22 hFrickeTransform one_pos hη (r := fiftyTimes n) rfl hn
    ((Fintype.equivFin _).symm t).1 _ hD hEtaLe 2 ⌈x⌉₊ hNLeCeilX).2 _

theorem sum_finProdFinEquiv_reindex {N n M : ℕ} (f : Fin N → ℤ → ℕ) (k : ℤ) :
    ∑ β : Fin (N * n * M), ((f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 k -
        (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2 : ℕ) : ℝ) =
      ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  exact Fintype.sum_equiv (finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin M))).trans (Equiv.prodAssoc _ _ _))) _ _
    (fun _ => rfl)

theorem card_mul_mass_le_shifted_sum {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η c₁ : ℝ} (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η n (f t))
    (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hc₁ : 0 ≤ c₁)
    (hf : c₁ * n ≤ averageProfileMass β₀ η f) :
    ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      η * ∑ β : Fin N × Fin n × Fin M, ∑ k ∈ Finset.Ico 0 (levelCount2 β₀ η), ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h := averageMass_refined_ge (k := n) f hAdmissible22 hβ₀ hη hN hM hn hc₁ hf
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  unfold averageProfileMass at h
  simp only [sum_finProdFinEquiv_reindex] at h
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm] at h
  linarith

theorem sum_goodShiftedProfiles_eq {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (k : ℤ) :
    ∑ t : Fin (goodSliceCard N n M g), ((goodShiftedProfiles (n := n) (M := M) f g t k : ℕ) : ℝ) =
      Fintype.card (GoodSliceIndex n g) * ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h1 : ∑ t : Fin (goodSliceCard N n M g), ((goodShiftedProfiles (n := n) (M := M) f g t k : ℕ) : ℝ) =
      ∑ x : (Fin N × Fin n × Fin M) × GoodSliceIndex n g, ((f x.1.1 k - x.1.2.1 : ℕ) : ℝ) :=
    Fintype.sum_equiv (Fintype.equivFin ((Fin N × Fin n × Fin M) × GoodSliceIndex n g)).symm _ _ (fun _ => rfl)
  rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem averageProfileMass_goodShifted_ge {N n M : ℕ} (f : Fin N → ℤ → ℕ) {g : ℕ} {β₀ η c₁ : ℝ}
    (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η n (f t)) (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hg : 10 ≤ g) (hc₁ : 0 ≤ c₁) (hf : c₁ * n ≤ averageProfileMass β₀ η f) :
    c₁ ^ 2 * n / (4 * β₀) ≤ averageProfileMass β₀ η (goodShiftedProfiles (n := n) (M := M) f g) := by
  have h := card_mul_mass_le_shifted_sum f hAdmissible22 hβ₀ hη hN hn hM hc₁ hf
  have hK : (0 : ℝ) < Fintype.card (GoodSliceIndex n g) := by exact_mod_cast one_le_card_goodSliceIndex hn hg
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  have hcol : ((goodSliceCard N n M g : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * Fintype.card (GoodSliceIndex n g) := by
    rw [goodSliceCard_eq]; push_cast; ring
  unfold averageProfileMass
  simp only [sum_goodShiftedProfiles_eq, hcol]
  have e : ∀ k : ℤ, ((Fintype.card (GoodSliceIndex n g) : ℝ) * ∑ β : Fin N × Fin n × Fin M,
        ((f β.1 k - β.2.1 : ℕ) : ℝ)) / (((N * n * M : ℕ) : ℝ) * Fintype.card (GoodSliceIndex n g)) =
      (∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ)) / ((N * n * M : ℕ) : ℝ) := by
    intro k; field_simp
  simp only [e]
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm]
  linarith

end ZetaTheory.GridApproximation.degree_add_sum_filtration_defect_le
