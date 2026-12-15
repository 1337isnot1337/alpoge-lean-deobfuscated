/- Reading edition
Derives geometric scaling and summation identities for block endpoints and uses separation
of logarithmic intervals to bound how many shifted blocks meet breakpoints.
-/

module

public import P.Zeta.F.FrobeniusShiftedPairingSum

@[expose] public section

noncomputable section

open MeasureTheory

namespace ZetaTheory.LogBlockApproximation.BlockSpacing

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem block_eq_Ioc (E : ZeroDensityData2 L) (j : ℕ) :
    E.bandSet j = Set.Ioc (E.bandScale j) (E.bandScale j * Real.exp E.bandWidth) := by
  have hmono : Monotone fun t : ℕ => E.g.β * Real.exp (t * E.g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ E.g.betaPos.le
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) E.g.etaPos.le
  have h := hmono.biUnion_Ico_Ioc_map_succ (j * E.N₁) ((j + 1) * E.N₁ - 1)
  have hN : 1 ≤ E.N₁ := le_trans (by norm_num) E.hFiberCondition
  have e1 : E.bandScale j = E.g.β * Real.exp (((j * E.N₁ : ℕ) : ℝ) * E.g.η) := by
    simp only [ZeroDensityData2.bandScale]; push_cast; ring_nf
  have e2 : E.bandScale j * Real.exp E.bandWidth =
      E.g.β * Real.exp ((((j + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) := by
    have hle : 1 ≤ (j + 1) * E.N₁ := le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
    simp only [ZeroDensityData2.bandScale, ZeroDensityData2.bandWidth]
    rw [Nat.cast_sub hle, mul_assoc, ← Real.exp_add]
    push_cast; ring_nf
  rw [e2, e1]
  refine Eq.trans ?_ h
  ext μ
  simp [ZeroDensityData2.bandSet, ZeroDensityData2.gradedFamily, ZeroEstimates.ExtendedGridPoint.schemeTensor, Finset.mem_Ico, Set.mem_Ico, Set.mem_Ioc,
    Order.succ_eq_add_one, and_assoc, and_left_comm]

theorem block_start_pos (E : ZeroDensityData2 L) (j : ℕ) : 0 < E.bandScale j := by
  unfold ZeroDensityData2.bandScale; exact mul_pos E.g.betaPos (Real.exp_pos _)

theorem block_start_zero (E : ZeroDensityData2 L) : E.bandScale 0 = E.g.β := by
  simp [ZeroDensityData2.bandScale]

theorem block_start_succ (E : ZeroDensityData2 L) (j : ℕ) :
    E.bandScale (j + 1) = E.bandScale j * Real.exp E.bandWidth * Real.exp E.g.η := by
  simp only [ZeroDensityData2.bandScale, ZeroDensityData2.bandWidth, mul_assoc, ← Real.exp_add]
  congr 1; congr 1; push_cast; ring

theorem block_start_lt_of_lt (E : ZeroDensityData2 L) {i i' : ℕ} (h : i < i') : E.bandScale i < E.bandScale i' := by
  unfold ZeroDensityData2.bandScale
  apply mul_lt_mul_of_pos_left _ E.g.betaPos
  apply Real.exp_lt_exp.2
  have hN : (0 : ℝ) < E.N₁ := by have := E.hFiberCondition; positivity
  have hi : (i : ℝ) < i' := by exact_mod_cast h
  have := mul_lt_mul_of_pos_right hi (mul_pos hN E.g.etaPos)
  nlinarith

theorem block_start_le_of_le (E : ZeroDensityData2 L) {i i' : ℕ} (h : i ≤ i') : E.bandScale i ≤ E.bandScale i' := by
  rcases h.lt_or_eq with h | h
  · exact (block_start_lt_of_lt E h).le
  · rw [h]

theorem block_start_add_mul_eq_pow_mul (E : ZeroDensityData2 L) (j k : ℕ) :
    E.bandScale (j + k * E.m₁) = (E.P : ℝ) ^ k * E.bandScale j := by
  have hP : (0 : ℝ) < E.P := by exact_mod_cast E.p.1.P.prop.pos
  have hm := E.clippedFloor
  unfold ZeroDensityData2.bandScale
  have e : ((j + k * E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + k * Real.log E.P := by
    push_cast
    rw [show ((E.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) from rfl, ← hm]; ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log hP]; ring

theorem exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hx := Real.exp_pos x
  have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right h hx.le
  nlinarith

theorem block_start_sum_telescopes (E : ZeroDensityData2 L) (M : ℕ) :
    (Real.exp E.bandWidth * Real.exp E.g.η - 1) * ∑ j ∈ Finset.range M, E.bandScale j = E.bandScale M - E.g.β := by
  induction M with
  | zero => simp [ZeroDensityData2.bandScale]
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, block_start_succ E M]; ring

theorem card_intervals_meeting_finset_le {A B : ℕ → ℝ} (hAB : ∀ i i', i < i' → B i' < A i) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (s : Finset ℝ) (M : ℕ) :
    ((Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j))).card ≤ s.card := by
  classical
  have hsub : (Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j)) ⊆
      s.biUnion (fun v => (Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))) := by
    intro j hj
    obtain ⟨hIndexLtM, v, hWitness, h1, h2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_biUnion.2 ⟨v, hWitness, Finset.mem_filter.2 ⟨hIndexLtM, h1, h2⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ v ∈ s, ((Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))).card
      ≤ ∑ _v ∈ s, 1 := Finset.sum_le_sum fun v _ => by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        obtain ⟨-, hAFilterLeft, hAFilterRight⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hb
        by_contra hNonzero
        rcases lt_or_gt_of_ne hNonzero with h | h
        · have := hAB _ _ (hφ h); linarith
        · have := hAB _ _ (hφ h); linarith
    _ = s.card := by simp

theorem log_block_separation (E : ZeroDensityData2 L) {a₀ : ℝ} (ha : 0 < a₀) {i i' : ℕ} (hii : i < i') :
    Real.log (a₀ / E.bandScale i') < Real.log (a₀ / (E.bandScale i * Real.exp E.bandWidth)) := by
  have hEEstimate := block_start_pos E
  have hOneLtExpParam : 1 < Real.exp E.bandWidth := by
    have : 0 < E.bandWidth := by
      unfold ZeroDensityData2.bandWidth
      have := E.hFiberCondition
      have h2 : (1 : ℝ) < E.N₁ := by exact_mod_cast this
      exact mul_pos (by linarith) E.g.etaPos
    linarith [Real.add_one_le_exp E.bandWidth]
  have h1 : E.bandScale i * Real.exp E.bandWidth < E.bandScale i' := by
    have h2 : E.bandScale (i + 1) ≤ E.bandScale i' := block_start_le_of_le E hii
    have h3 : 1 < Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η, E.g.etaPos]
    have h4 : 0 < E.bandScale i * Real.exp E.bandWidth := mul_pos (hEEstimate i) (Real.exp_pos _)
    rw [block_start_succ] at h2
    have := mul_lt_mul_of_pos_left h3 h4
    linarith
  apply Real.log_lt_log (div_pos ha (hEEstimate i'))
  rw [div_lt_div_iff₀ (hEEstimate i') (mul_pos (hEEstimate i) (Real.exp_pos _))]
  exact mul_lt_mul_of_pos_left h1 ha

theorem card_bad_shifted_intervals_le_add_card (E : ZeroDensityData2 L) {a₀ : ℝ} (ha : 0 < a₀) (s s' : Finset ℝ) (d M : ℕ) :
    ((Finset.range M).filter (fun j => ¬((∀ v ∈ s, v < Real.log (a₀ / (E.bandScale j * Real.exp E.bandWidth)) ∨
        Real.log (a₀ / E.bandScale j) < v) ∧ (∀ v ∈ s', v < Real.log (a₀ / (E.bandScale (j + d) *
        Real.exp E.bandWidth)) ∨ Real.log (a₀ / E.bandScale (j + d)) < v)))).card ≤ s.card + s'.card := by
  classical
  have hAB := fun i i' (h : i < i') => log_block_separation E ha h
  have c1 := card_intervals_meeting_finset_le (A := fun i => Real.log (a₀ / (E.bandScale i * Real.exp E.bandWidth)))
    (B := fun i => Real.log (a₀ / E.bandScale i)) hAB id strictMono_id s M
  have c2 := card_intervals_meeting_finset_le (A := fun i => Real.log (a₀ / (E.bandScale i * Real.exp E.bandWidth)))
    (B := fun i => Real.log (a₀ / E.bandScale i)) hAB (fun j => j + d) (fun a b h => Nat.add_lt_add_right h _) s' M
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans (add_le_add c1 c2))
  intro j hj
  obtain ⟨hIndexLtM, hn⟩ := Finset.mem_filter.1 hj
  rcases not_and_or.1 hn with h | h
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, hWitness, h1, h2⟩ := h
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hIndexLtM, v, hWitness, h1, h2⟩)
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, hWitness, h1, h2⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hIndexLtM, v, hWitness, h1, h2⟩)

end ZetaTheory.LogBlockApproximation.BlockSpacing
