/- Reading edition
Shows that every vector produced by a profile realization stays in any closed cone stable
under scaling and box sums containing the generating vectors, and derives orthogonality
and nonnegativity consequences.
-/

module

public import P.PrimeCoordinates.R.RoundedProfileExtremalityAndError
public import P.PrimeCoordinates.R.RoundingLevelsAndFiniteMeasures
import P.PrimeCoordinates.B.BoundedProfilePairCoordinates
import P.PrimeCoordinates.C.ClosedConeRangeOfEquivariantEmbedding

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace ProjectivePoints PairDescent

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}

private theorem gram_action_eq_gram_inv_action (g : finitaryGL p) (x y : M.F) : pairing2 (a.toFiltration3 g x) y = pairing2 x (a.toFiltration3 g⁻¹ y) := by
  conv_rhs => rw [← gram_to_filtration_action g, ← GroupAction2.act_mul, mul_inv_cancel, GroupAction2.act_one]

private theorem exists_ne_pair (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  obtain ⟨v, w, hv, hw, hvw⟩ := exists_two_other_projective_points s
  exact (em (t = v)).elim (fun h => ⟨w, hw, by rwa [h]⟩) fun h => ⟨v, hv, h⟩

private theorem half_smul_two_smul (x : M.F) : (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • x) = x := by
  rw [← mul_smul, show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num, one_smul]

namespace ProfileRealization
open EquivariantFiltrationPair
variable [IsAlgClosed K] (hM : M.mass2 = 1) {X : EquivariantFiltrationPair a} (B : ProfileRealization X)
include hM
private theorem star_eq_twice_weighted_coordinate (l : ℝ≥0) (s) : X.star l (embed2 p s) =
    (2 : ℝ≥0) • (B.weight3 ((GaloisWeightFamily.const l).extendedProfile3.add (GaloisWeightFamily.const l).roundingDeficit)).coordinateSetoid s := by
  rw [EquivariantFiltrationPair.star_eq_smul_star_one hM, ((B.realize_const_eqv_smul l).star hM 1 _).symm, star_eq_rounding_error_coordinate hM B, smul_projective_coordinate]

theorem pair_cone_extend {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
    [Algebra (ZMod p) K] {a : GroupAction2 (finitaryGL p) M}
    {b : GroupAction2 (finitaryGL p) N} (hN : N.mass2 = 1) {X : EquivariantFiltrationPair a} {X' : EquivariantFiltrationPair b} (B : ProfileRealization X)
    (B' : ProfileRealization X') (𝒦 : Set (M.F × N.F)) (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦) (hl : ∀ s, (X.coordinateSetoid s, X'.coordinateSetoid s) ∈ 𝒦)
    (hf : ∀ l s, (X.star l (embed2 p s), X'.star l (embed2 p s)) ∈ 𝒦) (γ s) :
    ((B.weight3 γ).coordinateSetoid s, (B'.weight3 γ).coordinateSetoid s) ∈ 𝒦 := by
  have := B.fin; have := B'.fin
  have hm : (B.m + B'.m) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [Measure.add_apply, B.supp, B'.supp]
  obtain ⟨u, hsu, -⟩ := exists_ne_pair s s
  rw [← B.profile_pair_zero_right γ s u, ← B'.profile_pair_zero_right γ s u]
  refine profile_relation_of_additive_tests (B.m + B'.m) hm (fun γ γ' => ∀ s t, s ≠ t →
    (B.profilePair γ γ' s t, B'.profilePair γ γ' s t) ∈ 𝒦) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ γ (.const 0) s u hsu
  · intro γ γ' δ δ' e h s t hst
    rw [← B.profile_pair_eq_of_cross_add_eq hst e, ← B'.profile_pair_eq_of_cross_add_eq hst e]; exact h s t hst
  · intro γ γ' δ δ' h₁ h₂ s t hst
    rw [B.profile_pair_add hst, B'.profile_pair_add hst]; exact hb (_, _) (h₁ s t hst) (_, _) (h₂ s t hst)
  · intro c γ γ' h s t hst; rw [B.profile_pair_smul, B'.profile_pair_smul]; exact hs c (_, _) (h s t hst)
  · intro γ γ' h s t hst; rw [B.profile_pair_swap, B'.profile_pair_swap]; exact h t s hst.symm
  · intro γ γ' h s t hst
    obtain ⟨u, hsu, htu⟩ := exists_ne_pair s t
    have := hs (1 / 2) _ (hb (_, _) (h s t hst) (_, _) (h s u hsu))
    rw [B.profile_pair_zero_right, B'.profile_pair_zero_right]
    rwa [B.profile_pair_add_distinct_seconds hst hsu htu, B'.profile_pair_add_distinct_seconds hst hsu htu, half_smul_two_smul, half_smul_two_smul] at this
  · intro γ γ' h s t hst
    rw [← hc.closure_eq, Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, δ', hδ, hDeltaPrime⟩ := h (ε ^ 2) (by positivity)
    refine ⟨_, hδ s t hst, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨B.dist_profile_pair_lt_of_integral_lt hst hm (Measure.le_add_right le_rfl) hε hDeltaPrime,
      B'.dist_profile_pair_lt_of_integral_lt hst hm (Measure.le_add_left le_rfl) hε hDeltaPrime⟩
  · intro s t _; rw [B.profile_pair_zero_right, B'.profile_pair_zero_right, B.one.coordinateSetoid, B'.one.coordinateSetoid]; exact hl s
  · intro l _ s t _
    have := hs (1 / 2) _ (hf l s)
    rw [B.profile_pair_zero_right, B'.profile_pair_zero_right]
    rwa [star_eq_twice_weighted_coordinate hM B, star_eq_twice_weighted_coordinate hN B', half_smul_two_smul, half_smul_two_smul] at this

theorem cone2 (𝒦 : Set M.F) (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (hl : ∀ s, X.coordinateSetoid s ∈ 𝒦)
    (hf : ∀ l s, X.star l (embed2 p s) ∈ 𝒦) (γ s) : (B.weight3 γ).coordinateSetoid s ∈ 𝒦 :=
  pair_cone_extend hM hM B B {x | x.1 ∈ 𝒦} (hc.preimage continuous_fst) (fun c x hx => hs c x.1 hx)
    (fun _ hx _ hy => hb _ hx _ hy) hl hf γ s

private theorem gram_weighted_coordinate_nonneg {u : M.F} (h : ∀ s, 0 ≤ pairing2 (X.coordinateSetoid s) u) (γ s) :
    0 ≤ pairing2 ((B.weight3 γ).coordinateSetoid s) u := by
  refine cone2 hM B {z | 0 ≤ pairing2 z u} (inner_nonneg_closed_convex u).1 (nonneg_gram_smul_mem u) (nonneg_gram_box_mem u) h
    (fun l t => ?_) γ s
  refine le_trans (Finset.sum_nonneg fun v _ => ?_) (sum_gram_le_supportFiberLimit (u := u) ..)
  simp only [inner_smul_left2]; exact mul_nonneg l.2 (h _)

theorem eval_pairing_cancels_of_initial_vanish (n : ℕ) (S : M.Sub Unit)
    (h : ∀ d φ, IsAdmissibleForm p φ → (∀ i < n, φ (e p i) = 0) → φ d ≠ 0 →
      Filtration2.IsCellSplit (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsAdmissibleForm p φ) (hn : ∀ i < n, φ (e p i) = 0) (hd : φ d ≠ 0) :
    pairing2 (Filtration2.indicator2 S) ((B.weight3 γ).F d) = 0 ∧ pairing2 (Filtration2.indicator2 S) ((B.weight3 γ).H φ) = 0 := by
  obtain ⟨g, hg₁, hg₂⟩ := exists_finitaryGL_map_coordForm hφ hd
  obtain ⟨N, hN⟩ := exists_doubling_element g (n := n) (hg₂ ▸ hn)
  have hGramZeroAboveN : ∀ l > N, ∀ s, pairing2 (Filtration2.indicator2 S) (a.toFiltration3 (g * swapCoords p 1 l) (X.coordinateSetoid s)) = 0 :=
    fun l hl => gram_coordinate_eq_zero X _ fun s t hst =>
      h _ _ ((admissible_projectiveForm t).dualAction _) (hN l hl t) (by
        change projectiveForm2 t ((g * swapCoords p 1 l).1.symm ((g * swapCoords p 1 l).1 (projectiveVector s))) ≠ 0
        rw [LinearEquiv.symm_apply_apply]; exact mt projectiveForm_vector_eq_zero_iff.1 (Ne.symm hst))
  obtain ⟨hF, hH⟩ := f_zero_and_h_zero_mem_of_cone (B.weight3 γ) (inner_nonneg_closed_convex (a.toFiltration3 g⁻¹ (Filtration2.indicator2 S))).1 (nonneg_gram_smul_mem _)
    (nonneg_gram_box_mem _) N fun l hl s => by
      change 0 ≤ pairing2 _ _
      rw [gram_action_eq_gram_inv_action, ← GroupAction2.act_mul, ← mul_inv_rev]
      refine gram_weighted_coordinate_nonneg hM B (fun s => ?_) γ s
      rw [← gram_action_eq_gram_inv_action, inner_comm]; exact (hGramZeroAboveN l hl s).ge
  have hFiltrationFZero : a.toFiltration3 g ((B.weight3 γ).f 0) = (B.weight3 γ).F d := by
    rw [← (B.weight3 γ).F_smul_weight _ d (inv_ne_zero hd), ← hg₁]; exact (B.weight3 γ).F_equivariant2 g _ (e_ne_zero2 0)
  have hFiltrationHZero : a.toFiltration3 g ((B.weight3 γ).h 0) = (B.weight3 γ).H φ := by
    rw [← hg₂]; exact (B.weight3 γ).H_equivariant g _ (admissible_coordForm 0)
  have := ((B.weight3 γ).filtration_compatible hφ hd).inner_add_inner_nonpos (Filtration2.indicator2 S)
  rw [← hFiltrationFZero, ← hFiltrationHZero] at this ⊢
  simp only [inner_comm (Filtration2.indicator2 S), gram_action_eq_gram_inv_action] at this ⊢
  constructor <;> linarith [hF.out, hH.out]

theorem eval_pairing_cancels (S : M.Sub Unit)
    (h : ∀ d φ, IsAdmissibleForm p φ → φ d ≠ 0 → Filtration2.IsCellSplit (X.F d) (X.H φ) S) (γ d φ)
    (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) :
    pairing2 (Filtration2.indicator2 S) ((B.weight3 γ).F d) = 0 ∧ pairing2 (Filtration2.indicator2 S) ((B.weight3 γ).H φ) = 0 :=
  eval_pairing_cancels_of_initial_vanish hM B 0 S (fun d φ hφ _ hd => h d φ hφ hd) γ d φ hφ (by simp) hd

end ProfileRealization
theorem ProfileRealization.extension_of_compatible_data [IsAlgClosed K] (hM : M.mass2 = 1) (i : EquivariantEmbedding a b) (X : EquivariantFiltrationPair a)
    (B : ProfileRealization (X.transfer3 i)) : Nonempty (ProfileRealization X) := by
  have hN : N.mass2 = 1 := (FiniteRankModel.PreservesDim.mass2 (φ := i.hom) i.size2).trans hM
  have coordinateSetoid : ∀ γ s, (B.weight3 γ).coordinateSetoid s ∈ Set.range i.toFiltration3 := fun γ s =>
    ProfileRealization.cone2 hN B _ (isClosed_range_toFiltration i) (smul_mem_range_toFiltration i) (box_mem_range_toFiltration i)
      (fun s => ⟨_, (EquivariantFiltrationPair.transfer_projective_coordinate i X s).symm⟩)
      (fun l s => ⟨_, (EquivariantFiltrationPair.transfer_star hM i X l _).symm⟩) γ s
  choose P hP using fun γ => exists_pullback_of_range_mem i (coordinateSetoid γ)
  have inj : ∀ {Y Z : EquivariantFiltrationPair a}, (Y.transfer3 i).Eqv (Z.transfer3 i) → Y.Eqv Z := fun h =>
    ⟨toFiltration_injective i h.1, toFiltration_injective i h.2⟩
  have hMapFZero : ∀ γ, i.toFiltration3 ((P γ).f 0) = (B.weight3 γ).f 0 := fun γ => (hP γ).1
  have h0 : ∀ γ, i.toFiltration3 ((P γ).h 0) = (B.weight3 γ).h 0 := fun γ => (hP γ).2
  have hP' : ∀ γ, (B.weight3 γ).Eqv ((P γ).transfer3 i) := fun γ => ⟨(hMapFZero γ).symm, (h0 γ).symm⟩
  have pairing4 : ∀ γ γ', (P γ).pairing4 (P γ') = (B.weight3 γ).pairing4 (B.weight3 γ') := fun γ γ' => by
    rw [EquivariantFiltrationPair.pairing4, ← gram_mapFiltration _ (i.size2 Unit) ((P γ).f 0)]; exact congrArg₂ pairing2 (hMapFZero γ) (hMapFZero γ')
  refine ⟨⟨B.m, B.fin, B.supp, P, fun γ γ' hGamma e => ?_, fun c γ γ' e => inj ?_,
    fun γ γ' => (pairing4 γ γ').trans (B.inner_eq_integral_mul γ γ'),
    inj ⟨(hMapFZero _).trans B.one.1, (h0 _).trans B.one.2⟩,
    fun I γ e => (EquivariantFiltrationPair.extremal_transfer_iff hM i).1 ((B.indicatorProfile I γ e).congr hN (hP' γ))⟩⟩
  · have s := B.add γ γ' hGamma e
    have box : ∀ x y : M.F, i.toFiltration3 (x ⊞₂ y) = i.toFiltration3 x ⊞₂ i.toFiltration3 y := isoTransfer_add _ (i.size2 Unit)
    refine ⟨(EquivariantFiltrationPair.transfer_compatible_iff i).1 (s.1.congr (hP' γ) (hP' γ')), toFiltration_injective i ?_,
      toFiltration_injective i ?_⟩
    · rw [box, hMapFZero, hMapFZero, hMapFZero]; exact s.2.1
    · rw [box, h0, h0, h0]; exact s.2.2
  · rw [EquivariantFiltrationPair.transfer_smul3]
    exact ⟨(hMapFZero γ').trans ((B.smul c γ γ' e).1.trans (congrArg (c • ·) (hMapFZero γ).symm)),
      (h0 γ').trans ((B.smul c γ γ' e).2.trans (congrArg (c • ·) (h0 γ).symm))⟩

end AuxiliaryTheory.PrimeCoordinates
