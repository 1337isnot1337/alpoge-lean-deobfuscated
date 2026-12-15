/- Reading edition
Defines the finite set of distinct non-opposite pairs of points, shows it is nonempty for
reference configurations, and builds discretized planar configurations with logarithmic
size and value bounds for tensor estimates.
-/

module

public import P.Auxiliary.F.FinitePlaneNetsAndOppositeSideBoundsPart2
public import P.Auxiliary.L.LiouvilleTensorConstructionAndBoundsPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → EuclideanPlane} {e : CellSide → Λ}

open Classical in
noncomputable def offDiagonalPairs (e : CellSide → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ NotOppositePair e z.1 z.2}

theorem mem_distinct_related_pairs {p q : Λ} : (p, q) ∈ offDiagonalPairs e ↔ p ≠ q ∧ NotOppositePair e p q := by
  simp [offDiagonalPairs]

theorem offDiagonalPairs_nonempty (he : ∀ l, pos (e l) = referencePoint l) : (offDiagonalPairs e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), mem_distinct_related_pairs.2 ⟨fun h => ?_, notOppositePair_cross he true true⟩⟩
  have := point_embedding_injective ((he (0, true)).symm.trans ((congrArg pos h).trans (he (1, true))))
  simp at this

theorem asympRestricts_of_valuation_bounds (he : ∀ l, pos (e l) = referencePoint l) (Q : Type) [Fintype Q] [DecidableEq
    Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p)
        → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p,
        Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (hLipschitz5 : ∀ f : TensorValuation Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ offDiagonalPairs e, f.d z.1 z.2 ≤ s * dist (pos z.1)
        (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (mkLabeled (ℓ i) id) + ρ i * s ≤ f.val (mkLabeled b id))
    (h : ∀ f : TensorValuation Λ, f.asympMonotoneAll → (∀ p q, NotOppositePair e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (mkLabeled (ℓ i) id) + ρ i ≤ f.val (mkLabeled b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (mkLabeled x id) +
          f.val (mkLabeled b id)) :
    AsympRestricts GrowthClass.allFunctions (push e (oppositeSideDelta Q)) (tensor2 x b) := by
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  refine AsympRestricts.eventually_restricts_tensorPow (hx.1.tensor2 hb.1) (tensor_ne_zero hx.2 hb.2) fun f hf => ?_
  rw [f.push', Function.id_comp, f.mul x b id hx.2 hb.2]
  refine (val_oppositeDelta_le f e Q).trans ?_
  obtain ⟨s, hs, hd, hWitness⟩ := hLipschitz5 f
  have hd' : ∀ p q, NotOppositePair e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    rcases eq_or_ne p q with rfl | hNonzero
    · simp [f.d_self]
    · exact hd (p, q) (mem_distinct_related_pairs.2 ⟨hNonzero, hpq⟩)
  have hL : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rcases hs.eq_or_lt with rfl | hs0
  · nlinarith [sum_opposite_dist_le he f le_rfl hd', f.nonneg2 (mkLabeled x id), f.nonneg2 (mkLabeled b id)]
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.2 hs
  have key := h _ (hf.scale_transfer_props _ hsi)
    (fun p q hpq => by rw [TensorValuation.scale_d, inv_mul_le_iff₀ hs0]; exact hd' p q hpq)
    fun i hi => by
      simp only [TensorValuation.scale_val]
      linarith [mul_le_mul_of_nonneg_left (hWitness i hi) hsi, mul_inv_cancel_right₀ hs0.ne' (ρ i)]
  simp only [TensorValuation.scale_d, TensorValuation.scale_val, ← mul_sum] at key
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 hs0)
  linarith

end

theorem exists_nat_log_between {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 :=
    by
  have h1 : 1 < Real.exp y := by simpa using Real.exp_lt_exp.2 hy
  have hc := Nat.le_ceil (Real.exp y)
  have hc' : (⌈Real.exp y⌉₊ : ℝ) < Real.exp y + 1 := Nat.ceil_lt_add_one (Real.exp_pos y).le
  have hw : 0 < (⌈Real.exp y⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp y⌉₊, ?_, (Real.le_log_iff_exp_le hw).2 hc, ?_⟩
  · have : (1 : ℝ) < ⌈Real.exp y⌉₊ := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  · rw [Real.log_le_iff_le_exp hw, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]

theorem exists_small_scale_logFormatSize {ι : Type} [Fintype ι] (l : ι → LabeledTensor EuclideanPlane) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 <
    κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).logFormatSize) ≤ δ := by
  have hn : ∀ i, 0 ≤ (l i).logFormatSize := fun i => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hS : 0 < 4 * (∑ i, (l i).logFormatSize + 1) := by linarith [sum_nonneg fun i (_ : i ∈ univ) => hn i]
  obtain ⟨m, hm0, hm1, hMProductLeDelta⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ κ / 4 ∧ m * (4 * (∑ i, (l i).logFormatSize + 1)) ≤ δ :=
    ⟨_, by positivity, min_le_left _ _, (le_div_iff₀ hS).1 (min_le_right _ _)⟩
  refine ⟨m, hm0, by linarith, fun i => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hn j) (mem_univ i)) hm0.le]

theorem exists_finite_planar_restriction_data (F : Flat) (hF : F.asympMonotoneAll) (hF' : F.PositivelyHomogeneous) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (l : ι → LabeledTensor EuclideanPlane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l
        i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : CellSide → Λ) (π : EuclideanPlane → Λ) (ϱ :
        ℕ) (B : ℝ),
      (∀ l, pos (e l) = referencePoint l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : LabeledTensor EuclideanPlane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logFormatSize ≤ N
          →
        (∀ G : Flat, G.asympMonotoneAll → G.PositivelyHomogeneous → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          AsympRestricts GrowthClass.allFunctions (push e (oppositeSideDelta (Fin w))) (tensor2 (scale2 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (mkLabeled b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', hKappaSmall, hKappaDelta⟩ := exists_small_scale_logFormatSize l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := flat_near_gadget_trichotomy F l hl hκ' hKappaDelta
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := exists_fine_grid_net hκ'
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  obtain ⟨ℓ, hEllIntegral, hEllNonneg, hEvalAux⟩ : ∃ ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ, (∀ i, Integral (ℓ i)) ∧
      (∀ i, (l i).T ≠ 0 → ℓ i ≠ 0) ∧
      ∀ (G : TensorValuation Λ) i, G.val (mkLabeled (ℓ i) id) = G.val (mkLabeled (l i).T (π ∘ (l i).y)) := by
    choose q hq hIntegral54 using fun i => exists_integral_scaling (l i).T
    have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hq i).ne'
    refine ⟨fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T), fun i => (hIntegral54 i).push _,
      fun i hi => push_ne_zero (smul_ne_zero (hq' i) hi) _, fun G i => ?_⟩
    rw [G.push', Function.id_comp, G.smul (hq' i)]
  have hComapValEq : ∀ i, (F.comap2 pos).val (mkLabeled (ℓ i) id) = F.val (mkLabeled (l i).T (pos ∘ π ∘ (l i).y)) :=
    fun i => hEvalAux _ i
  obtain ⟨c, hc, hCSpec⟩ := exists_liouville_witness (F.comap2 pos)
    (offDiagonalPairs_nonempty he) (len := fun z => dist (pos z.1) (pos z.2))
    (fun z hz => dist_pos.2 (hpos.ne (mem_distinct_related_pairs.1 hz).1))
    (fun z _ => by rw [TensorValuation.comap_d, F.distEq])
    hEllIntegral (hEllNonneg i₀ h₀)
  obtain ⟨ϱ, hTwoCDivKappaLtRho⟩ := exists_nat_gt (2 * c / κ)
  have hRhoPos : (0 : ℝ) < ϱ := (div_nonneg (by linarith) hκ.le).trans_lt hTwoCDivKappaLtRho
  have hTwoCLtRhoKappa : 2 * c < ϱ * κ := (div_lt_iff₀ hκ).1 hTwoCDivKappaLtRho
  obtain ⟨M, hValLeM⟩ := Finite.exists_le fun i => F.val (mkLabeled (l i).T (pos ∘ π ∘ (l i).y))
  have hMNonneg : 0 ≤ M := (F.nonneg2 _).trans (hValLeM i₀)
  set α : ℝ := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have hRhoDivGammaNonneg : 0 ≤ (ϱ : ℝ) / γ := by positivity
  have hTPos : 0 < t := by rw [ht]; linarith [mul_nonneg hα0 hMNonneg]
  have hCProductNonneg : 0 ≤ c * (32 * (t + 1) + α + 1) := mul_nonneg hc (by linarith)
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ,
    ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1), he,
    fun p hp => (hπ p hp).1.trans (by linarith), by exact_mod_cast hRhoPos, by linarith, ?_⟩
  intro x N v hxI hx0 hxy hN hNAux hWitness
  have hNNonneg : 0 ≤ N := by linarith
  have hVLeN : v ≤ N := (hWitness F hF hF' fun i => by linarith).trans <| by
    simpa using F.val_le_of_ball (x.bound_self.mono hNAux) 0 zero_le_one fun u => by
      rw [F.distEq, dist_zero_left]; exact hxy u
  obtain ⟨w, hWSpec, hwl, hwu⟩ := exists_nat_log_between (mul_pos hTPos (by linarith : 0 < N))
  have hTMulNEq : t * N = ϱ * N / γ + ϱ * N + α * M * N := by rw [ht]; ring
  have hRhoNLeGammaLogW : (ϱ : ℝ) * N ≤ γ * Real.log w := by
    have h1 : (ϱ : ℝ) * N / γ ≤ Real.log w := by
      linarith [mul_nonneg (mul_nonneg hα0 hMNonneg) hNNonneg, mul_nonneg hRhoPos.le hNNonneg]
    linarith [(div_le_iff₀ hγ).1 h1]
  set u := max 0 (v - 2 * κ' * N) with hu
  have hu1 : v - 2 * κ' * N ≤ u := hu ▸ le_max_right _ _
  have hRhoULeRhoN : (ϱ : ℝ) * u ≤ ϱ * N :=
    mul_le_mul_of_nonneg_left (hu ▸ max_le hNNonneg (by linarith [mul_nonneg hκ'.le hNNonneg])) hRhoPos.le
  obtain ⟨a, hFourRhoNLeADelta, hALeAlphaN⟩ : ∃ a : ℕ, 4 * ϱ * N ≤ a * δ ∧ (a : ℝ) ≤ α * N := by
    refine ⟨⌈4 * ϱ * N / δ⌉₊, (div_le_iff₀ hδ).1 (Nat.le_ceil _), ?_⟩
    have : α * N = 4 * ϱ * N / δ + N := by rw [hα]; ring
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * ϱ * N / δ)]
  set Γ := 32 * Real.log w - ϱ * u with hΓ
  obtain ⟨Y, _, b, hB2, hBaseCoordNeZero, hBAux, hbz, hbF, hbs⟩ := hCSpec a Γ fun i => by
    rw [hComapValEq]
    linarith [mul_le_mul hALeAlphaN (hValLeM i) (F.nonneg2 _) (mul_nonneg hα0 hNNonneg),
      div_nonneg (mul_nonneg hRhoPos.le hNNonneg) hγ.le,
      mul_nonneg (mul_nonneg hα0 hMNonneg) hNNonneg, mul_nonneg hRhoPos.le hNNonneg]
  have hB : c * (Γ + a + 1) ≤ (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have := mul_le_mul_of_nonneg_left (show Γ + a + 1 ≤ (32 * (t + 1) + α + 1) * N by
      linarith [mul_nonneg hRhoPos.le (hu ▸ le_max_left _ _ : (0 : ℝ) ≤ u)]) hc
    linarith [mul_nonneg (add_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) hTPos.le) hNNonneg]
  haveI : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
  refine ⟨w, Y, inferInstance, b, hWSpec, hB2, asympRestricts_of_valuation_bounds he (Fin w)
    ⟨(hxI.push _).scale2 _, tensorPow_ne_zero (push_ne_zero hx0 _) _⟩ ⟨hB2, hBaseCoordNeZero⟩ ℓ a
    _ hbs fun f hf hd hLocalBound7 => ?_, hBAux.trans hB, fun z => (hbz z).trans (Real.exp_le_exp.2 hB),
    by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) hNNonneg,
      mul_nonneg hCProductNonneg hNNonneg], ?_⟩
  · rw [Fintype.card_fin, f.pow, f.push', Function.id_comp]
    have hax := sum_opposite_dist_le he f zero_le_one (by simpa using hd)
    have hb := hLocalBound7 i₀ (hEllNonneg i₀ h₀)
    rw [hComapValEq, F.preservesRelation2 _ _ fun u v => by rw [Subsingleton.elim u v]] at hb
    have hx := mul_nonneg hRhoPos.le (f.nonneg2 (mkLabeled x.T (π ∘ x.y)))
    have hGammaLeValB : Γ ≤ f.val (mkLabeled b id) := by
      linarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (f.nonneg2 (mkLabeled (ℓ i₀) id))]
    rcases hcases Λ pos e π he hπ x N v hxy hNAux hWitness f hf hd with h1 | ⟨i, hi⟩ | h3
    · linarith [mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg w)]
    · have hTi : (l i).T ≠ 0 := fun h => by rw [h, f.zero, F.zero] at hi; linarith
      have hi' := hLocalBound7 i (hEllNonneg i hTi)
      rw [hEvalAux, hComapValEq] at hi'
      linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
    · linarith [mul_le_mul_of_nonneg_left (hu ▸ max_le (f.nonneg2 _) h3 : u ≤ _) hRhoPos.le,
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
  · rw [TensorValuation.comap_val, Function.comp_id] at hbF
    linarith [mul_le_mul_of_nonneg_left hu1 hRhoPos.le, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : κ' ≤ κ / 4) hRhoPos.le) hNNonneg,
      le_mul_of_one_le_right (mul_nonneg hRhoPos.le hκ.le) hN]

end Liouville

end AuxiliaryTheory
