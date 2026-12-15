/- Reading edition
Combines finite planar approximation and quantitative tensor bounds to transfer lower
bounds from admissible flat valuations to estimates with an error proportional to format
size.
-/

module

public import P.Auxiliary.T.TensorApproximabilitySubstitutionBoundsPart2
import P.Auxiliary.O.OffDiagonalPairsLiouvilleSetupPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

def admissibleFlats : Set Flat := {G | G.asympMonotoneAll ∧ G.PositivelyHomogeneous}

theorem exists_discretization_bound (F : Flat) (hF : F ∈ admissibleFlats) (L : List (LabeledTensor EuclideanPlane)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : CellSide → Λ) (π : EuclideanPlane → Λ)
      (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = referencePoint l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧
      0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : LabeledTensor EuclideanPlane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
        x.logFormatSize ≤ N →
        (∀ G ∈ admissibleFlats, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧
          Integral b ∧
          AsympRestricts GrowthClass.allFunctions (push e (oppositeSideDelta (Fin w))) (tensor2 (scale2 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧
          (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (mkLabeled b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : LabeledTensor EuclideanPlane := ⟨Unit, fun _ => Unit, fun _ => 1, fun _ => 0⟩
  have hl : ∀ l ∈ one :: L, ∀ v, ‖l.y v‖ ≤ 1 := by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun _ => by simp [one], hL⟩
  haveI : Subsingleton ((one :: L).get 0).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, hOneLeI2, hAlphaLe, pos, e, π, ϱ, B, h1, h2, h3, h4, h5⟩ :=
    Liouville.exists_finite_planar_restriction_data F hF.1 hF.2 (one :: L).get (fun i => hl _ (List.get_mem _ _))
      (i₀ := 0) (fun h => one_ne_zero (congrFun h fun _ => ())) hδ hκ
  refine ⟨Λ, hOneLeI2, hAlphaLe, pos, e, π, ϱ, B, h1, h2, h3, h4, fun x N v hx hx0 hy hN hNorm8 hWitness =>
    h5 x N v hx hx0 hy hN hNorm8 fun G hG hG' hGProp => hWitness G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hl'
  exact hGProp i.succ

theorem exists_approx_lower_bound (F : Flat) (hF : F ∈ admissibleFlats) (L : List (LabeledTensor EuclideanPlane)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ C : ℝ, ∀ (x : LabeledTensor EuclideanPlane) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logFormatSize ≤ N →
      (∀ G ∈ admissibleFlats, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.Approximable x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, hRho, hB, h⟩ :=
    exists_discretization_bound F hF L δ (κ / 3) hL hδ (by positivity)
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  refine ⟨10 * B + 1, fun x N v s H hx hx0 hy hN hNorm8 hWitness ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hT, hY, hYSpec, hwB, hVal⟩ := h x N v hx hx0 hy hN hNorm8 hWitness
  obtain ⟨z, -⟩ := Function.ne_iff.1 hx0
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hε : 0 < min (κ / 3) 1 := by positivity
  have hOneLeRho : (1 : ℝ) ≤ ϱ := by exact_mod_cast hRho
  have hX : ∑ _ : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi, Nat.cast_pow, Nat.cast_prod,
      Real.log_pow, Real.log_prod fun u _ => this u, sum_const, card_univ, nsmul_eq_mul]
    have hLogCardSum : ∑ u, Real.log (Fintype.card (x.X u)) ≤ N := hNorm8
    nlinarith [mul_le_mul_of_nonneg_left hLogCardSum
        (mul_nonneg (Nat.cast_nonneg ϱ) (Nat.cast_nonneg (Fintype.card Λ))),
      mul_le_mul_of_nonneg_right hB (zero_le_one.trans hN)]
  have key := F.subst hF.1 pos e he hb hT hX hY hYSpec (by simpa using hwB) ?_
    (((ha.move hNorm8 (pos ∘ (π ∘ x.y)) (by positivity) fun u => (F.distEq _ _).trans_le
      (hπ _ (hy u))).push _).scale2 (hx.push _) hRho hε)
  · rw [Fintype.card_fin] at key
    have h1 : κ / 3 ≤ κ / 3 * (ϱ * N) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hOneLeRho hN)
    have h2 : (ϱ : ℝ) * (v - κ * N) ≤ ϱ * s := by linarith [min_le_left (κ / 3) 1]
    exact le_of_mul_le_mul_left h2 (by positivity)
  · nlinarith [min_le_right (κ / 3) 1, mul_le_mul_of_nonneg_left hOneLeRho
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 10 * B + 1)
      (zero_le_one.trans hN))]

theorem RealizableByFlat.minimalFlatData_nonempty (h : DistinguishedFlatExists) : Nonempty MinimalFlatLiouvilleData := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G, hG, -, hGSpec⟩ := F₀.exists_homogeneous_flat_below
  have hK : IsClosed admissibleFlats := (isClosed_asymp_monotone GrowthClass.allFunctions).inter isClosed_positively_homogeneous
  obtain ⟨F, hF, hFSpec⟩ := exists_minimal_flat hK ⟨G, hGSpec _ hF₀, hG⟩
  refine ⟨⟨admissibleFlats, hK, fun G hG => hG.2, F, hF, hFSpec, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := exists_approx_lower_bound F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx hx0 hy hN hNorm8 hS hWitness ha => ?_⟩
  obtain ⟨A, hAN, hA, hASpec⟩ := LabeledTensor.supportLogLe.exists_restriction (T := x.T) (y := x.y) hNorm8
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hx0
  have := hC (mkLabeled (fun z : ∀ v, A v => x.T fun v => z v) x.y) N v _ _ (fun z => hx _)
    (Function.ne_iff.2 ⟨fun v => ⟨z v, hA z hz v⟩, hz⟩) hy hN (by simpa [LabeledTensor.logFormatSize] using hAN)
    (fun G hG hl => (hWitness G hG hl).trans_eq (G.toTensorValuation.congr hASpec x.y))
    ((ha.to_approximable hx hS (half_pos hκ)).restrict2 A)
  nlinarith

end AuxiliaryTheory
