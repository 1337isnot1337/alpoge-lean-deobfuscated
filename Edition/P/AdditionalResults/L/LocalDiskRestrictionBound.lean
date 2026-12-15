/- Reading edition
P.M98662 · Covering a small disc by C · r⁻² · log(1/η) pieces

Consider at most p vectors c_a(u), each with at most m components. For a centre z₀ (`zeta7`),
each component either vanishes for |u − z₀| < 3ρ or is Taylor-dominated with data (μ, κ, ρ) at
every point with |u − z₀| < θρ, with θ as in P.M26999. Each c_a has a component that is not
identically zero for |u − z₀| < 3ρ. A piece has at most one point or admits a map τ with |τ| ≤ r.
In the latter case each c_a(u), after scaling, is within η of h_a(τ(u)) for some h_a
holomorphic on the unit disc with ‖h_a‖ ≤ 2 and ‖h_a(0)‖ = 1.
For 0 < r, η ≤ 1/4 the disc |u − z₀| < θρ/2 has a cover by at most
C · r⁻² · log(1/η) pieces, and C depends only on μ, κ, m and p (source lines 22–291).

Let Z consist of z₀ and the zeros in |u − z₀| < θρ of the components that do not vanish
identically. By P.M26999 there are at most 1 + pmμ points in Z (lines 64–76). For each u
let ζ be a nearest point of Z. Split the disc into three parts (lines 98–108).

1. The points of Z are pieces themselves (lines 109–114).
2. `Flat`: |u − ζ| ≤ ηρ/(4κ), and for each a one Taylor term of degree at most μ
   dominates each other term through degree μ by a factor L = 2(μ + 1)/η.
   By P.M11891 each c_a is constant up to scaling and an error η. One piece
   suffices for each ζ and each choice of degrees, at most |Z|(μ + 1)ᵖ in all (lines 115–205).
3. `Shell`: the rest. Here log|u − ζ| lies between log(ηρ/(4κ)) and log(θρ/2), or within log L
   of one of the at most p(μ + 1)² centres that P.M88524 gives at ζ. These ranges meet at most
   a constant times log(1/η) annuli h ≤ |u − ζ| < 2h with h a power of 2 (lines 206–259). In
   such an annulus every point of Z is at distance at least h from u. P.M78620 then bounds the
   components on discs of radius σh, and P.M67952 uses at most 100σ⁻²r⁻² pieces
   (lines 260–279).

So log(1/η) counts annuli and r⁻² counts squares of a grid in each of them. Lines 299–325
remove the assumption κ ≥ 1. For κ < 1 no function is dominated, so either there is no vector
c_a or the disc is empty.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements
import P.AdditionalResults.R.RestrictionCoverCombinators
import P.AdditionalResults.C.CauchyTaylorFoundations
import P.AdditionalResults.E.ExponentialSumGrowthShifts
import P.AdditionalResults.D.DominatedZeroCounting
import P.AdditionalResults.Z.ZeroFreeDoublingEstimate
import P.AdditionalResults.G.GridCellDiameterBounds
import P.AdditionalResults.D.DominantTaylorTermApproximation
import P.AdditionalResults.L.LocalZeroSetAndLogBounds
import P.AdditionalResults.D.DyadicScaleCountingBounds
import P.AdditionalResults.A.AnnulusPieceRestriction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.DiskCovering

open Metric

set_option maxHeartbeats 400000 in
theorem restricts_on_ball_of_one_le_kappa (μ : ℕ) (κ : ℝ) (m p : ℕ) (hκ : 1 ≤ κ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (zeta7 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball zeta7 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball zeta7 (doubleLowerThreshold μ κ * ρ), IsTaylorDominated μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball zeta7 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      RestrictsWithDiagonal c r η (ball zeta7 (doubleLowerThreshold μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η)) := by
  classical
  have hSigAux := sig_pos μ
  have hσ2 := sig_le_half μ
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  set baseConst : ℝ := 1 + (p : ℝ) * m * μ with hZc
  set powConst : ℝ := ((μ : ℝ) + 1) ^ p with hKc
  set reductionConst : ℝ := 4 + (p : ℝ) * ((μ : ℝ) + 1) ^ 2 * (8 * μ + 14) with hBc
  set sigConst : ℝ := 100 / sig μ ^ 2 with hQNonneg
  have hOneLeBound2 : 1 ≤ baseConst := by
    have : (0 : ℝ) ≤ (p : ℝ) * m * μ := by positivity
    rw [hZc]
    linarith
  have hAuxNonneg : 0 ≤ powConst := by positivity
  have hReductionNonneg : 0 ≤ reductionConst := by positivity
  have hDetNonneg : 0 ≤ sigConst := by positivity
  refine ⟨baseConst * (1 + powConst + reductionConst * sigConst), ?_⟩
  intro ι _ J _ c zeta7 ρ r η hp hm hρ hDichotomy6 hnz hr hRLe19 hη hEtaLe14
  have hθ : 0 < doubleLowerThreshold μ κ := doubleLowerThreshold_pos μ κ hκ
  have hThresholdLe : doubleLowerThreshold μ κ ≤ 1 / (16 * κ) := double_lower_threshold_le μ κ hκ
  have hThresholdLeInv : doubleLowerThreshold μ κ ≤ 1 / 16 := hThresholdLe.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  set θ := doubleLowerThreshold μ κ with hThetaDef
  have hX := one_le_log_inv_eta hη hEtaLe14
  have hR := sixteen_le_inv_sq hr hRLe19
  set X := Real.log (1 / η) with hXDef17
  set rInvSq := r⁻¹ ^ 2 with hSqBound
  let P : ∀ a, J a → Prop := fun a α => ¬ ∀ z ∈ ball zeta7 (3 * ρ), c a z α = 0
  have hLocalEstimate5 : ∀ a α, P a α → ∀ ζ ∈ ball zeta7 (θ * ρ), IsTaylorDominated μ κ ρ (fun z => c a z α) ζ :=
    fun a α h => (hDichotomy6 a α).resolve_left h
  have hNotP : ∀ a α, ¬ P a α → ∀ z ∈ ball zeta7 (3 * ρ), c a z α = 0 := fun a α h => not_not.1 h
  have hBallSubset : ball zeta7 (θ * ρ) ⊆ ball zeta7 (3 * ρ) := ball_subset_ball (by nlinarith)
  have hBallSubset2 : ball zeta7 (θ * ρ / 2) ⊆ ball zeta7 (θ * ρ) := ball_subset_ball (by nlinarith)
  have hExistsAlpha : ∀ a, ∃ α, P a α := fun a => by
    obtain ⟨α, z, hz, hc⟩ := hnz a
    exact ⟨α, fun h => hc (h z hz)⟩
  obtain ⟨zeroSet, hSetAux5, hSetSpec2, hSetProp, hSetBound⟩ := exists_finset_zeros_near c P μ κ ρ zeta7 hρ
    (fun a α h => hLocalEstimate5 a α h zeta7 (mem_ball_self (mul_pos hθ hρ))) hθ
  have hSig : (Fintype.card (Σ a, J a) : ℝ) ≤ p * m := by
    have : Fintype.card (Σ a, J a) ≤ p * m := by
      rw [Fintype.card_sigma]
      calc ∑ a, Fintype.card (J a) ≤ ∑ _a : ι, m := Finset.sum_le_sum fun a _ => hm a
        _ = Fintype.card ι * m := by simp
        _ ≤ p * m := Nat.mul_le_mul_right _ hp
    exact_mod_cast this
  have hCardLeBound : (zeroSet.card : ℝ) ≤ baseConst := by
    refine hSetProp.trans ?_
    rw [hZc]
    nlinarith
  have hSetNonempty : zeroSet.Nonempty := ⟨zeta7, hSetAux5⟩
  choose nearestPoint hAtZeros hLocalBound13 using fun u : ℂ => zeroSet.exists_min_image (fun z => ‖u - z‖) hSetNonempty
  have hFarPoints : ∀ u ∈ ball zeta7 (θ * ρ / 2), u ∉ zeroSet →
      0 < ‖u - nearestPoint u‖ ∧ ‖u - nearestPoint u‖ < θ * ρ / 2 := by
    intro u hu hDataZ
    refine ⟨norm_pos_iff.2 (sub_ne_zero.2 fun h => hDataZ (h ▸ hAtZeros u)), ?_⟩
    refine lt_of_le_of_lt (hLocalBound13 u zeta7 hSetAux5) ?_
    simpa [dist_eq_norm] using hu
  set L : ℝ := 2 * ((μ : ℝ) + 1) / η with hL
  have hEightLeL : 8 ≤ L := by
    rw [hL, le_div_iff₀ hη]
    nlinarith
  have hOneLeL : 1 ≤ L := by linarith
  have hLμ : (μ : ℝ) ≤ L * (η / 2) := by
    have : L * (η / 2) = (μ : ℝ) + 1 := by
      rw [hL]
      field_simp
    linarith
  let Nf : Fin (μ + 1) → ℤ := fun l => ((l : ℕ) : ℤ)
  have hNfInj : Function.Injective Nf := fun x y h => Fin.ext (Nat.cast_injective (R := ℤ) h)
  let coeffNorm : ℂ → ∀ a, Fin (μ + 1) → ℝ := fun ζ a l => ‖maskedTaylorCoeff (c a) (P a) l ζ‖
  let isGood : ℂ → Prop := fun u => ∀ a, Good (coeffNorm (nearestPoint u) a) Nf L (Real.log ‖u - nearestPoint u‖)
  let Flat : Set ℂ := {u | u ∈ ball zeta7 (θ * ρ / 2) ∧ u ∉ zeroSet ∧ 4 * κ * ‖u - nearestPoint u‖ ≤ η * ρ ∧ isGood u}
  let Shell : Set ℂ :=
    {u | u ∈ ball zeta7 (θ * ρ / 2) ∧ u ∉ zeroSet ∧ ¬ (4 * κ * ‖u - nearestPoint u‖ ≤ η * ρ ∧ isGood u)}
  have hcov : ball zeta7 (θ * ρ / 2) ⊆ ((↑zeroSet : Set ℂ) ∪ Flat) ∪ Shell := by
    intro u hu
    by_cases hDataZ : u ∈ zeroSet
    · exact Or.inl (Or.inl hDataZ)
    by_cases hF : 4 * κ * ‖u - nearestPoint u‖ ≤ η * ρ ∧ isGood u
    · exact Or.inl (Or.inr ⟨hu, hDataZ, hF.1, hF.2⟩)
    · exact Or.inr ⟨hu, hDataZ, hF⟩
  have hCover : RestrictsWithDiagonal c r η (↑zeroSet : Set ℂ) baseConst := by
    refine restricts_of_cover c r η (K := zeroSet) (fun x => {x.1}) ?_ ?_ fun x => Or.inr Set.subsingleton_singleton
    · rw [Fintype.card_coe]
      exact hCardLeBound
    · intro u hu
      exact Set.mem_iUnion.2 ⟨⟨u, hu⟩, rfl⟩
  let kf : ℂ → ι → Fin (μ + 1) := fun u a =>
    if h : Good (coeffNorm (nearestPoint u) a) Nf L (Real.log ‖u - nearestPoint u‖) then Classical.choose h else 0
  have hFlatApprox : ∀ u ∈ Flat, ∀ a,
      ‖c a u - (u - nearestPoint u) ^ (kf u a : ℕ) • maskedTaylorCoeff (c a) (P a) (kf u a) (nearestPoint u)‖ ≤
        η * (‖maskedTaylorCoeff (c a) (P a) (kf u a) (nearestPoint u)‖ * ‖u - nearestPoint u‖ ^ (kf u a : ℕ)) ∧
      0 < ‖maskedTaylorCoeff (c a) (P a) (kf u a) (nearestPoint u)‖ := by
    rintro u ⟨hu, hDataZ, hFlatProp, hG⟩ a
    obtain ⟨hDistPos2, hBound76⟩ := hFarPoints u hu hDataZ
    have hg := hG a
    have hk : kf u a = Classical.choose hg := dif_pos hg
    have hspec := Classical.choose_spec hg
    rw [← hk] at hspec
    have hdom : ∀ l : Fin (μ + 1), l ≠ kf u a →
        L * ‖maskedTaylorCoeff (c a) (P a) l (nearestPoint u)‖ * ‖u - nearestPoint u‖ ^ (l : ℕ) ≤
          ‖maskedTaylorCoeff (c a) (P a) (kf u a) (nearestPoint u)‖ * ‖u - nearestPoint u‖ ^ (kf u a : ℕ) := by
      intro l hl
      have := hspec l hl
      simp only [coeffNorm, Nf, exp_nat_mul_log _ hDistPos2] at this
      exact this
    have hClosest := hSetSpec2 _ (hAtZeros u)
    have hDistLe : ‖u - nearestPoint u‖ ≤ ρ / 2 := by nlinarith
    refine ⟨dominant_term_approx (c a) (P a) μ κ ρ L η (nearestPoint u) u (kf u a) hρ hη hOneLeL hLμ hDistPos2 hDistLe hFlatProp hκ
      (fun α hP => hLocalEstimate5 a α hP (nearestPoint u) hClosest)
      (fun α hP => hNotP a α hP u (hBallSubset (hBallSubset2 hu))) hdom, ?_⟩
    obtain ⟨α, hP⟩ := hExistsAlpha a
    obtain ⟨-, -, indexK, hIndexLe, hIndexBound, -⟩ := hLocalEstimate5 a α hP (nearestPoint u) hClosest
    have hCoeffPos : 0 < ‖maskedTaylorCoeff (c a) (P a) indexK (nearestPoint u)‖ := by
      refine norm_pos_iff.2 fun h => hIndexBound ?_
      rw [← maskedTaylorCoeff_of_pos (c a) (P a) indexK (nearestPoint u) α hP, h]
      rfl
    by_cases hlk : (⟨indexK, Nat.lt_succ_of_le hIndexLe⟩ : Fin (μ + 1)) = kf u a
    · rw [← hlk]
      exact hCoeffPos
    · have h2 := hdom _ hlk
      simp only at h2
      have h1 : 0 < L * ‖maskedTaylorCoeff (c a) (P a) indexK (nearestPoint u)‖ * ‖u - nearestPoint u‖ ^ indexK := by positivity
      by_contra hT
      have : ‖maskedTaylorCoeff (c a) (P a) (kf u a) (nearestPoint u)‖ = 0 := le_antisymm (not_lt.1 hT) (norm_nonneg _)
      rw [this, zero_mul] at h2
      linarith
  have cF : RestrictsWithDiagonal c r η Flat (baseConst * powConst * 1) := by
    refine restricts_of_fiberwise c r η Flat (fun u => (nearestPoint u, kf u)) (zeroSet ×ˢ Finset.univ) _ 1
      (fun u _ => Finset.mem_product.2 ⟨hAtZeros u, Finset.mem_univ _⟩) ?_ zero_le_one ?_
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul]
      apply mul_le_mul hCardLeBound _ (by positivity) (by linarith)
      rw [hKc]
      push_cast
      exact pow_le_pow_right₀ (by linarith) hp
    rintro ⟨ζ, k⟩ _
    apply restricts_one_of_piece
    rcases Set.eq_empty_or_nonempty {u | u ∈ Flat ∧ (nearestPoint u, kf u) = (ζ, k)} with he | ⟨u1, hu1, hPairEq3⟩
    · right
      rw [he]
      exact Set.subsingleton_empty
    left
    simp only [Prod.mk.injEq] at hPairEq3
    let T : ∀ a, J a → ℂ := fun a => maskedTaylorCoeff (c a) (P a) (k a) ζ
    have hTPos : ∀ a, 0 < ‖T a‖ := by
      intro a
      have := (hFlatApprox u1 hu1 a).2
      rw [hPairEq3.1, hPairEq3.2] at this
      exact this
    refine ⟨fun _ => 0, fun a _ => ((‖T a‖ : ℂ))⁻¹ • T a, fun u _ => by simpa using hr.le,
      fun a => differentiableOn_const _, ?_, ?_, ?_⟩
    · intro a q _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hTPos a),
        inv_mul_cancel₀ (hTPos a).ne']
      norm_num
    · intro a
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hTPos a),
        inv_mul_cancel₀ (hTPos a).ne']
    · rintro u ⟨huF, huf⟩ a
      simp only [Prod.mk.injEq] at huf
      have hf := (hFlatApprox u huF a).1
      rw [huf.1, huf.2] at hf
      obtain ⟨hDistPos2, -⟩ := hFarPoints u huF.1 huF.2.1
      rw [huf.1] at hDistPos2
      have hw : (u - ζ) ^ (k a : ℕ) ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 hDistPos2)
      have hn : ((‖T a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hTPos a).ne'
      refine ⟨((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹, ?_⟩
      have e : ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • c a u - ((‖T a‖ : ℂ))⁻¹ • T a =
          ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • (c a u - (u - ζ) ^ (k a : ℕ) • T a) := by
        rw [smul_sub, smul_smul]
        congr 2
        field_simp
      rw [e, norm_smul, norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hTPos a)]
      have hpos : 0 < ‖u - ζ‖ ^ (k a : ℕ) * ‖T a‖ := mul_pos (pow_pos hDistPos2 _) (hTPos a)
      rw [inv_mul_le_iff₀ hpos]
      calc _ ≤ η * (‖T a‖ * ‖u - ζ‖ ^ (k a : ℕ)) := hf
        _ = _ := by ring
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  choose badCenter hApprox54 using fun (ζ : ℂ) (a : ι) =>
    exceptionalSetCover (Fin (μ + 1)) (coeffNorm ζ a) Nf L (fun i => norm_nonneg _) hNfInj (by linarith)
  obtain ⟨intervalSet, hI0, hIntervalCover⟩ := exists_floor_finset (Real.log 2) (Real.log (η * ρ / (4 * κ)))
    (Real.log (θ * ρ / 2)) hLogTwoPos
  choose intervals hCardLeB hCandidateMem using fun (ζ : ℂ) (x : ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) =>
    exists_floor_finset (Real.log 2) (badCenter ζ x.1 x.2 - Real.log L) (badCenter ζ x.1 x.2 + Real.log L) hLogTwoPos
  let integerCandidates : ℂ → Finset ℤ := fun ζ => intervalSet ∪ Finset.univ.biUnion (intervals ζ)
  have hCandidatesCard : ∀ ζ, ((integerCandidates ζ).card : ℝ) ≤ reductionConst * X := by
    intro ζ
    have hA := log_ratio_div_log_two_le θ κ ρ η hκ hθ hThresholdLe hρ hη hX
    have hB : ∀ x, ((intervals ζ x).card : ℝ) ≤ (8 * μ + 14) * X := fun x =>
      (hCardLeB ζ x).trans (log_window_count_le μ η L _ hη hOneLeL hL hX)
    have h := card_union_biUnion_le intervalSet (intervals ζ) (4 * X) ((8 * μ + 14) * X) (by linarith [hI0, hA]) hB
    have hcard : ((Fintype.card (ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) : ℕ) : ℝ) ≤
        (p : ℝ) * ((μ : ℝ) + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    have hFactorNonneg : 0 ≤ (8 * (μ : ℝ) + 14) * X := by positivity
    have hCardMul := mul_le_mul_of_nonneg_right hcard hFactorNonneg
    show ((intervalSet ∪ Finset.univ.biUnion (intervals ζ)).card : ℝ) ≤ reductionConst * X
    rw [hBc]
    nlinarith
  let keyMap : ℂ → ℂ × ℤ := fun u => (nearestPoint u, ⌊Real.log ‖u - nearestPoint u‖ / Real.log 2⌋)
  have cS : RestrictsWithDiagonal c r η Shell (baseConst * (reductionConst * X) * (100 / sig μ ^ 2 * rInvSq)) := by
    refine restricts_of_fiberwise c r η Shell keyMap (zeroSet.biUnion fun ζ => (integerCandidates ζ).image fun n => (ζ, n)) _ _ ?_ ?_
      (by positivity) ?_
    · rintro u ⟨hu, hDataZ, hnot⟩
      obtain ⟨hDistPos2, hBound76⟩ := hFarPoints u hu hDataZ
      refine Finset.mem_biUnion.2 ⟨nearestPoint u, hAtZeros u, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩
      by_cases hA : 4 * κ * ‖u - nearestPoint u‖ ≤ η * ρ
      · have hG : ¬ isGood u := fun hG => hnot ⟨hA, hG⟩
        simp only [isGood, not_forall] at hG
        obtain ⟨a, ha⟩ := hG
        obtain ⟨j, hj⟩ := hApprox54 (nearestPoint u) a _ ha
        rw [abs_lt] at hj
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(a, j), Finset.mem_univ _,
          hCandidateMem (nearestPoint u) (a, j) _ (by linarith) (by linarith)⟩)
      · replace hA := not_le.1 hA
        have hKappaPos : 0 < κ := by linarith
        refine Finset.mem_union_left _ (hIntervalCover _ ?_ ?_)
        · apply Real.log_le_log (by positivity)
          rw [div_le_iff₀ (by positivity)]
          linarith
        · exact Real.log_le_log hDistPos2 hBound76.le
    · have h1 : (zeroSet.biUnion fun ζ => (integerCandidates ζ).image fun n => (ζ, n)).card ≤
          ∑ ζ ∈ zeroSet, (integerCandidates ζ).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ζ _ => Finset.card_image_le)
      have h2 : ((zeroSet.biUnion fun ζ => (integerCandidates ζ).image fun n => (ζ, n)).card : ℝ) ≤
          ∑ ζ ∈ zeroSet, ((integerCandidates ζ).card : ℝ) := by exact_mod_cast h1
      refine h2.trans ((Finset.sum_le_sum fun ζ _ => hCandidatesCard ζ).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCardLeBound (by positivity)
    · rintro ⟨ζ, ν⟩ _
      refine restricts_on_annulus_piece c P μ κ ρ r η (Real.exp (ν * Real.log 2)) zeta7 ζ zeroSet nearestPoint _ hρ hθ hThresholdLeInv hr
        hRLe19 hη (Real.exp_pos _) hLocalEstimate5 hNotP hExistsAlpha hSetBound hLocalBound13 ?_
      rintro u ⟨⟨hu, hDataZ, -⟩, huf⟩
      simp only [keyMap, Prod.mk.injEq] at huf
      obtain ⟨hDistPos2, hBound76⟩ := hFarPoints u hu hDataZ
      have h1 := Int.floor_le (Real.log ‖u - nearestPoint u‖ / Real.log 2)
      have h2 := Int.lt_floor_add_one (Real.log ‖u - nearestPoint u‖ / Real.log 2)
      rw [huf.2] at h1 h2
      rw [huf.1] at h1 h2 hDistPos2 hBound76
      rw [le_div_iff₀ hLogTwoPos] at h1
      rw [div_lt_iff₀ hLogTwoPos] at h2
      refine ⟨hu, huf.1, ?_, ?_, hBound76⟩
      · calc Real.exp (ν * Real.log 2) ≤ Real.exp (Real.log ‖u - ζ‖) := Real.exp_le_exp.2 h1
          _ = ‖u - ζ‖ := Real.exp_log hDistPos2
      · calc ‖u - ζ‖ = Real.exp (Real.log ‖u - ζ‖) := (Real.exp_log hDistPos2).symm
          _ < Real.exp (ν * Real.log 2 + Real.log 2) := Real.exp_lt_exp.2 (by linarith)
          _ = 2 * Real.exp (ν * Real.log 2) := by
              rw [Real.exp_add, Real.exp_log (by norm_num)]
              ring
  have hCoverUnion := restricts_union c r η (restricts_union c r η hCover cF) cS
  refine restricts_mono c r η hCoverUnion hcov ?_
  have hOneLe : 1 ≤ rInvSq * X := by nlinarith
  have e1 : baseConst + baseConst * powConst * 1 + baseConst * (reductionConst * X) * (100 / sig μ ^ 2 * rInvSq) =
      baseConst * (1 + powConst) + baseConst * reductionConst * sigConst * (rInvSq * X) := by
    rw [hQNonneg]
    ring
  rw [e1]
  have h1 : baseConst * (1 + powConst) ≤ baseConst * (1 + powConst) * (rInvSq * X) :=
    le_mul_of_one_le_right (by positivity) hOneLe
  calc _ ≤ baseConst * (1 + powConst) * (rInvSq * X) + baseConst * reductionConst * sigConst * (rInvSq * X) := by linarith
    _ = baseConst * (1 + powConst + reductionConst * sigConst) * rInvSq * X := by ring

end ModularUnlikelyIntersections.A.DiskCovering

namespace ModularUnlikelyIntersections.A

open Metric ModularUnlikelyIntersections.A.DiskCovering

theorem local_restriction_count : ModularUnlikelyIntersections.A.LocalRestrictionCount := by
  intro μ κ m p
  by_cases hκ : 1 ≤ κ
  · exact restricts_on_ball_of_one_le_kappa μ κ m p hκ
  refine ⟨1, ?_⟩
  intro ι _ J _ c zeta7 ρ r η hp hm hρ hDichotomy6 hnz hr hRLe19 hη hEtaLe14
  have hX := one_le_log_inv_eta hη hEtaLe14
  have hR := sixteen_le_inv_sq hr hRLe19
  by_cases hθ : 0 < doubleLowerThreshold μ κ
  · have hι : IsEmpty ι := ⟨fun a => by
      obtain ⟨α, z, hz, hc⟩ := hnz a
      rcases hDichotomy6 a α with h | h
      · exact hc (h z hz)
      · exact hκ (h zeta7 (mem_ball_self (mul_pos hθ hρ))).1⟩
    have hBallCover : HasApproximateProjectiveChart c r η (ball zeta7 (doubleLowerThreshold μ κ * ρ / 2)) :=
      ⟨fun _ => 0, fun a => isEmptyElim a, fun u _ => by simpa using hr.le,
        fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a,
        fun u _ a => isEmptyElim a⟩
    refine restricts_mono c r η (restricts_one_of_piece c r η (Or.inl hBallCover)) le_rfl ?_
    nlinarith
  · have he : ball zeta7 (doubleLowerThreshold μ κ * ρ / 2) = ∅ := by
      rw [Metric.ball_eq_empty]
      have hThetaLe2 := not_lt.1 hθ
      nlinarith
    rw [he]
    refine restricts_mono c r η (restrictsWithDiagonal_empty c r η) le_rfl ?_
    exact mul_nonneg (by positivity) (by linarith)

end ModularUnlikelyIntersections.A
