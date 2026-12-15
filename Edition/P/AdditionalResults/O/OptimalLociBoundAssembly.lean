/- Reading edition
Chooses modular polynomials of degree at most 2N⁴, lifts them into n variables with
rational coefficients, controls weighted growth parameters, and assembles these
ingredients into an effective bound on optimal subvarieties.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.T.TowerExponentialGrowthLemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations

namespace OptimalLociAssembly

open EffectiveZilberPink ModularUnlikelyIntersections ModularFiniteness MvPolynomial

noncomputable section

attribute [local instance] Classical.propDecidable

theorem mem_of_forall_zeroLocus_eval_eq_zero {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) (F : MvPolynomial (Fin n) ℂ)
    (h : ∀ y ∈ ModularUnlikelyIntersections.complexZeroLocus q, aeval y F = 0) : F ∈ q := by
  have : F ∈ vanishingIdeal ℂ (zeroLocus ℂ q) := h
  rwa [vanishingIdeal_zeroLocus_eq_radical, hq.radical] at this

theorem zeroLocus_nonempty_of_isPrime {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) : ∃ y, y ∈ ModularUnlikelyIntersections.complexZeroLocus q := by
  by_contra h
  push Not at h
  exact hq.ne_top ((Ideal.eq_top_iff_one q).2 (mem_of_forall_zeroLocus_eval_eq_zero hq 1 fun y hy => absurd hy (h y)))

def frameRelationPoly (phi : ExistsFrobFrameOperator) (N : ℕ) : MvPolynomial (Fin 2) ℚ := if h : 1 ≤ N then (phi N h).choose else 0

theorem modularPoly_spec (phi : ExistsFrobFrameOperator) {N : ℕ} (h : 1 ≤ N) : (frameRelationPoly phi N).totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] (frameRelationPoly phi N) = 0 ↔ IsModularRelated N x y := by
  unfold frameRelationPoly; rw [dif_pos h]; exact (phi N h).choose_spec

theorem modularPoly_totalDegree_le (phi : ExistsFrobFrameOperator) (N : ℕ) : (frameRelationPoly phi N).totalDegree ≤ 2 * N ^ 4 := by
  by_cases h : 1 ≤ N
  · exact (modularPoly_spec phi h).1
  · unfold frameRelationPoly; rw [dif_neg h]; simp

def pairRelationPoly {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin n) ℂ :=
  map (algebraMap ℚ ℂ) (rename ![i, k] P)

theorem aeval_liftPair {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (y : Fin n → ℂ) :
    aeval y (pairRelationPoly i k P) = aeval ![y i, y k] P := by
  unfold pairRelationPoly
  rw [aeval_map_algebraMap, aeval_rename]
  have : y ∘ ![i, k] = ![y i, y k] := by
    funext j
    fin_cases j <;> rfl
  rw [this]

theorem liftPair_totalDegree_le {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) :
    (pairRelationPoly i k P).totalDegree ≤ P.totalDegree := by
  unfold pairRelationPoly
  refine le_trans (b := (rename ![i, k] P).totalDegree) ?_ (totalDegree_rename_le _ _)
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem liftPair_coeff_mem {n : ℕ} (K : IntermediateField ℚ ℂ) (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (m : Fin n →₀ ℕ) :
    (pairRelationPoly i k P).coeff m ∈ (K : Set ℂ) := by
  unfold pairRelationPoly
  rw [coeff_map]
  exact K.algebraMap_mem _

def gen {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ)) : MvPolynomial (Fin n) ℂ :=
  if h : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q' then h.choose
  else 0

theorem gen_spec_of_not_mem {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (h : gen K δ p q' ∉ q') : gen K δ p q' ∈ p ∧ (gen K δ p q').totalDegree ≤ δ ∧ ∀ m, (gen K δ p q').coeff m ∈ K := by
  unfold gen at h ⊢
  by_cases hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q'
  · rw [dif_pos hx]; exact hx.choose_spec.1
  · rw [dif_neg hx] at h; exact absurd q'.zero_mem h

theorem gen_spec_of_exists {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q') :
    gen K δ p q' ∈ p ∧ gen K δ p q' ∉ q' := by
  unfold gen; rw [dif_pos hx]; exact ⟨hx.choose_spec.1.1, hx.choose_spec.2⟩

def torusZeroLocus2 (ν : ℕ → ℕ) (A D n e : ℕ) : ℕ := 4 * A * D * ν (e ^ ex n ^ (n + 1))
def stageBound (ν : ℕ → ℕ) (A B D n e : ℕ) : ℕ := torusZeroLocus2 ν A D n e ^ (32 * ackermannBound2 B)

theorem ex_pow_ne_zero (n : ℕ) : ex n ^ (n + 1) ≠ 0 := by
  apply pow_ne_zero
  have : n + 8 ≤ ex n := by unfold ex; exact exponent_le_slotDegree 3 (n + 8)
  omega

theorem weightedScale_monotone {ν : ℕ → ℕ} (hν : Monotone ν) (A D n : ℕ) : Monotone (torusZeroLocus2 ν A D n) := fun a b hab => by
  unfold torusZeroLocus2; exact Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))

theorem le_weightedScale {ν : ℕ → ℕ} (hν : ∀ x, x ≤ ν x) {A D : ℕ} (hA : 1 ≤ A) (hD : 1 ≤ D) (n e : ℕ) :
    e ≤ torusZeroLocus2 ν A D n e := by
  unfold torusZeroLocus2
  have h1 : e ≤ e ^ ex n ^ (n + 1) := Nat.le_self_pow (ex_pow_ne_zero n) e
  have h2 : 1 ≤ 4 * A * D := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 by norm_num) hA) hD
    simpa using this
  calc e ≤ ν (e ^ ex n ^ (n + 1)) := h1.trans (hν _)
    _ = 1 * ν (e ^ ex n ^ (n + 1)) := (one_mul _).symm
    _ ≤ 4 * A * D * ν (e ^ ex n ^ (n + 1)) := Nat.mul_le_mul_right _ h2

theorem succ_sq_le_two_pow (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (n + 10) := by
  have key : ∀ n : ℕ, (n + 5) ^ 2 ≤ 2 ^ (n + 5) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, pow_succ 2 (n + 5)]
      have h1 : (n + 5 + 1) ^ 2 ≤ 2 * (n + 5) ^ 2 := by ring_nf; nlinarith [sq_nonneg n]
      omega
  calc (n + 1) ^ 2 ≤ (n + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ 2 ^ (n + 5) := key n
    _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem le_iterate_of_inflationary {g : ℕ → ℕ} (hg : ∀ x, x ≤ g x) (δ : ℕ) : ∀ j, δ ≤ g^[j] δ
  | 0 => le_rfl
  | j + 1 => by rw [Function.iterate_succ_apply']; exact (le_iterate_of_inflationary hg δ j).trans (hg _)

theorem hasBoundedThetaRelations_mono {n : ℕ} {K : Set ℂ} {e e' : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (h : HasBoundedThetaRelations K e q)
    (he : e ≤ e') : HasBoundedThetaRelations K e' q := by
  unfold HasBoundedThetaRelations at h ⊢
  intro S hS
  obtain ⟨G, hG, h0, hd, hGSpec, hc⟩ := h S hS
  exact ⟨G, hG, h0, hd.trans he, hGSpec, hc⟩

theorem hasBoundedCMDisc_mono {X Y : ℝ} {x : ℂ} (h : HasBoundedCMDisc X x) (hXY : X ≤ Y) : HasBoundedCMDisc Y x := by
  unfold HasBoundedCMDisc at h ⊢
  obtain ⟨τ, a, b, c, e1, e2, e3, eventually_chart_bound⟩ := h
  exact ⟨τ, a, b, c, e1, e2, e3, eventually_chart_bound.trans hXY⟩

end

end OptimalLociAssembly

open EffectiveZilberPink ModularUnlikelyIntersections ModularFiniteness MvPolynomial OptimalLociAssembly

attribute [local instance] Classical.propDecidable in
theorem effective_relations_assembly : PrimeFamilyBoundFromSeparators → ModularRelationFromDefectDrop → ExistsFrobFrameOperator → CMAndModularLevelBounds → EffectiveOptimalSubvarietyBound := by
  intro tree hOneLeIOne phi exists_endo_kill_complex_subspace A B ν n δ D K p hyp hFG hBase hDenAux hEstimate
  have hA : 1 ≤ A := hyp.one
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, hfd, hfr, -⟩ := hFG
    have := Module.finrank_pos (R := ModularUnlikelyIntersections.C.DescentData t) (M := K₀)
    omega
  have hk : 1 ≤ ackermannBound2 B := Nat.succ_le_of_lt (by unfold ackermannBound2; positivity)
  have hLeIterate : ∀ e, e ≤ torusZeroLocus2 ν A D n e := le_weightedScale hyp.le hA hD n
  have hMonotone : Monotone (torusZeroLocus2 ν A D n) := weightedScale_monotone hyp.mono A D n
  have hfm : Monotone (stageBound ν A B D n) := fun a b hab => Nat.pow_le_pow_left (hMonotone hab) _
  have hfl : ∀ x, x ≤ stageBound ν A B D n x := fun x =>
    (hLeIterate x).trans (Nat.le_self_pow (by omega) _)
  have hg : (fun e => stageBound ν A B D n e ^ 2 ^ (n + 5)) = iteratedBound3 ν A B D n := by
    funext e
    show (torusZeroLocus2 ν A D n e ^ (32 * ackermannBound2 B)) ^ 2 ^ (n + 5) = torusZeroLocus2 ν A D n e ^ (ackermannBound2 B * 2 ^ (n + 10))
    have hex : 32 * ackermannBound2 B * 2 ^ (n + 5) = ackermannBound2 B * 2 ^ (n + 10) := by
      rw [pow_add 2 n 10, pow_add 2 n 5]; ring
    rw [← pow_mul, hex]
  have hLeOutput : ∀ x, x ≤ iteratedBound3 ν A B D n x := fun x => by
    show x ≤ torusZeroLocus2 ν A D n x ^ (ackermannBound2 B * 2 ^ (n + 10))
    exact (hLeIterate x).trans (Nat.le_self_pow (Nat.mul_pos (by omega) (by positivity)).ne' _)
  have hsep : ∀ e q', δ ≤ e → q'.IsPrime → HasBoundedThetaRelations (K : Set ℂ) e q' →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ stageBound ν A B D n e ∧
        (∀ F ∈ Fs, On2 (K : Set ℂ) (stageBound ν A B D n e) Finset.univ F ∧ F ∉ q') ∧
          ∀ q ∈ {q | OptimalWithin2 sectionMassDefect p q}, q' < q → ∃ F ∈ Fs, F ∈ q := by
    intro e q' he hq' hdeg
    have hTwoLeIter : 2 ≤ torusZeroLocus2 ν A D n e := (hDenAux.trans he).trans (hLeIterate e)
    have hW : torusZeroLocus2 ν A D n e ≤ torusZeroLocus2 ν A D n e ^ (2 * ackermannBound2 B) := Nat.le_self_pow (by omega) _
    set V := torusZeroLocus2 ν A D n e with hVDef
    set W := V ^ (2 * ackermannBound2 B) with hW17
    have hX : modularRelationBound ν A B D n e = W := rfl
    have hfe : stageBound ν A B D n e = V ^ (32 * ackermannBound2 B) := rfl
    have hPowLe : W ^ 16 ≤ stageBound ν A B D n e := by
      rw [hfe, hW17, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hTwoLeW : 2 ≤ W := hTwoLeIter.trans hW
    let T : Finset (MvPolynomial (Fin n) ℂ) :=
      (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).image
        (fun x : Fin n × Fin n × ℕ => pairRelationPoly x.1 x.2.1 (frameRelationPoly phi x.2.2))
    refine ⟨(insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q'), ?_, ?_, ?_⟩
    ·
      have hn : n ≤ W := hBase.trans (he.trans ((hLeIterate e).trans hW))
      calc ((insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q')).card
          ≤ (insert (gen (K : Set ℂ) δ p q') T).card := Finset.card_filter_le _ _
        _ ≤ T.card + 1 := Finset.card_insert_le _ _
        _ ≤ n * (n * (W + 1)) + 1 := by
          have h : T.card ≤ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).card := Finset.card_image_le
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range] at h
          omega
        _ ≤ W * (W * (W + 1)) + 1 := by gcongr
        _ ≤ W ^ 16 := by
          have h3 : W * (W * (W + 1)) + 1 ≤ W ^ 4 := by
            have a1 : 2 * W ^ 3 ≤ W * W ^ 3 := Nat.mul_le_mul_right _ hTwoLeW
            have a2 : 2 * W ^ 2 ≤ W * W ^ 2 := Nat.mul_le_mul_right _ hTwoLeW
            have a3 : 2 * W ≤ W * W := Nat.mul_le_mul_right _ hTwoLeW
            have e1 : W * W ^ 3 = W ^ 4 := by ring
            have e2 : W * W ^ 2 = W ^ 3 := by ring
            have e3 : W * (W * (W + 1)) = W ^ 3 + W * W := by ring
            have eventually_chart_bound : W * W = W ^ 2 := by ring
            rw [e3]; rw [e1] at a1; rw [e2] at a2; rw [eventually_chart_bound] at a3 ⊢
            omega
          exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ ≤ stageBound ν A B D n e := hPowLe
    · intro F hF
      rw [Finset.mem_filter] at hF
      obtain ⟨hF, hnq⟩ := hF
      have hFNeZero : F ≠ 0 := fun h0 => hnq (h0 ▸ q'.zero_mem)
      rcases Finset.mem_insert.1 hF with rfl | hT
      · obtain ⟨-, hd, hc⟩ := gen_spec_of_not_mem (K : Set ℂ) δ p q' hnq
        refine ⟨⟨hFNeZero, hd.trans (he.trans (hfl e)), Finset.subset_univ _, hc⟩, hnq⟩
      · obtain ⟨⟨i, k', N⟩, hmem, rfl⟩ := Finset.mem_image.1 hT
        have hN : N ≤ W := by
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hmem
          omega
        refine ⟨⟨hFNeZero, ?_, Finset.subset_univ _, liftPair_coeff_mem K i k' _⟩, hnq⟩
        calc (pairRelationPoly i k' (frameRelationPoly phi N)).totalDegree ≤ 2 * N ^ 4 := (liftPair_totalDegree_le _ _ _).trans (modularPoly_totalDegree_le phi N)
          _ ≤ 2 * W ^ 4 := by gcongr
          _ ≤ W ^ 16 := by
            have h5 : 2 * W ^ 4 ≤ W ^ 5 := by
              rw [pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ hTwoLeW
            exact h5.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
          _ ≤ stageBound ν A B D n e := hPowLe
    · intro q hq hlt
      have hOptimal5 : OptimalWithin2 sectionMassDefect p q := hq
      unfold OptimalWithin2 at hOptimal5
      obtain ⟨hqp, hpq, hqLt⟩ := hOptimal5
      by_cases hpq' : p ≤ q'
      · have hd := hqLt q' hq' hpq' hlt
        obtain ⟨i, k', N, hN, hNMem, hnot⟩ :=
          hOneLeIOne A B ν n e D K q' q hyp hFG (hDenAux.trans he) hq' hqp hlt.le hdeg hd
        have hN1 : 1 ≤ N := by
          by_contra h0
          obtain ⟨y, hy⟩ := zeroLocus_nonempty_of_isPrime hqp
          obtain ⟨τ, τ', h1, -, -⟩ := hNMem y hy
          have h2 : (0 : ℝ) < (τ' : ℂ).im := τ'.2
          rw [h1, show N = 0 by omega] at h2
          simp at h2
        have hspec := (modularPoly_spec phi hN1).2
        refine ⟨pairRelationPoly i k' (frameRelationPoly phi N), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, k', N), ?_, rfl⟩), ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
            rw [← hX]; omega
          · intro hmem
            apply hnot
            intro y hy
            rw [← hspec, ← aeval_liftPair]
            exact hy _ hmem
        · exact mem_of_forall_zeroLocus_eval_eq_zero hqp _ fun y hy => by rw [aeval_liftPair, hspec]; exact hNMem y hy
      · have hx : ∃ F : MvPolynomial (Fin n) ℂ,
            (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (K : Set ℂ)) ∧ F ∉ q' := by
          by_contra hFNeZero
          push Not at hFNeZero
          apply hpq'
          unfold IsCutOutByThetaEquations at hEstimate
          rw [hEstimate]
          exact (Ideal.radical_mono (Ideal.span_le.2 fun F hF => hFNeZero F hF)).trans hq'.radical.le
        obtain ⟨hg1, hg2⟩ := gen_spec_of_exists (K : Set ℂ) δ p q' hx
        exact ⟨gen (K : Set ℂ) δ p q', Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hg2⟩, hpq hg1⟩
  obtain ⟨hfin, hcard, hdeg⟩ := tree n δ K (stageBound ν A B D n) {q | OptimalWithin2 sectionMassDefect p q} hBase hDenAux hfm hfl
    (fun q hq => by have hOptimal5 : OptimalWithin2 sectionMassDefect p q := hq; unfold OptimalWithin2 at hOptimal5; exact hOptimal5.1) hsep
  rw [hg] at hcard hdeg
  set u := (iteratedBound3 ν A B D n)^[n + 1] δ with hu
  have hDeltaLeU : δ ≤ u := le_iterate_of_inflationary hLeOutput δ (n + 1)
  have hu1 : 1 ≤ u := by omega
  have hω : (iteratedBound3 ν A B D n)^[n + 2] δ = iteratedBound3 ν A B D n u := Function.iterate_succ_apply' _ _ _
  have hOneLeIter : 1 ≤ torusZeroLocus2 ν A D n u := hu1.trans (hLeIterate u)
  have hOutputEq : iteratedBound3 ν A B D n u = torusZeroLocus2 ν A D n u ^ (ackermannBound2 B * 2 ^ (n + 10)) := rfl
  have hb1 : u ^ (n + 1) ^ 2 ≤ iteratedBound3 ν A B D n u := by
    rw [hOutputEq]
    calc u ^ (n + 1) ^ 2 ≤ torusZeroLocus2 ν A D n u ^ (n + 1) ^ 2 := Nat.pow_le_pow_left (hLeIterate u) _
      _ ≤ torusZeroLocus2 ν A D n u ^ (ackermannBound2 B * 2 ^ (n + 10)) := Nat.pow_le_pow_right hOneLeIter
          ((succ_sq_le_two_pow n).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hb2 : (2 * A * D * u) ^ ackermannBound2 B ≤ iteratedBound3 ν A B D n u := by
    rw [hOutputEq]
    have h1 : 2 * A * D * u ≤ torusZeroLocus2 ν A D n u := by
      unfold torusZeroLocus2
      have hu' : u ≤ ν (u ^ ex n ^ (n + 1)) := (Nat.le_self_pow (ex_pow_ne_zero n) u).trans (hyp.le _)
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hu'
    calc (2 * A * D * u) ^ ackermannBound2 B ≤ torusZeroLocus2 ν A D n u ^ ackermannBound2 B := Nat.pow_le_pow_left h1 _
      _ ≤ torusZeroLocus2 ν A D n u ^ (ackermannBound2 B * 2 ^ (n + 10)) := Nat.pow_le_pow_right hOneLeIter
          (Nat.le_mul_of_pos_right _ (by positivity))
  rw [hω]
  unfold FewOptimal2
  refine ⟨hfin, hcard.trans hb1, fun q hq => ?_⟩
  have hOptimal5 : OptimalWithin2 sectionMassDefect p q := hq
  have hqp : q.IsPrime := by unfold OptimalWithin2 at hOptimal5; exact hOptimal5.1
  have hqAux := hdeg q hOptimal5
  obtain ⟨hExpFactor, hCongr⟩ := exists_endo_kill_complex_subspace A B n u D K q hA hyp.abc hFG hu1 hqp hqAux
  exact ⟨hasBoundedThetaRelations_mono hqAux ((hLeOutput u)), fun i c hc hx => hasBoundedCMDisc_mono (hExpFactor i c hc hx) (by exact_mod_cast hb2),
    fun i k N h1 h2 => (hCongr i k N h1 h2).trans hb2⟩

end EffectiveModularRelations
