/- Reading edition
Reduces exponent vectors modulo binomial relations using a well-founded monomial order,
then lifts convergent series to extra multiplier variables with controlled weights,
proving bounded specialization lifts.
-/

import Mathlib
import P.AdditionalResults.W.WeightedConvergentPowerSeriesToolkit

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.B.ExponentReduction

open scoped NNReal ENNReal

noncomputable section

def indexWeight {Index12 : Type} [Fintype Index12] (f : Index12 →₀ ℕ) : ℕ := ∑ j, f j

theorem index_weight_add2 {Index12 : Type} [Fintype Index12] (f g : Index12 →₀ ℕ) : indexWeight (f + g) = indexWeight f + indexWeight g := by
  simp [indexWeight, Finset.sum_add_distrib]

def linComb {Index12 : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → Index12 →₀ ℕ) : Index12 →₀ ℕ := ∑ i, χ i • b i

theorem linComb_zero {Index12 : Type} {r : ℕ} (b : Fin r → Index12 →₀ ℕ) : linComb 0 b = 0 := by
  simp [linComb]

theorem linComb_add_single {Index12 : Type} {r : ℕ} (χ : Fin r → ℕ) (b : Fin r → Index12 →₀ ℕ) (i : Fin r) :
    linComb (χ + Pi.single i 1) b = linComb χ b + b i := by
  simp only [linComb, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

def multiPow {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) : ℂ := ∏ i, lam i ^ χ i

theorem multiPow_zero {r : ℕ} (lam : Fin r → ℂ) : multiPow lam 0 = 1 := by
  simp [multiPow]

theorem multiPow_add_single {r : ℕ} (lam : Fin r → ℂ) (χ : Fin r → ℕ) (i : Fin r) :
    multiPow lam (χ + Pi.single i 1) = multiPow lam χ * lam i := by
  simp only [multiPow, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]
  simp

theorem monomial_value_add2 {σ : Type} [Fintype σ] (x : σ → ℂ) (a b : σ →₀ ℕ) :
    ModularFiniteness.B.monomialValue5 x (a + b) = ModularFiniteness.B.monomialValue5 x a * ModularFiniteness.B.monomialValue5 x b := by
  simp [ModularFiniteness.B.monomialValue5, pow_add, Finset.prod_mul_distrib]

theorem ackermannBound_add {Index12 : Type} {ℓ : ℕ} (κ : Index12 → Fin ℓ → ℚ) (a b : Index12 →₀ ℕ) :
    ModularFiniteness.F.ackermannBound2 κ (a + b) = ModularFiniteness.F.ackermannBound2 κ a + ModularFiniteness.F.ackermannBound2 κ b := by
  unfold ModularFiniteness.F.ackermannBound2
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ m n => by simp [add_smul])

theorem wellFounded_of_monomial_order {Index12 : Type} [Finite Index12] (lt : (Index12 →₀ ℕ) → (Index12 →₀ ℕ) → Prop)
    [IsStrictTotalOrder (Index12 →₀ ℕ) lt] (hLtAddRight : ∀ a b c, lt a b → lt (a + c) (b + c))
    (h0 : ∀ b, b ≠ 0 → lt 0 b) : WellFounded lt := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  have hdesc : ∀ m k, lt (f (m + k + 1)) (f m) := by
    intro m k
    induction k with
    | zero => simpa using hf m
    | succ k ih => exact _root_.trans (hf (m + k + 1)) ih
  obtain ⟨m, n, hmn, hle⟩ := (wellQuasiOrdered_le (α := Index12 →₀ ℕ)) f
  obtain ⟨d, hd⟩ := exists_add_of_le hle
  have hlt : lt (f n) (f m) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hmn
    rw [hk]
    exact hdesc m k
  by_cases hdZero : d = 0
  · rw [hdZero, add_zero] at hd
    rw [hd] at hlt
    exact irrefl _ hlt
  · have h1 := hLtAddRight 0 d (f m) (h0 d hdZero)
    rw [zero_add, add_comm, ← hd] at h1
    exact irrefl _ (_root_.trans h1 hlt)

theorem exists_finite_coinitial_subset {Index12 : Type} [Finite Index12] (E : Set (Index12 →₀ ℕ)) :
    ∃ G : Finset (Index12 →₀ ℕ), (∀ g ∈ G, g ∈ E) ∧ ∀ b ∈ E, ∃ g ∈ G, g ≤ b := by
  classical
  have hfin : {m | Minimal (· ∈ E) m}.Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain
      (fun a ha b hb hab hle => hab (le_antisymm hle (hb.2 ha.1 hle)))
  refine ⟨hfin.toFinset, fun g hg => ((hfin.mem_toFinset).1 hg).1, fun b hb => ?_⟩
  obtain ⟨g, hgb, hg⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ E) b hb
  exact ⟨g, (hfin.mem_toFinset).2 hg, hgb⟩

theorem exists_reduced_exponent {Index12 : Type} [Fintype Index12] {r : ℕ} (lt : (Index12 →₀ ℕ) → (Index12 →₀ ℕ) → Prop)
    (hwf : WellFounded lt) (hLtAddRight : ∀ a b c, lt a b → lt (a + c) (b + c))
    (E : Set (Index12 →₀ ℕ)) (bs bs' : Fin r → Index12 →₀ ℕ) (hgen : ∀ b ∈ E, ∃ i, bs i ≤ b)
    (hlt : ∀ i, lt (bs' i) (bs i)) (b : Index12 →₀ ℕ) :
    ∃ (χ : Fin r → ℕ) (reducedExp : Index12 →₀ ℕ), reducedExp ∉ E ∧ b + linComb χ bs' = reducedExp + linComb χ bs ∧
      indexWeight b ≤ indexWeight reducedExp + (∑ i, indexWeight (bs i)) * ∑ i, χ i ∧
      ∀ (ν : Index12 → ℂ) (lam : Fin r → ℂ), (∀ i, ModularFiniteness.B.monomialValue5 ν (bs i) = lam i * ModularFiniteness.B.monomialValue5 ν (bs' i)) →
        ModularFiniteness.B.monomialValue5 ν b = multiPow lam χ * ModularFiniteness.B.monomialValue5 ν reducedExp := by
  induction b using hwf.induction with
  | _ b ih =>
  by_cases hb : b ∈ E
  · obtain ⟨i, hi⟩ := hgen b hb
    obtain ⟨δ, hδ⟩ := exists_add_of_le hi
    have hc : lt (bs' i + δ) b := by
      rw [hδ]
      exact hLtAddRight _ _ δ (hlt i)
    obtain ⟨χ, reducedExp, hNonneg6, hShiftEq13, hDegBound22, hEvalEq50⟩ := ih (bs' i + δ) hc
    refine ⟨χ + (Pi.single i 1 : Fin r → ℕ), reducedExp, hNonneg6, ?_, ?_, ?_⟩
    · rw [linComb_add_single, linComb_add_single, hδ]
      calc bs i + δ + (linComb χ bs' + bs' i) = (bs' i + δ + linComb χ bs') + bs i := by abel
        _ = (reducedExp + linComb χ bs) + bs i := by rw [hShiftEq13]
        _ = reducedExp + (linComb χ bs + bs i) := by abel
    · have e1 : indexWeight b = indexWeight (bs i) + indexWeight δ := by rw [hδ]; exact index_weight_add2 _ _
      have e2 : indexWeight (bs' i + δ) = indexWeight (bs' i) + indexWeight δ := index_weight_add2 _ _
      have hWeightLeSum : indexWeight (bs i) ≤ ∑ k, indexWeight (bs k) :=
        Finset.single_le_sum (f := fun k => indexWeight (bs k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hSumUpdate : ∑ k, (χ + (Pi.single i 1 : Fin r → ℕ)) k = ∑ k, χ k + 1 := by
        simp [Finset.sum_add_distrib]
      rw [hSumUpdate, mul_add, mul_one]
      generalize (∑ k, indexWeight (bs k)) * ∑ k, χ k = t at *
      generalize ∑ k, indexWeight (bs k) = C at *
      omega
    · intro ν lam hrel
      rw [multiPow_add_single, hδ, monomial_value_add2, hrel i, mul_assoc, ← monomial_value_add2, hEvalEq50 ν lam hrel]
      ring
  · refine ⟨0, b, hb, by simp [linComb_zero], by simp, fun ν lam _ => by simp [multiPow_zero]⟩

def rightExponent2 {Y Index12 : Type} [Finite Index12] (γ : Y ⊕ Index12 →₀ ℕ) : Index12 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => γ (Sum.inr j))

def liftExponent2 {Y Index12 : Type} [Finite Y] [Finite Index12] {r : ℕ} (ratIndicator : (Index12 →₀ ℕ) → Fin r → ℕ)
    (proj5 : (Index12 →₀ ℕ) → Index12 →₀ ℕ) (γ : Y ⊕ Index12 →₀ ℕ) : Y ⊕ (Fin r ⊕ Index12) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (fun y => γ (Sum.inl y)) (Sum.elim (ratIndicator (rightExponent2 γ)) (fun j => proj5 (rightExponent2 γ) j)))

def transportSeries {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ) : MvPowerSeries τ ℂ :=
  Function.extend e (fun γ => MvPowerSeries.coeff γ Φ) 0

theorem coeff_transportSeries_apply {σ τ : Type} {e : (σ →₀ ℕ) → (τ →₀ ℕ)} (he : Function.Injective e)
    (Φ : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff (e γ) (transportSeries e Φ) = MvPowerSeries.coeff γ Φ := by
  rw [MvPowerSeries.coeff_apply]
  exact he.extend_apply _ _ _

theorem coeff_transportSeries_off_range {σ τ : Type} (e : (σ →₀ ℕ) → (τ →₀ ℕ)) (Φ : MvPowerSeries σ ℂ)
    (γ' : τ →₀ ℕ) (h : ¬ ∃ γ, e γ = γ') : MvPowerSeries.coeff γ' (transportSeries e Φ) = 0 := by
  rw [MvPowerSeries.coeff_apply]
  unfold transportSeries
  rw [Function.extend_apply' _ _ _ h]
  rfl

theorem lastExponent_liftExponent {Y Index12 : Type} [Finite Y] [Finite Index12] {r : ℕ} (ratIndicator : (Index12 →₀ ℕ) → Fin r → ℕ)
    (proj5 : (Index12 →₀ ℕ) → Index12 →₀ ℕ) (γ : Y ⊕ Index12 →₀ ℕ) :
    ModularFiniteness.B.lastExponent (liftExponent2 ratIndicator proj5 γ) = proj5 (rightExponent2 γ) := by
  ext j
  simp only [ModularFiniteness.B.lastExponent, Finsupp.snd_sumFinsuppEquivProdFinsupp]
  rfl


theorem liftExponent_injective2 {Y Index12 : Type} [Fintype Y] [Fintype Index12] {r : ℕ} (ratIndicator : (Index12 →₀ ℕ) → Fin r → ℕ)
    (proj5 : (Index12 →₀ ℕ) → Index12 →₀ ℕ) (bs bs' : Fin r → Index12 →₀ ℕ)
    (hShiftEq13 : ∀ b, b + linComb (ratIndicator b) bs' = proj5 b + linComb (ratIndicator b) bs) :
    Function.Injective (liftExponent2 (Y := Y) ratIndicator proj5) := by
  intro gammaFun invGamma h
  have hY : ∀ y, gammaFun (Sum.inl y) = invGamma (Sum.inl y) := fun y => DFunLike.congr_fun h (Sum.inl y)
  have hImageEq : ratIndicator (rightExponent2 gammaFun) = ratIndicator (rightExponent2 invGamma) :=
    funext fun i => DFunLike.congr_fun h (Sum.inr (Sum.inl i))
  have hNonneg6 : proj5 (rightExponent2 gammaFun) = proj5 (rightExponent2 invGamma) :=
    Finsupp.ext fun j => DFunLike.congr_fun h (Sum.inr (Sum.inr j))
  have hMapEq : rightExponent2 gammaFun = rightExponent2 invGamma := by
    have h1 := hShiftEq13 (rightExponent2 gammaFun)
    have h2 := hShiftEq13 (rightExponent2 invGamma)
    rw [hImageEq, hNonneg6, ← h2] at h1
    exact add_right_cancel h1
  ext k
  rcases k with y | j
  · exact hY y
  · exact DFunLike.congr_fun hMapEq j

theorem wt_eq_coe_prod {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) :
    ModularFiniteness.B.wt ρ α = ((∏ i, ρ i ^ α i : ℝ≥0) : ℝ≥0∞) := by
  simp [ModularFiniteness.B.wt]

theorem weight_reindexed_le {Y Index12 : Type} [Fintype Y] [Fintype Index12] {r : ℕ} (ratIndicator : (Index12 →₀ ℕ) → Fin r → ℕ)
    (proj5 : (Index12 →₀ ℕ) → Index12 →₀ ℕ) (C : ℕ)
    (hDegBound22 : ∀ b, indexWeight b ≤ indexWeight (proj5 b) + C * ∑ i, ratIndicator b i)
    (weights15 : Y ⊕ Index12 → ℝ≥0) (s : ℝ≥0) (hs1 : s ≤ 1) (hs : ∀ k, s ≤ weights15 k) (γ : Y ⊕ Index12 →₀ ℕ) :
    ModularFiniteness.B.wt (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : Index12 => s)))
      (liftExponent2 ratIndicator proj5 γ) ≤ ModularFiniteness.B.wt weights15 γ := by
  rw [wt_eq_coe_prod, wt_eq_coe_prod, ENNReal.coe_le_coe]
  have hd := hDegBound22 (rightExponent2 γ)
  have e1 : (∏ k, (Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin r => s ^ C) (fun _ : Index12 => s)) k)
      ^ (liftExponent2 ratIndicator proj5 γ k)) =
      s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, ratIndicator (rightExponent2 γ) i + indexWeight (proj5 (rightExponent2 γ)))) := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      pow_add, pow_add, pow_mul]
    rfl
  have e2 : (∏ k, s ^ γ k) = s ^ (∑ a, γ (Sum.inl a) + indexWeight (rightExponent2 γ)) := by
    rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_sum_type]
    rfl
  rw [e1]
  calc s ^ (∑ a, γ (Sum.inl a) + (C * ∑ i, ratIndicator (rightExponent2 γ) i + indexWeight (proj5 (rightExponent2 γ))))
      ≤ s ^ (∑ a, γ (Sum.inl a) + indexWeight (rightExponent2 γ)) :=
        pow_le_pow_of_le_one (zero_le) hs1 (by omega)
    _ = ∏ k, s ^ γ k := e2.symm
    _ ≤ ∏ k, weights15 k ^ γ k :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le) (fun k _ => pow_le_pow_left₀ (zero_le) (hs k) _)

theorem monomialEval_liftExponent {Y Index12 : Type} [Fintype Y] [Fintype Index12] {r : ℕ} (ratIndicator : (Index12 →₀ ℕ) → Fin r → ℕ)
    (proj5 : (Index12 →₀ ℕ) → Index12 →₀ ℕ) (y : Y → ℂ) (lam : Fin r → ℂ) (ν : Index12 → ℂ) (γ : Y ⊕ Index12 →₀ ℕ)
    (hm : ModularFiniteness.B.monomialValue5 ν (rightExponent2 γ) = multiPow lam (ratIndicator (rightExponent2 γ)) * ModularFiniteness.B.monomialValue5 ν (proj5 (rightExponent2 γ))) :
    ModularFiniteness.B.monomialValue5 (Sum.elim y (Sum.elim lam ν)) (liftExponent2 ratIndicator proj5 γ) = ModularFiniteness.B.monomialValue5 (Sum.elim y ν) γ := by
  have h1 : ModularFiniteness.B.monomialValue5 (Sum.elim y ν) γ = (∏ a, y a ^ γ (Sum.inl a)) * ModularFiniteness.B.monomialValue5 ν (rightExponent2 γ) := by
    simp only [ModularFiniteness.B.monomialValue5, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]; rfl
  have h2 : ModularFiniteness.B.monomialValue5 (Sum.elim y (Sum.elim lam ν)) (liftExponent2 ratIndicator proj5 γ) =
      (∏ a, y a ^ γ (Sum.inl a)) * (multiPow lam (ratIndicator (rightExponent2 γ)) * ModularFiniteness.B.monomialValue5 ν (proj5 (rightExponent2 γ))) := by
    simp only [ModularFiniteness.B.monomialValue5, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, multiPow]; rfl
  rw [h1, h2, hm]

theorem prod_min_one_le {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ≥0) (k : ι) :
    ∏ i, min 1 (ρ i) ≤ ρ k := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hp : ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _)
  calc min 1 (ρ k) * ∏ x ∈ Finset.univ.erase k, min 1 (ρ x) ≤ min 1 (ρ k) * 1 := by gcongr
    _ ≤ ρ k := by rw [mul_one]; exact min_le_right _ _

end

end ModularFiniteness.B.ExponentReduction

namespace ModularFiniteness.B

open scoped NNReal ENNReal

theorem bounded_specialization_lifts2 : ModularFiniteness.B.MonomialReductionPrinciple := by
  intro Y Index12 _ _ ℓ lt hlt hLtAddRight h0 κ
  have := hlt
  classical
  have hwf := ExponentReduction.wellFounded_of_monomial_order lt hLtAddRight h0
  let E : Set (Index12 →₀ ℕ) := {b | ∃ b', lt b' b ∧ ModularFiniteness.F.ackermannBound2 κ b' = ModularFiniteness.F.ackermannBound2 κ b}
  obtain ⟨G, hGE, hG⟩ := ExponentReduction.exists_finite_coinitial_subset E
  let bs : Fin G.card → Index12 →₀ ℕ := fun i => (G.equivFin.symm i : Index12 →₀ ℕ)
  have hExistsLt : ∀ i, ∃ b', lt b' (bs i) ∧ ModularFiniteness.F.ackermannBound2 κ b' = ModularFiniteness.F.ackermannBound2 κ (bs i) :=
    fun i => hGE _ (G.equivFin.symm i).2
  choose bs' hBsAux using hExistsLt
  have hgen : ∀ b ∈ E, ∃ i, bs i ≤ b := by
    intro b hb
    obtain ⟨g, hg, hgb⟩ := hG b hb
    exact ⟨G.equivFin ⟨g, hg⟩, by simpa [bs] using hgb⟩
  have hdist : ∀ b1 b2, b1 ∉ E → b2 ∉ E → ModularFiniteness.F.ackermannBound2 κ b1 = ModularFiniteness.F.ackermannBound2 κ b2 → b1 = b2 := by
    intro b1 b2 h1 h2 hk
    refine Std.Trichotomous.trichotomous (r := lt) b1 b2 ?_ ?_
    · intro h
      apply h2
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨b1, h, hk⟩
    · intro h
      apply h1
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨b2, h, hk.symm⟩
  refine ⟨G.card, bs, bs', fun i => ⟨(hBsAux i).1, (hBsAux i).2.symm⟩, ?_⟩
  intro Φ hΦ
  choose ratIndicator proj5 hMem24 hShiftEq13 hDegBound22 hEvalEq50 using
    ExponentReduction.exists_reduced_exponent lt hwf hLtAddRight E bs bs' hgen (fun i => (hBsAux i).1)
  have he : Function.Injective (ExponentReduction.liftExponent2 (Y := Y) ratIndicator proj5) := ExponentReduction.liftExponent_injective2 ratIndicator proj5 bs bs' hShiftEq13
  have hr : ∀ exponent23, MvPowerSeries.coeff exponent23 (ExponentReduction.transportSeries (ExponentReduction.liftExponent2 (Y := Y) ratIndicator proj5) Φ) ≠ 0 →
      ∃ a, ExponentReduction.liftExponent2 (Y := Y) ratIndicator proj5 a = exponent23 := by
    intro exponent23 h
    by_contra hn
    exact h (ExponentReduction.coeff_transportSeries_off_range _ Φ exponent23 hn)
  refine ⟨ExponentReduction.transportSeries (ExponentReduction.liftExponent2 (Y := Y) ratIndicator proj5) Φ, ?_, ?_, ?_⟩
  · rw [ModularFiniteness.B.convergentSeries, Set.mem_ofPred_eq] at hΦ ⊢
    obtain ⟨weights15, hpos, hfin⟩ := hΦ
    obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ≥0, 0 < s ∧ s ≤ 1 ∧ ∀ k, s ≤ weights15 k :=
      ⟨_, Finset.prod_pos (fun k _ => lt_min one_pos (hpos k)),
        Finset.prod_le_one₀ (fun _ _ => zero_le) (fun _ _ => min_le_left _ _),
        ExponentReduction.prod_min_one_le weights15⟩
    refine ⟨Sum.elim (fun _ : Y => s) (Sum.elim (fun _ : Fin G.card => s ^ (∑ i, ExponentReduction.indexWeight (bs i)))
      (fun _ : Index12 => s)), ?_, ?_⟩
    · intro k
      rcases k with y | i | j
      · exact hs0
      · exact pow_pos hs0 _
      · exact hs0
    · refine lt_of_le_of_lt ?_ hfin
      unfold ModularFiniteness.B.weightedNorm2
      rw [← he.tsum_eq]
      · refine ENNReal.tsum_le_tsum fun γ => ?_
        rw [ExponentReduction.coeff_transportSeries_apply he]
        have hw := ExponentReduction.weight_reindexed_le ratIndicator proj5 _ hDegBound22 weights15 s hs1 hs γ
        gcongr
      · intro γ' hγ'
        by_contra hn
        apply hγ'
        simp [ExponentReduction.coeff_transportSeries_off_range _ Φ γ' hn]
  · intro γ γ' h1 h2 hk
    obtain ⟨a, rfl⟩ := hr γ h1
    obtain ⟨a', rfl⟩ := hr γ' h2
    rw [ExponentReduction.lastExponent_liftExponent, ExponentReduction.lastExponent_liftExponent] at hk ⊢
    exact hdist _ _ (hMem24 _) (hMem24 _) hk
  · refine ⟨1, one_pos, le_rfl, 0, ?_⟩
    intro y lam ν _ _ _ hrel
    unfold ModularFiniteness.B.ev ModularFiniteness.B.evalPowerSeries
    rw [← he.tsum_eq]
    · refine tsum_congr fun γ => ?_
      rw [ExponentReduction.coeff_transportSeries_apply he, ExponentReduction.monomialEval_liftExponent ratIndicator proj5 y lam ν γ (hEvalEq50 _ ν lam hrel)]
    · intro γ' hγ'
      by_contra hn
      apply hγ'
      simp [ExponentReduction.coeff_transportSeries_off_range _ Φ γ' hn]

end ModularFiniteness.B
