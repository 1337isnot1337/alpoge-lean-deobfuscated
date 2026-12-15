/- Reading edition
Gives a triangle inequality for reduction mismatches and shows box sums over flat subcones
are invariant under injective reindexing and dropping zero terms, plus a numerical scale
ratio bound below four fifths.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2)

theorem reduction_mismatch_triangle {m : ℕ} (E : SampleDomain → ZMod m) (V V' : SampleDomain → ℤ) :
    prob (fun ω => E ω ≠ project2 m V' ω) ≤ prob (fun ω => E ω ≠ project2 m V ω) + prob (fun ω => V ω ≠ V' ω) := by
  unfold prob
  calc pairConsistencyIndicator.real {ω | E ω ≠ project2 m V' ω} ≤ pairConsistencyIndicator.real ({ω | E ω ≠ project2 m V ω} ∪ {ω | V ω ≠ V' ω}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro ω hω
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc hω
        apply hω
        rw [hc.1]
        simp [project2, hc.2]
    _ ≤ pairConsistencyIndicator.real {ω | E ω ≠ project2 m V ω} + pairConsistencyIndicator.real {ω | V ω ≠ V' ω} := measureReal_union_le _ _

theorem nondegenerate_apply_of_nondegenerate2 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → SampleDomain → ZMod m}
    (hE : Uniform2 fun ω α => E α ω) (α : σ) : Uniform2 (E α) := by
  have hb : isBalancedMap fun t : σ → ZMod m => t α := by
    intro c
    have key : ∀ c' : ZMod m, Nat.card {t : σ → ZMod m // t α = c'} = Nat.card {t : σ → ZMod m // t α = c} := by
      intro c'
      apply Nat.card_congr
      exact { toFun := fun t => ⟨t.1 + Pi.single α (c - c'), by simp [t.2]⟩
              invFun := fun t => ⟨t.1 - Pi.single α (c - c'), by simp [t.2]⟩
              left_inv := fun t => by ext; simp
              right_inv := fun t => by ext; simp }
    have hsum : ∑ c' : ZMod m, Nat.card {t : σ → ZMod m // t α = c'} = Fintype.card (σ → ZMod m) := by
      simp only [Nat.card_eq_fintype_card]
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun t : σ → ZMod m => t α)
    rw [Finset.sum_congr rfl fun c' _ => key c', Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    rw [← hsum, mul_comm]
  simpa [Function.comp_def] using hE.comp hb

theorem Setup2.firstMoment_boxSum_eq_zero (w : Setup2) {ι : Type} (s : Finset ι) (u : ι → w.A.M.F)
    (h : ∀ i ∈ s, (u i).mean2 = 0) : (coneSum s u).mean2 = 0 := by
  unfold coneSum
  have h' : ∀ i ∈ s.toList, (u i).mean2 = 0 := fun i hi => h i (Finset.mem_toList.mp hi)
  generalize s.toList = l at h'
  induction l with
  | nil => exact Filtration2.first_moment_eq_zero2
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [Filtration2.degree_box, h' i (by simp), ih fun j hj => h' j (by simp [hj]), add_zero]

theorem finset_box_sum_zero3 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} (s : Finset ι) :
    coneSum s (fun _ => (0 : X)) = 0 := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, ih, box_zero]

theorem Core.shift_increment_finset_box_sum {K : Type} [Field K] {W : EquivariantModel K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.shiftIncrement (coneSum s u) = coneSum s fun i => c.shiftIncrement (u i) := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => exact c.shift_increment_zero2
  | cons i l ih => simp only [List.map_cons, List.foldr_cons, c.shift_increment_box, ih]

theorem mutually_indep_of_nondegenerate3 {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {E : σ → SampleDomain → ZMod m}
    (hE : Uniform2 fun ω α => E α ω) : mutuallyIndep E := by
  refine ⟨fun α => (nondegenerate_apply_of_nondegenerate2 hE α).1, fun c => ?_⟩
  have h1 : prob (fun ω => ∀ α, E α ω = c α) = 1 / Fintype.card (σ → ZMod m) := by
    rw [← hE.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  rw [h1, Finset.prod_congr rfl fun α _ => (nondegenerate_apply_of_nondegenerate2 hE α).2 (c α), Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, one_div_pow]
  push_cast
  rfl

theorem boxSum_comp_injective {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ ι : Type} [DecidableEq σ]
    [DecidableEq ι] {K : Set X} (hK : FlatSubcone K) (u : σ → X) (hu : ∀ α, u α ∈ K) (e : ι → σ) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) → coneSum s (fun i => u (e i)) = coneSum (s.image e) u := by
  have hF : ∀ t : Finset σ, MixedLift.HasCommonFlatCone t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  have hF' : ∀ t : Finset ι, MixedLift.HasCommonFlatCone t (fun i => u (e i)) := fun t => ⟨K, hK, fun i _ => hu _⟩
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp [MixedLift.finsetBoxSum_empty]
  | insert a s ha ih =>
    intro he
    have hInjOnS : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj => he i (by simp [hi]) j (by simp [hj])
    have hEaNotMemImage : e a ∉ s.image e := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro j hj hEjEqEa
      exact ha ((he j (by simp [hj]) a (by simp) hEjEqEa) ▸ hj)
    rw [(hF' _).insert2 ha, Finset.image_insert, (hF _).insert2 hEaNotMemImage, ih hInjOnS]

theorem boxSum_eq_of_extra_zero {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} [DecidableEq σ]
    {K : Set X} (hK : FlatSubcone K) (u : σ → X) (hu : ∀ α, u α ∈ K) :
    ∀ (n : ℕ) (t t' : Finset σ), (t \ t').card = n → t' ⊆ t → (∀ i ∈ t, i ∉ t' → u i = 0) →
      coneSum t u = coneSum t' u := by
  have hF : ∀ t : Finset σ, MixedLift.HasCommonFlatCone t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  intro n
  induction n with
  | zero =>
    intro t t' hc hs _
    have h0 : t \ t' = ∅ := Finset.card_eq_zero.mp hc
    have : t = t' := by
      apply le_antisymm _ hs
      intro i hi
      by_contra h
      have : i ∈ t \ t' := Finset.mem_sdiff.mpr ⟨hi, h⟩
      simp [h0] at this
    rw [this]
  | succ n ih =>
    intro t t' hc hs h0
    obtain ⟨a, ha⟩ : (t \ t').Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at ha
    rw [(hF t).erase ha.1, h0 a ha.1 ha.2, zero_box]
    apply ih
    · rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)]
      omega
    · intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => ha.2 (h ▸ hi), hs hi⟩
    · intro i hi hi'
      exact h0 i (Finset.mem_of_mem_erase hi) hi'

theorem Setup2.boxSum_cone_reindex_eq_univ {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} [DecidableEq ι]
    (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, IsDecreasingProfile n (a α))
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun ω α => E α ω) (s : Finset ι) (e : ι → σ)
    (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) :
    coneSum s (fun i => w.cone2 P n (a (e i)) (E (e i))) = coneSum Finset.univ fun α => w.cone2 P n (a α) (E α) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [Setup2.cone2, dif_pos h7]
    rw [← Core.shift_increment_finset_box_sum, ← Core.shift_increment_finset_box_sum]
    congr 1
    have hEAux := nondegenerate_apply_of_nondegenerate2 hE
    obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep (mutually_indep_of_nondegenerate3 hE) (x := fun α => layeredDigitSum (w.sys P h7) n (a α) (E α))
      fun α => ⟨(ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.sys P h7) (ha α)).outputNode _ (hEAux α),
        (ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.sys P h7) (ha α)).eqv.perm_apply_eq_of_fixes_torsion (hEAux α)⟩
    rw [boxSum_comp_injective hK _ hmem e s he]
    symm
    apply boxSum_eq_of_extra_zero hK _ hmem _ _ _ rfl (Finset.subset_univ _)
    intro α _ hα
    have hα' : ∀ i ∈ s, e i ≠ α := fun i hi h => hα (Finset.mem_image.mpr ⟨i, hi, h⟩)
    show layeredDigitSum (w.sys P h7) n (a α) (E α) = 0
    rw [ha0 α hα']
    exact ZeroEstimates.Cone.layered_digit_sum_zero (w.sys P h7) (hEAux α)
  · simp only [Setup2.cone2, dif_neg h7]
    rw [finset_box_sum_zero3, finset_box_sum_zero3]

theorem scale_ratio_lt_four_fifths (sc : InfiniteDepthScaling) :
    (sc.G + sc.G + 2000 * (sc.G + sc.e / 2) * (2 * (sc.G + sc.e / 2) / (sc.e / 4))) /
        (18 * sc.e ^ 2 / (sc.G + sc.e / 2) * sc.ω.Λ) < 4 / 5 := by
  have hT := sc.hundred_le_T
  have hScaleProperty := sc.threshold_le_half
  have he := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.power_bound.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hΛ := sc.card_le2
  set G := sc.G
  set e := sc.e
  set Λ := sc.ω.Λ
  have hG : 100 ≤ G := hT.trans hScaleProperty
  have hS : 0 < G + e / 2 := by linarith
  have hS2 : G + e / 2 ≤ 2 * G := by linarith
  have hGTwentiethLeECubeLambda : G ^ 20 ≤ e ^ 3 * Λ := by
    have h1 : G ^ 20 = e ^ 20 * (G / e) ^ 20 := by field_simp
    have h2 : e ^ 20 ≤ e ^ 3 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    have hLambdaNonneg : 0 ≤ Λ := le_trans (by positivity) hΛ
    calc G ^ 20 = e ^ 20 * (G / e) ^ 20 := h1
      _ ≤ e ^ 3 * Λ := mul_le_mul h2 hΛ (by positivity) (by positivity)
  have hTenPowLeGSeventeenth : (10 : ℝ) ^ 34 ≤ G ^ 17 := by
    calc (10 : ℝ) ^ 34 = 100 ^ 17 := by norm_num
      _ ≤ G ^ 17 := pow_le_pow_left₀ (by norm_num) hG 17
  have hden : 0 < 18 * e ^ 2 / (G + e / 2) * Λ := by
    have : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    positivity
  rw [div_lt_iff₀ hden]
  have hnum : (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4))) * (G + e / 2) ≤ 128004 * G ^ 3 / e := by
    have hRatioEq : 2 * (G + e / 2) / (e / 4) = 8 * (G + e / 2) / e := by field_simp; ring
    rw [hRatioEq]
    have hTwoGLeDiv : 2 * G ≤ 2 * G ^ 2 / e := by
      rw [le_div_iff₀ he]; nlinarith
    have : 2000 * (G + e / 2) * (8 * (G + e / 2) / e) ≤ 64000 * G ^ 2 / e := by
      rw [show 2000 * (G + e / 2) * (8 * (G + e / 2) / e) = 16000 * (G + e / 2) ^ 2 / e by ring]
      apply div_le_div_of_nonneg_right _ he.le
      nlinarith
    calc (G + G + 2000 * (G + e / 2) * (8 * (G + e / 2) / e)) * (G + e / 2)
        ≤ (2 * G ^ 2 / e + 64000 * G ^ 2 / e) * (2 * G) := by
          apply mul_le_mul _ hS2 hS.le (by positivity); linarith
      _ = 128004 * G ^ 3 / e := by ring
  have hrhs : 128004 * G ^ 3 / e < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) := by
    rw [show 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) * (G + e / 2) = 72 / 5 * e ^ 2 * Λ by field_simp; ring]
    rw [div_lt_iff₀ he]
    have : 128004 * G ^ 3 < 72 / 5 * G ^ 20 := by
      have h3 : 0 < G ^ 3 := by positivity
      have : G ^ 20 = G ^ 3 * G ^ 17 := by ring
      rw [this]; nlinarith
    nlinarith
  have hSBound := hS
  calc (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4)))
      = (G + G + 2000 * (G + e / 2) * (2 * (G + e / 2) / (e / 4))) * (G + e / 2) / (G + e / 2) := by
        field_simp
    _ < 4 / 5 * (18 * e ^ 2 / (G + e / 2) * Λ) := by
        rw [div_lt_iff₀ hSBound]; linarith

end ZeroEstimates
