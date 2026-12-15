/- Reading edition
Combines local coordinate inequalities with adjusted place sums to compare absolute
logarithmic heights over the algebraic closure of ℚ, accounting for weighted sets of
exceptional valuations.
-/

import P.AdditionalResults.H.HeightsAndPlaceMeasuresOverQBar
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open NumberField Height Module ArithmeticBackground ENNReal
noncomputable section

section
variable {ι ι' B κ : Type} [Fintype ι] [Fintype ι'] [Fintype B] [Fintype κ]
def HasAdjustedPlaceBound (j : B → Qbar) (u : B → κ → Qbar) (c : ℝ) : Prop := ∃ (K : HeightElimination) (j' : B → K.F) (u' : B → κ → K.F),
  (∀ β, j β = j' β) ∧ (∀ β i, u β i = u' β i) ∧ (∀ β, j' β ≠ 0 ∧ ∀ i, u' β i ≠ 0) ∧
    ∀ a b, weightedPlaceSum2 (fun w => Real.log (norm2 w)) j' u' a b ≤ c * finrank ℚ K.F
theorem hasAdjustedPlaceBound_one : HasAdjustedPlaceBound (fun _ : Unit => 1) (fun _ (_ : Unit) => 1) 0 := ⟨HeightElimination.gen fun _ : Unit => 1, fun _ => 1, fun _ _ => 1, fun _ => rfl, fun _ _ => rfl,
  fun _ => ⟨one_ne_zero, fun _ => one_ne_zero⟩, fun a b => by simp [weightedPlaceSum2]⟩
theorem sup_pos_of_ne_zero {F : Type} [Field F] (w : F → ℝ) (hw : ∀ x, x ≠ 0 → 0 < w x) {a : ι → F} (ha : a ≠ 0) :
    0 < ⨆ i, w (a i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  exact (hw _ hi).trans_le (le_ciSup (f := fun i => w (a i)) (Finite.bddAbove_range _) i)
theorem finitePlace_natCast_le_one6 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (N : ℕ) : w N ≤ 1 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (w.add_le _ _).trans (max_le ih (map_one w).le)
theorem eventually_all_place_values_one {F : Type} [Field F] [NumberField F] (j : B → F) (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) :
    ∀ᶠ w : FinitePlace F in Filter.cofinite, ∀ β, w (j β) = 1 ∧ ∀ i, w (u β i) = 1 :=
  Filter.eventually_all.2 fun β => (Filter.eventually_cofinite.2 (finite_place_ne_one (h0 β).1)).and
    (Filter.eventually_all.2 fun i => Filter.eventually_cofinite.2 (finite_place_ne_one ((h0 β).2 i)))
theorem logHeight_le_of_local_bounds5 {F : Type} [Field F] [NumberField F] {a : ι → F} {b : ι' → F} (ha : a ≠ 0) (hb : b ≠ 0) (j : B → F)
    (u : B → κ → F) (h0 : ∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) (c : ℝ) (hc : ∀ a b, weightedPlaceSum2 shearedGrading j u a b ≤ c) (r M N : ℕ) (hN : 0 < N)
    (hi : ∀ v : InfinitePlace F, ∃ β, ⨆ i, v (a i) ≤ N * (v (j β ^ r) * ⨆ i, v (b i)))
    (hf : ∀ w : FinitePlace F, ∃ β, w N * ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)) (W W' : Finset (FinitePlace F))
    (hW : ∀ w ∈ W, ∃ β, ⨆ i, w (a i) ≤ w (j β ^ r * (residuePrime w : F) ^ (r + M)) * ⨆ i, w (b i))
    (hW' : ∀ w ∉ W', ∃ β, (∀ i, w (u β i) = 1) ∧ ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)) :
    logHeight a + M * ∑ w ∈ W, shearedGrading w ≤ logHeight b + r * c + 2 * finrank ℚ F * Real.log N + r * ∑ w ∈ W', shearedGrading w := by
  classical
  have hNNe : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hRNonneg : (0 : ℝ) ≤ r := r.cast_nonneg
  have key : ∀ w : FinitePlace F, ∃ β, Real.log (⨆ i, w (a i)) + M * (if w ∈ W then shearedGrading w else 0) ≤
      Real.log (⨆ i, w (b i)) + r * (Real.log (w (j β)) - if ∃ i, w (u β i) ≠ 1 then shearedGrading w else 0) - Real.log (w N) +
        r * (if w ∈ W' then shearedGrading w else 0) := fun w => by
    have p : ∀ x, x ≠ 0 → 0 < w x := fun x => FinitePlace.pos_iff.2
    have pa := sup_pos_of_ne_zero w p ha
    have pb := sup_pos_of_ne_zero w p hb
    have hPlaceWeightNonneg := (finite_place_log_weight_bounds w).2.2.le
    have hLogNonpos := Real.log_nonpos (p _ hNNe).le (finitePlace_natCast_le_one6 w N)
    have e1 : ∀ β, r * (if ∃ i, w (u β i) ≠ 1 then shearedGrading w else 0) ≤ r * shearedGrading w := fun β =>
      mul_le_mul_of_nonneg_left (by split_ifs; exacts [le_rfl, hPlaceWeightNonneg]) hRNonneg
    have e2 : 0 ≤ r * (if w ∈ W' then shearedGrading w else 0) := mul_nonneg hRNonneg (by split_ifs; exacts [hPlaceWeightNonneg, le_rfl])
    by_cases h1 : w ∈ W
    · obtain ⟨β, h⟩ := hW w h1
      have c0 := p _ (Nat.cast_ne_zero.2 (residuePrime_prime_and_dvd_iff w).1.ne_zero)
      have hcNe7 := p _ (h0 β).1
      replace h := Real.log_le_log pa h
      rw [map_mul, map_pow, map_pow, Real.log_mul (by positivity) pb.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, show Real.log (w (residuePrime w : F)) = -shearedGrading w from (neg_neg _).symm] at h
      refine ⟨β, ?_⟩
      rw [if_pos h1]; push_cast at h; linarith [e1 β]
    rw [if_neg h1]
    by_cases h2 : w ∈ W'
    · obtain ⟨β, h⟩ := hf w
      have hcNe7 := p _ (h0 β).1
      replace h := Real.log_le_log (mul_pos (p _ hNNe) pa) h
      rw [map_pow, Real.log_mul (p _ hNNe).ne' pa.ne', Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
      refine ⟨β, ?_⟩
      rw [if_pos h2]; linarith [e1 β]
    · obtain ⟨β, hu, h⟩ := hW' w h2
      have hcNe7 := p _ (h0 β).1
      replace h := Real.log_le_log pa h
      rw [map_pow, Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
      refine ⟨β, ?_⟩
      rw [if_neg fun ⟨i, e⟩ => e (hu i)]; linarith
  choose β hβ using key
  choose α hα using hi
  have hInfPlaceNat : ∀ v : InfinitePlace F, v N = N := fun v => by rw [← v.norm_embedding_eq]; simp
  have inf : ∀ v : InfinitePlace F, v.mult * Real.log (⨆ i, v (a i)) ≤ v.mult * Real.log (v N) +
      r * (v.mult * Real.log (v (j (α v)))) + v.mult * Real.log (⨆ i, v (b i)) := fun v => by
    have p : ∀ x, x ≠ 0 → 0 < v x := fun x => InfinitePlace.pos_iff.2
    have pb := sup_pos_of_ne_zero v p hb
    have hcNe7 := p _ (h0 (α v)).1
    have h := Real.log_le_log (sup_pos_of_ne_zero v p ha) (hα v)
    rw [map_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) pb.ne', Real.log_pow] at h
    rw [hInfPlaceNat]; linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v.mult)]
  obtain ⟨fa, hfaLogs⟩ := logHeight_eq_sum_place_logs ha
  obtain ⟨fb, hfbLogs⟩ := logHeight_eq_sum_place_logs hb
  have fj := Filter.eventually_cofinite.1 (eventually_all_place_values_one j u h0)
  obtain ⟨S, hS⟩ := (((fa.union fb).union
    (fj.union (finite_place_ne_one hNNe))).union (W.finite_toSet.union W'.finite_toSet)).exists_finset
  have hThetaAux := log_product_formula7 hNNe
  have hcPair := hc α β
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inl h)))] at hfaLogs
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inl (.inr h)))] at hfbLogs
  rw [finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inr fun e => h (by
    simp only [e, Real.log_one]))))] at hThetaAux
  rw [weightedPlaceSum2, finsum_eq_sum_of_support_subset (s := S) _ fun w h => (hS w).2 (.inl (.inr (.inl fun e => h (by
    simp [e]))))] at hcPair
  replace hcPair : ∑ v : InfinitePlace F, v.mult * Real.log (v (j (α v))) +
    ∑ w ∈ S, (Real.log (w (j (β w))) - if ∃ i, w (u (β w) i) ≠ 1 then shearedGrading w else 0) ≤ c := by convert hcPair
  have s1 := Finset.sum_le_sum (s := S) fun w _ => hβ w
  have s2 := Finset.sum_le_sum (s := Finset.univ) fun v _ => inf v
  have hInfPlaceLogSum : ∑ v : InfinitePlace F, v.mult * Real.log (v N) = finrank ℚ F * Real.log N := by
    simp only [hInfPlaceNat]; rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 fun w h => (hS w).2 (.inr (.inl h)),
    Finset.inter_eq_right.2 fun w h => (hS w).2 (.inr (.inr h))] at s1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at s2
  linarith [mul_le_mul_of_nonneg_left hcPair hRNonneg]
theorem HeightElimination.exists_common_place_valuation_max (K : HeightElimination) (O : NontrivialValuationSubring) (a : ι → K.F) : ∃ x : K.F, ⨆ i, K.upper_companion O (a i) = K.upper_companion O x ∧
    maxValuation2 O.1 (fun i => (a i : Qbar)) = O.v x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, by simp, by simp [maxValuation2]; rfl⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => K.upper_companion O (a i)
  exact ⟨a i, le_antisymm (ciSup_le hi) (le_ciSup (f := fun i => K.upper_companion O (a i)) (Finite.bddAbove_range _) i),
    le_antisymm (Finset.sup_le fun j _ => (K.upper_companion_le_iff O _ _).1 (hi j))
      (Finset.le_sup (f := fun i => O.v (a i)) (Finset.mem_univ i))⟩
theorem HeightElimination.place_mul_sup_le_iff_valuation (K : HeightElimination) (O : NontrivialValuationSubring) (a : ι → K.F) (b : ι' → K.F) (x y : K.F) :
    K.upper_companion O x * ⨆ i, K.upper_companion O (a i) ≤ K.upper_companion O y * ⨆ i, K.upper_companion O (b i) ↔
      O.v x * maxValuation2 O.1 (fun i => (a i : Qbar)) ≤ O.v y * maxValuation2 O.1 fun i => (b i : Qbar) := by
  obtain ⟨a', h1, h2⟩ := K.exists_common_place_valuation_max O a
  obtain ⟨b', h3, h4⟩ := K.exists_common_place_valuation_max O b
  rw [h1, h2, h3, h4, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact K.upper_companion_le_iff O _ _
theorem HasAdjustedPlaceBound.lift {j : B → Qbar} {u : B → κ → Qbar} {c : ℝ} (hc : HasAdjustedPlaceBound j u c) (K₁ : HeightElimination) :
    ∃ (K : HeightElimination) (j' : B → K.F) (u' : B → κ → K.F), K₁.F ≤ K.F ∧ (j = fun β => (j' β : Qbar)) ∧
      (u = fun β i => (u' β i : Qbar)) ∧ (∀ β, j' β ≠ 0 ∧ ∀ i, u' β i ≠ 0) ∧
      ∀ a b, weightedPlaceSum2 shearedGrading j' u' a b ≤ c * finrank ℚ K.F := by
  obtain ⟨K₀, j', u', hj, hu, h0, h⟩ := hc
  let : Algebra K₀.F (K₀.sup2 K₁).F :=
    (IntermediateField.inclusion (le_sup_left : K₀.F ≤ (K₀.sup2 K₁).F)).toRingHom.toAlgebra
  refine ⟨K₀.sup2 K₁, fun β => algebraMap K₀.F _ (j' β), fun β i => algebraMap K₀.F _ (u' β i), le_sup_right, funext hj,
    funext₂ hu, fun β => ⟨(map_ne_zero _).2 (h0 β).1, fun i => (map_ne_zero _).2 ((h0 β).2 i)⟩, fun a b =>
      (adjustedPlaceLogSum_le_base_change j' u' h0 _ h a b).trans_eq ?_⟩
  rw [← finrank_mul_finrank ℚ K₀.F (K₀.sup2 K₁).F]; push_cast; ring
theorem absolute_height_le_of_local_bounds {a : ι → Qbar} {b : ι' → Qbar} (ha : a ≠ 0) {j : B → Qbar} {u : B → κ → Qbar} {c : ℝ}
    (hc : HasAdjustedPlaceBound j u c) (r M N : ℕ) (hN : 0 < N)
    (hi : ∀ v : InfinitePlace Qbar, ∃ β, ⨆ i, v (a i) ≤ N * (v (j β ^ r) * ⨆ i, v (b i)))
    (hf : ∀ O : NontrivialValuationSubring, ∃ β, O.v N * maxValuation2 O.1 a ≤ O.v (j β ^ r) * maxValuation2 O.1 b) :
    ENNReal.ofReal (algebraicTupleLogHeight a) + M * outerMass {O | ∃ β, maxValuation2 O.1 a ≤ O.v (j β ^ r * (O.residuePrime2 : Qbar) ^ (r + M)) * maxValuation2 O.1 b} ≤
      ENNReal.ofReal (algebraicTupleLogHeight b + r * c + 2 * Real.log N) +
        r * outerMass {O | ¬ ∃ β, (∀ i, O.v (u β i) = 1) ∧ maxValuation2 O.1 a ≤ O.v (j β ^ r) * maxValuation2 O.1 b} := by
  classical
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨v⟩ : Nonempty (InfinitePlace Qbar) := ⟨.mk (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := ℂ)).toRingHom⟩
    obtain ⟨β, h⟩ := hi v
    simpa using (sup_pos_of_ne_zero v (fun x => InfinitePlace.pos_iff.2) ha).trans_le h
  obtain ⟨K, j, u, hK, rfl, rfl, h0, hc⟩ := hc.lift ((HeightElimination.gen a).sup2 (HeightElimination.gen b))
  obtain ⟨a, rfl⟩ : ∃ a' : ι → K.F, a = fun i => (a' i : Qbar) :=
    ⟨fun i => ⟨a i, hK ((le_sup_left : (HeightElimination.gen a).F ≤ _) (HeightElimination.mem_gen2 a i))⟩, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b' : ι' → K.F, b = fun i => (b' i : Qbar) :=
    ⟨fun i => ⟨b i, hK ((le_sup_right : (HeightElimination.gen b).F ≤ _) (HeightElimination.mem_gen2 b i))⟩, rfl⟩
  replace ha : a ≠ 0 := by rintro rfl; exact ha rfl
  replace hb : b ≠ 0 := by rintro rfl; exact hb rfl
  have one : ∀ {τ : Type} [Fintype τ] {x : τ → K.F}, x ≠ 0 → ∀ᶠ w : FinitePlace K.F in Filter.cofinite, ⨆ i, w (x i) = 1 :=
    fun hx => Filter.eventually_cofinite.2 ((logHeight_eq_sum_place_logs hx).1.subset fun w h e =>
      h (Real.eq_one_of_pos_of_log_eq_zero (sup_pos_of_ne_zero w (fun x => FinitePlace.pos_iff.2) hx) e))
  have hCofiniteSet := Filter.eventually_cofinite.1 ((eventually_all_place_values_one j u h0).and ((one ha).and (one hb)))
  have dom : ∀ O (y : K.F), ⨆ i, K.upper_companion O (a i) ≤ K.upper_companion O y * ⨆ i, K.upper_companion O (b i) ↔
      maxValuation2 O.1 (fun i => (a i : Qbar)) ≤ O.v y * maxValuation2 O.1 fun i => (b i : Qbar) := fun O y => by
    simpa using K.place_mul_sup_le_iff_valuation O a b 1 y
  have un : ∀ O (y : K.F), K.upper_companion O y = 1 ↔ O.v y = 1 := fun O y => by
    simpa [le_antisymm_iff] using and_congr (K.upper_companion_le_iff O y 1) (K.upper_companion_le_iff O 1 y)
  have d0 : (0 : ℝ) < finrank ℚ K.F := by exact_mod_cast finrank_pos
  have hWtNonneg : ∀ W, 0 ≤ K.wt W := fun W => div_nonneg (Finset.sum_nonneg fun w _ => (finite_place_log_weight_bounds w).2.2.le) d0.le
  obtain ⟨W, hW, hWBound⟩ : ∃ W : Finset (FinitePlace K.F), (∀ w ∈ W, ∃ β,
      ⨆ i, w (a i) ≤ w (j β ^ r * (residuePrime w : K.F) ^ (r + M)) * ⨆ i, w (b i)) ∧ M * outerMass {O | ∃ β,
        maxValuation2 O.1 (fun i => (a i : Qbar)) ≤ O.v ((j β : Qbar) ^ r * (O.residuePrime2 : Qbar) ^ (r + M)) *
          maxValuation2 O.1 fun i => (b i : Qbar)} = M * ENNReal.ofReal (K.wt W) := by
    rcases eq_or_ne M 0 with rfl | hM
    · exact ⟨∅, by simp, by simp⟩
    have : {w : FinitePlace K.F | ∃ β, ⨆ i, w (a i) ≤ w (j β ^ r * (residuePrime w : K.F) ^ (r + M)) * ⨆ i, w (b i)}.Finite :=
      hCofiniteSet.subset fun w ⟨β, h⟩ e => by
        rw [e.2.1, e.2.2, map_mul, map_pow, map_pow, (e.1 β).1, one_pow, one_mul, mul_one] at h
        exact (pow_lt_one₀ (apply_nonneg _ _) (((residuePrime_prime_and_dvd_iff w).2 _).2 dvd_rfl) (by omega)).not_ge h
    refine ⟨this.toFinset, fun w h => this.mem_toFinset.1 h, ?_⟩
    rw [← placeMeasure_preimage_finset]
    congr 3 with O
    rw [this.mem_toFinset]
    refine exists_congr fun β => ?_
    rw [dom, K.residuePrime_placeMap]; simp
  obtain ⟨β₀, -⟩ := hf (Classical.arbitrary NontrivialValuationSubring)
  have f' : {w : FinitePlace K.F | ¬ ∃ β, (∀ i, w (u β i) = 1) ∧ ⨆ i, w (a i) ≤ w (j β ^ r) * ⨆ i, w (b i)}.Finite :=
    hCofiniteSet.subset fun w h e => h ⟨β₀, (e.1 _).2, by rw [e.2.1, e.2.2, map_pow, (e.1 _).1, one_pow, one_mul]⟩
  have hBadSetFinite : outerMass {O | ¬ ∃ β, (∀ i, O.v (u β i) = 1) ∧ maxValuation2 O.1 (fun i => (a i : Qbar)) ≤ O.v ((j β : Qbar) ^ r) *
      maxValuation2 O.1 fun i => (b i : Qbar)} = ENNReal.ofReal (K.wt f'.toFinset) := by
    rw [← placeMeasure_preimage_finset]
    congr 2 with O
    rw [f'.mem_toFinset]
    refine not_congr (exists_congr fun β => and_congr (forall_congr' fun i => (un O _).symm) ?_)
    rw [dom]; simp
  have m := logHeight_le_of_local_bounds5 ha hb j u h0 _ hc r M N hN (fun v => by
      obtain ⟨v, rfl⟩ := InfinitePlace.comap_surjective (K := Qbar) v
      simpa using hi v)
    (fun w => by
      obtain ⟨O, rfl⟩ := K.placeMap_surjective w
      exact (hf O).imp fun β h => (K.place_mul_sup_le_iff_valuation O a b N (j β ^ r)).2 (by simpa using h))
    W f'.toFinset hW fun w h => not_not.1 fun e => h (f'.mem_toFinset.2 e)
  rw [hWBound, hBadSetFinite, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul M.cast_nonneg,
    ← ENNReal.ofReal_mul r.cast_nonneg, ← ENNReal.ofReal_add (normalized_log_height_nonneg3 _) (mul_nonneg M.cast_nonneg (hWtNonneg _))]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  rw [affineHeight_comp_embedding, affineHeight_comp_embedding, HeightElimination.wt, HeightElimination.wt]
  refine le_of_mul_le_mul_right ?_ d0
  field_simp
  linarith
end

end
end BoundContext
