/- Reading edition
Uses local hypotheses and finiteness of the comparison system to establish a conditional
exclusion reduction in the absence of a submaximal pairing.
-/

import P.Arithmetic.V.ValuationTransferForPairingGaps

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

theorem some_no_pairing_exclusion_reduction : SomeNoPairingExclusionReduction := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hM K F _ _ _ _ _ D u s - B hB C ⟨-, ty⟩ ⟨x0, h0⟩ k hk hd
  have := C.finite
  have sub : ∀ δ q, pairing_radical_bound D δ u ⊆ extendedComparisonSet D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, IsDerivativeControlParameter2 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.localSpec x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (two_small_all_dirs _).1 (C.S x).generatorPencil2 h.1
  choose q0 hq using hq
  have low := fun x => (active_keys_bounded_base_and_direction hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.nonempty_dir s hB x).some).1
  have out := C.forall_of_edge_closed (fun x => ¬ HasSubmaximalPairing D (C.S x).projectedUnitValuation u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have z : HasSubmaximalPairing D ((C.S e.1).w e.2) u :=
      ⟨i, (pairing_gap_iff_of_agree s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (pairing_gap_transfer_dir s.ne _ e'.2 _ hi)⟩
    by_cases o : AllPairSumsBelowMax (C.S e.1).projectedUnitValuation u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1 _ z
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1 _ z) h0
  obtain ⟨x, m, least⟩ := Set.exists_min_image {x | HasNonconstantReduction u (C.S x)} C.height (Set.toFinite _) (C.exists_nondegenerate_index s hB)
  obtain ⟨n, hNSpec, hn, mv⟩ := id m
  set S := C.S x
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have no : ¬ AllPairSumsBelowMax S.projectedUnitValuation u := fun o => mv (-1) <| by
    rw [show u hNSpec / u n - algebraMap K F (-1) = (u hNSpec + u n) / u n by simp; field_simp [s.ne n], map_div₀,
      div_lt_one₀ (pos _ (s.ne n)), hn]
    exact o _ _
  have eq := ((hO K F D u s _ _ _ (bs x) (hq x) (C.frob x) (low x) (out x) no).2 (ty x).1).2 m
  obtain ⟨d0⟩ := C.nonempty_dir s hB x
  set b := u 0 + u 3
  have hBNe : b ≠ 0 := s.off 0 3 (by decide)
  have hPairSumVal : ∀ i j, i ≠ j → S.projectedUnitValuation (u i + u j) = S.projectedUnitValuation b := fun i j h =>
    le_antisymm (DirectionalValuationSystem.base_indicator_le_of_direction_le S d0 (eq d0 i j 0 3 h (by decide)).le) (DirectionalValuationSystem.base_indicator_le_of_direction_le S d0 (eq d0 i j 0 3 h (by decide)).ge)
  have hDoubleLt : ∀ i, S.projectedUnitValuation (u i + u i) < S.projectedUnitValuation (u n) := fun i => by
    rw [← two_mul, map_mul]
    exact (mul_lt_of_lt_one_left (pos _ (s.ne i)) (two_small_all_dirs S).1).trans_le (valuation_eq_max_iff.1 hn i)
  have nb : S.projectedUnitValuation (u n) = S.projectedUnitValuation b := by
    refine le_antisymm ?_ (S.projectedUnitValuation.map_add_le (valuation_eq_max_iff.1 hn 0) (valuation_eq_max_iff.1 hn 3))
    by_contra c
    refine no fun i j => hn ▸ ?_
    rcases eq_or_ne i j with rfl | h
    exacts [hDoubleLt i, hPairSumVal i j h ▸ not_le.1 c]
  have hDivLtIff : ∀ a, S.projectedUnitValuation (a / b) < 1 ↔ S.projectedUnitValuation a < S.projectedUnitValuation b := fun a => by rw [map_div₀, div_lt_one₀ (pos _ hBNe)]
  have hDivLe : ∀ i, S.projectedUnitValuation (u i / b) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (pos _ hBNe), ← nb]; exact valuation_eq_max_iff.1 hn i
  have hc : ∀ i, ∃ c : K, S.projectedUnitValuation ((u i + u 3) / b - algebraMap K F c) < 1 := fun i => by
    rcases eq_or_ne i 3 with rfl | h
    · exact ⟨0, by rw [map_zero, sub_zero, hDivLtIff, ← nb]; exact hDoubleLt 3⟩
    · exact S.regular _ fun d => by rw [map_div₀, eq d i 3 0 3 h (by decide), div_self (pos _ hBNe).ne']
  choose c hc using hc
  have hc' : ∀ i, S.projectedUnitValuation (u 3 / b - algebraMap K F (c i) - -(u i / b)) < 1 := fun i => by
    convert hc i using 2; ring
  have hNotApprox : ∀ a : K, ¬ S.projectedUnitValuation (u 3 / b - algebraMap K F a) < 1 := fun a ha => by
    have v : ∀ i, S.projectedUnitValuation (u i / b - algebraMap K F (c i - a)) < 1 := fun i => by
      convert S.projectedUnitValuation.map_sub_lt (hc' i) ha using 2; rw [map_sub]; ring
    have un : S.projectedUnitValuation (u n / b) = 1 := by rw [map_div₀, nb, div_self (pos _ hBNe).ne']
    have cn : S.projectedUnitValuation (algebraMap K F (c n - a)) = 1 := by
      rw [← un]; exact S.projectedUnitValuation.map_eq_of_sub_lt (by rw [un, Valuation.map_sub_swap]; exact v n)
    have c0 : algebraMap K F (c n - a) ≠ 0 := fun z => by simp [z] at cn
    refine mv ((c hNSpec - a) / (c n - a)) ?_
    have e : u hNSpec / u n - algebraMap K F ((c hNSpec - a) / (c n - a)) = ((u hNSpec / b - algebraMap K F (c hNSpec - a)) * (u n / b) -
        (u n / b - algebraMap K F (c n - a)) * (u hNSpec / b)) / (u n / b * algebraMap K F (c n - a)) := by
      rw [map_div₀]; field_simp [s.ne n]; ring
    rw [e, map_div₀, map_mul, un, cn, mul_one, div_one]
    refine S.projectedUnitValuation.map_sub_lt ?_ ?_ <;> rw [map_mul] <;> exact (mul_le_of_le_one_right' (hDivLe _)).trans_lt (v _)
  have c1 : ∀ i, S.projectedUnitValuation (algebraMap K F (c i)) ≤ 1 := fun i => by
    have := S.projectedUnitValuation.map_sub_le (S.projectedUnitValuation.map_add_le (hDivLe i) (hDivLe 3)) (hc i).le
    rwa [← add_div, sub_sub_cancel] at this
  have key := hM K F D u s S (C.excludedDirs x) (u 3 / b) 4 c k 1 (C.localSpec x)
    (le_antisymm (hDivLe 3) (by simpa using hNotApprox 0)) hNotApprox hk.1 odd_one (fun i => ⟨c1 i, fun j h => ?_⟩) (by norm_num)
    (fun d hd' => ⟨fun _ => by simp, fun i hi => ?_⟩)
  · have := hk.2.1; norm_num at key this; linarith
  · have one : S.projectedUnitValuation ((u i + u j) / b) = 1 := by rw [map_div₀, hPairSumVal i j h, div_self (pos _ hBNe).ne']
    rw [← one]
    refine S.projectedUnitValuation.map_eq_of_sub_lt ?_
    rw [one]
    convert S.projectedUnitValuation.map_sub_lt (S.projectedUnitValuation.map_sub_lt (hc j) (hc i)) ((hDivLtIff _).2 (nb ▸ hDoubleLt j)) using 2
    simp; ring
  · have one : S.projectedUnitValuation (u 3 / b - algebraMap K F (c i)) = 1 :=
      le_antisymm (S.projectedUnitValuation.map_sub_le (hDivLe 3) (c1 i)) (not_lt.1 (hNotApprox _))
    have e1 : S.w d (u i / b) = S.w d (u 3 / b - algebraMap K F (c i)) := by
      rw [← Valuation.map_neg]
      exact (S.w d).map_eq_of_sub_lt (DirectionalValuationSystem.direction_lt_of_base_lt9 S d (by rw [one, Valuation.map_sub_swap]; exact hc' i))
    have hUiLt : S.w d (u i) < S.w d b := by
      rw [← div_lt_one₀ (pos _ hBNe), ← map_div₀, lt_iff_dim_lt_or_eq_and_order_gt (pos _ (div_ne_zero (s.ne i) hBNe)).ne' one_ne_zero, e1, S.size, one,
        valuation_order_one5]
      exact .inr ⟨rfl, hi⟩
    have hOthersEq : ∀ j, j ≠ i → S.w d (u j) = S.w d b := fun j h => by
      rw [← eq d j i 0 3 h (by decide)] at hUiLt ⊢
      exact (S.w d).map_eq_of_sub_lt (by simpa using hUiLt)
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← e1, map_div₀, ← hOthersEq j hj, ← map_div₀]
    have m := fun δ a => mem_bounded_products_mono (M := 200) (by norm_num) (mem_bounded_products_of_mem4 one_pos (coord_mem_comparison_list D δ u a))
    refine C.dvd_order_of_not_mem_reduction_defect (u i / u j) (fun δ q => sub δ q (div_mem_bounded_products (by norm_num) (coord_mem_comparison_list D δ u i) (coord_mem_comparison_list D δ u j)
      (s.ne j))) _ (fun e => (C.S e.1).w e.2 (u j) = maxCoordValuation ((C.S e.1).w e.2) u ∧ C.height e.1 ≤ C.height x)
      (fun e e' he lt p a => ?_) (fun e p => (C.kinds e.1 e.2).imp_right ?_) x d hd' ⟨valuation_eq_max_iff.2 fun a => ?_, le_rfl⟩
    · obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      exact ⟨direction_max_of_base_max_no_symmetry s.ne _ (fun mm => absurd (least _ mm) (not_le.2 (lt.trans_le p.2))) (valuation_eq_max_iff.2 fun r => DirectionalValuationSystem.base_indicator_le_of_direction_le _ e'.2
        ((valuation_le_iff_of_agree (fun g hg => (t g (sub _ _ hg)).2.2) (m _ r) (m _ j)).1 (valuation_eq_max_iff.1 p.1 r))) a, lt.le.trans p.2⟩
    · rw [valuation_order_div3 (s.ne i) (s.ne j)]
      rintro (h | h)
      · simp [boundary_order_zero h (hB (.inl ⟨i, rfl⟩)), boundary_order_zero h (hB (.inl ⟨j, rfl⟩))]
      · rw [p.1]; exact hd e.1 e.2 h i
    · rcases eq_or_ne a i with rfl | h
      exacts [(hUiLt.trans_eq (hOthersEq j hj).symm).le, ((hOthersEq a h).trans (hOthersEq j hj).symm).le]

end ArithmeticCore.DiophantineExamples
