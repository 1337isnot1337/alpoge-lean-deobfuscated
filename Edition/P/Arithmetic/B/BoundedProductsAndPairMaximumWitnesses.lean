/- Reading edition
Represents maximal pair weights by bounded products of generators and establishes
nonnegative valuation orders for these witnesses under derivative and gap hypotheses.
-/

import P.Arithmetic.C.CoordinateMaximaAndOrderDivisibility

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem mem_bounded_products_mono {N M : ℕ} (h : N ≤ M) {L : List F} {g : F} : g ∈ boundedLaurentProducts N L → g ∈ boundedLaurentProducts M L :=
  fun ⟨e, he, hg⟩ => ⟨e, fun i => (he i).trans (by exact_mod_cast h), hg⟩
theorem bounded_products_inv {N : ℕ} {L : List F} {g : F} : g ∈ boundedLaurentProducts N L → g⁻¹ ∈ boundedLaurentProducts N L := by
  rintro ⟨e, he, rfl⟩
  exact ⟨-e, fun i => by simpa using he i, by simp [Finset.prod_inv_distrib]⟩
theorem bounded_products_pow {N : ℕ} {L : List F} {g : F} (n : ℕ) : g ∈ boundedLaurentProducts N L → g ^ n ∈ boundedLaurentProducts (N * n) L := by
  rintro ⟨e, he, rfl⟩
  refine ⟨fun i => e i * n, fun i => ?_, by simp only [← Finset.prod_pow, zpow_mul, zpow_natCast]⟩
  rw [abs_mul, Nat.abs_cast]; push_cast; gcongr; exact he i
theorem bounded_products_mul {N M : ℕ} {L : List F} {g h : F} (normalized_ratio_properties : g ≠ 0) :
    g ∈ boundedLaurentProducts N L → h ∈ boundedLaurentProducts M L → g * h ∈ boundedLaurentProducts (N + M) L := by
  rintro ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
  refine ⟨e + f, fun i => (abs_add_le _ _).trans (by push_cast; exact add_le_add (he i) (hf i)), ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases eq_or_ne (L.get i) 0 with z | n
  · have : e i = 0 := by
      by_contra c; exact Finset.prod_ne_zero_iff.1 normalized_ratio_properties i (Finset.mem_univ i) (by rw [z, zero_zpow _ c])
    simp [this]
  · exact (zpow_add₀ n _ _).symm

theorem log_deriv_ratio_mem_cone_generators2 (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : logDeriv2 D (u i / u j) ∈ comparisonList D δ u := by
  unfold comparisonList
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

noncomputable def weightedLogDerivSeventhPower (D : Derivation K F F) (u : Fin 4 → F) (i j n : Fin 4) : F :=
  (u n)⁻¹ ^ 2 * (u i * (u j * logDeriv2 D (u i / u j) ^ 7))
theorem pp_eq_valuation_of_maximal_coord {w : Valuation F Γ} {u : Fin 4 → F} {n : Fin 4} (h : w (u n) = maxCoordValuation w u) (i j : Fin 4) :
    pp D w u i j = w (weightedLogDerivSeventhPower D u i j n) := by
  unfold pp weightedLogDerivSeventhPower
  rw [← h, ← map_pow, ← map_div₀]; congr 1; ring
theorem weighted_log_deriv_mem_bounded_products (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j n : Fin 4) :
    weightedLogDerivSeventhPower D u i j n ∈ boundedLaurentProducts 11 (comparisonList D δ u) :=
  have m := fun i => mem_bounded_products_of_mem4 one_pos (coord_mem_comparison_list D δ u i)
  bounded_products_mul (N := 1 * 2) (M := 1 + (1 + 1 * 7)) (by simp [hu]) (bounded_products_pow 2 (bounded_products_inv (m n)))
    (bounded_products_mul (hu i) (m i) (bounded_products_mul (hu j) (m j) (bounded_products_pow 7 (mem_bounded_products_of_mem4 one_pos (log_deriv_ratio_mem_cone_generators2 δ u i j)))))
theorem pp_le_pair_max (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ pairValuationSup D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
theorem exists_nonzero_pair_max_witness {u : Fin 4 → F} (s : NondegenerateSolution D u) (w : Valuation F Γ) : ∃ i j n, w (u n) = maxCoordValuation w u ∧
    pairValuationSup D w u = w (weightedLogDerivSeventhPower D u i j n) ∧ weightedLogDerivSeventhPower D u i j n ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_coordinate_eq_sup2 w u
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have e : pairValuationSup D w u = w (weightedLogDerivSeventhPower D u c.1 c.2 n) := hc.trans (pp_eq_valuation_of_maximal_coord hn _ _)
  refine ⟨_, _, n, hn, e, fun z => ?_⟩
  obtain ⟨i, j, h⟩ := s.exists_nondegenerate_index
  have := pp_le_pair_max (D := D) w u i j
  rw [e, z, pp_eq_valuation_of_maximal_coord hn] at this
  simp [weightedLogDerivSeventhPower, logDeriv2, s.ne, h] at this
theorem pair_max_eq_of_witness_dominates {u : Fin 4 → F} {w : Valuation F Γ} {i j n} (hn : w (u n) = maxCoordValuation w u)
    (h : ∀ k l, w (weightedLogDerivSeventhPower D u k l n) ≤ w (weightedLogDerivSeventhPower D u i j n)) : pairValuationSup D w u = w (weightedLogDerivSeventhPower D u i j n) :=
  le_antisymm (Finset.sup_le fun c _ => (pp_eq_valuation_of_maximal_coord hn c.1 c.2).trans_le (h _ _)) ((pp_eq_valuation_of_maximal_coord hn i j).symm.trans_le (pp_le_pair_max w u i j))

theorem pair_witness_order_nonneg {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : secondaryOrder (v (u n)) = secondaryOrder (maxCoordValuation v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → 0 ≤ secondaryOrder (v (D g))) ∧ -1 ≤ secondaryOrder (v (D g)) - secondaryOrder (v g))
    (f : ∀ i, normalizedCoordOrder v u i = 0 ∨ 7 ≤ normalizedCoordOrder v u i) (n0 : weightedLogDerivSeventhPower D u i j n ≠ 0) : 0 ≤ secondaryOrder (v (weightedLogDerivSeventhPower D u i j n)) := by
  have hVectorNeZero : logDeriv2 D (u i / u j) ≠ 0 := fun z => n0 (by simp [weightedLogDerivSeventhPower, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => hVectorNeZero (by simp [logDeriv2, z])
  have hRatioNeZero := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → secondaryOrder (v (a * b)) = secondaryOrder (v a) + secondaryOrder (v b) := fun a b ha hb => by
    rw [map_mul, valuation_order_mul29 (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → secondaryOrder (v (a ^ k)) = k * secondaryOrder (v a) := fun a k ha => by
    rw [map_pow, valuation_order_pow16 (by simpa)]
  have a1 := M _ _ hRatioNeZero (hu j)
  have a2 := M _ _ hVectorNeZero hRatioNeZero
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show logDeriv2 D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ hRatioNeZero] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, valuation_order_one5] at a3
  have := h1 _ d0; have hFiberI := f i; have fj := f j
  unfold normalizedCoordOrder at hFiberI fj
  rw [weightedLogDerivSeventhPower, M _ _ (by simp [hu]) (by simp [hu, hVectorNeZero]), M _ _ (hu i) (by simp [hu, hVectorNeZero]), M _ _ (hu j) (by simp [hVectorNeZero]),
    P _ _ (inv_ne_zero (hu n)), P _ _ hVectorNeZero]
  push_cast; omega

theorem plane_curve_bound_of_image_bound : ActivePairReduction := by
  rintro ⟨⟨⟨hF, -⟩, -⟩, -, -, -, -, -, -, -, -, hE⟩ ho K F _ _ _ _ _ D u s f B hB C I hI ⟨-, ty⟩
  by_contra no
  have sub : ∀ δ q, pairing_radical_bound D δ u ⊆ extendedComparisonSet D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have cont : ∀ x d, pairValuationSup D ((C.S x).w d) u ≠ 0 ∧ size2 (pairValuationSup D ((C.S x).w d) u) = size2 (pairValuationSup D (C.S x).projectedUnitValuation u) := fun x d => by
    obtain ⟨i, j, n, hn, e, n0⟩ := exists_nonzero_pair_max_witness s ((C.S x).w d)
    rw [e, pair_max_eq_of_witness_dominates (valuation_eq_max_iff.2 fun k => DirectionalValuationSystem.base_indicator_le_of_direction_le _ d (valuation_eq_max_iff.1 hn k)) fun k l =>
      DirectionalValuationSystem.base_indicator_le_of_direction_le _ d ((pp_eq_valuation_of_maximal_coord hn k l).symm.trans_le ((pp_le_pair_max _ u k l).trans e.le))]
    exact ⟨by simpa using n0, (C.S x).size _ _⟩
  have stop : ∀ x, (∀ d, 0 ≤ secondaryOrder (pairValuationSup D ((C.S x).w d) u)) → ¬ HasNonconstantReduction u (C.S x) := fun x h m => by
    obtain ⟨t, b, -⟩ := C.localSpec x
    obtain ⟨q, hq⟩ := hF K F D u s _ _ t (by simpa using (C.S x).small) (C.S x).generatorPencil2 b.1
    obtain ⟨i, j, n, -, e, n0⟩ := exists_nonzero_pair_max_witness s (C.S x).projectedUnitValuation
    obtain ⟨σ, z⟩ := ho K F D u s _ q _ ⟨t, b⟩ hq (C.frob x) I hI (ty x) m fun d =>
      (le_iff_dim_lt_or_eq_and_order_ge2 (cont x d).1 (by rw [e]; simpa using n0)).2 (.inr ⟨(cont x d).2, by rw [e, (C.S x).real2]; exact h d⟩)
    exact no ⟨σ, x, m, z⟩
  obtain ⟨x, m⟩ := C.exists_nondegenerate_index s hB
  obtain ⟨d0⟩ := C.nonempty_dir s hB x
  obtain ⟨Y, -, hMaxAttained, hY⟩ := C.max (fun e => pairValuationSup D ((C.S e.1).w e.2) u) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨(cont x d').1, (cont x d').2.trans (cont x d).2.symm⟩, fun h d' => by
      obtain ⟨i, j, n, hn, e, n0⟩ := exists_nonzero_pair_max_witness s (C.S x).projectedUnitValuation
      have le : ∀ a, secondaryOrder (pairValuationSup D ((C.S x).w a) u) ≤ secondaryOrder ((C.S x).w a (weightedLogDerivSeventhPower D u i j n)) := fun a => by
        have := (pp_eq_valuation_of_maximal_coord (direction_max_of_base_max_no_symmetry s.ne _ (stop x h) hn a) i j).symm.trans_le (pp_le_pair_max (D := D) _ u i j)
        rw [le_iff_dim_lt_or_eq_and_order_ge2 (by simpa using n0) (cont x a).1, (cont x a).2, e, (C.S x).size] at this
        exact (this.resolve_left (lt_irrefl _)).2
      exact le_antisymm (eq_zero_of_nonneg_of_finsum_nonpos ((C.S x).fin _) (fun a => (h a).trans (le a)) ((C.S x).sum _).le d' ▸ le d')
        (h d')⟩)
    (fun e e' he _ => by
      obtain ⟨i, j, n, hn, h, n0⟩ := exists_nonzero_pair_max_witness s ((C.S e.1).w e.2)
      obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      have tr : ∀ a b : F, b ≠ 0 → b⁻¹ * a ∈ pairing_radical_bound D ((C.S e.1).δ e.2) u → (C.S e.1).w e.2 a ≤ (C.S e.1).w e.2 b →
          (C.S e'.1).w e'.2 a ≤ (C.S e'.1).w e'.2 b := fun a b hMonotoneWeight hm => by
        have := (t _ (sub _ _ hm)).2.2
        rw [← div_eq_inv_mul, map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa)),
          div_le_one₀ (zero_lt_iff.2 (by simpa))] at this
        exact this.1
      have h' := pair_max_eq_of_witness_dominates (valuation_eq_max_iff.2 fun k => tr _ _ (s.ne n) (div_eq_inv_mul (u k) (u n) ▸ div_mem_bounded_products (by norm_num)
        (coord_mem_comparison_list D _ u k) (coord_mem_comparison_list D _ u n) (s.ne n)) (valuation_eq_max_iff.1 hn k)) fun k l => tr _ _ n0
          (mem_bounded_products_mono (by norm_num) (bounded_products_mul (inv_ne_zero n0) (bounded_products_inv (weighted_log_deriv_mem_bounded_products _ s.ne i j n)) (weighted_log_deriv_mem_bounded_products _ s.ne k l n)))
          ((pp_eq_valuation_of_maximal_coord hn k l).symm.trans_le ((pp_le_pair_max _ u k l).trans h.le))
      rw [h, h']
      exact C.dim_sub_order_of_edge he (sub _ _ (mem_bounded_products_mono (by norm_num) (weighted_log_deriv_mem_bounded_products _ s.ne i j n))) (by simpa using n0))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      obtain ⟨i, j, n, hn, h, n0⟩ := exists_nonzero_pair_max_witness s ((C.S e.1).w e.2)
      rw [h]
      rintro (⟨R, h1, h2⟩ | ⟨v, hvProp5, to_absolute_value_apply, h1, -, h3⟩)
      · have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
        have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
        refine (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem ?_ 7))))).2.2.2
        rw [logDeriv2, div_eq_mul_inv (D _), inv_div]
        exact R.mul_mem (h2 _ (q i j)).1 (q j i)
      · have := normalized_coord_order_eq_of_agree s.ne (fun g hg => h3 g (sub _ _ hg)) n
        rw [(h3 _ (sub _ _ (mem_bounded_products_mono (by norm_num) (weighted_log_deriv_mem_bounded_products _ s.ne i j n)))).1]
        refine pair_witness_order_nonneg s.ne ?_ h1 (f v hvProp5 to_absolute_value_apply) n0
        unfold normalizedCoordOrder at this
        rw [hn] at this; omega)
    (e0 := ⟨x, d0⟩) (cont _ _).1 trivial
  exact stop x (fun d => ((congrArg secondaryOrder (hY ⟨x, d⟩)).trans hMaxAttained).ge) m

end ArithmeticCore.DiophantineExamples
