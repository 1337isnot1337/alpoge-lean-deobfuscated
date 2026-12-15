/- Reading edition
Reflects strict inequalities through nested seventh powers with a common multiplier and
establishes the segment or flat reduction for block propagation.
-/

import P.Arithmetic.V.ValuationComplexMaximumPrinciple

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

theorem lt_of_mul_seventh_pow_seventh_lt {a b c : Γ} (h : (c * a ^ 7) ^ 7 < (c * b ^ 7) ^ 7) : a < b := by
  by_contra hn
  exact absurd h (not_lt.2 (by have := not_lt.1 hn; gcongr))

theorem block_propagation_reduction : GraphDichotomyReduction := by
  rintro ⟨⟨⟨hF, -⟩, hS, hC, hN, hA, -⟩, -, -, -, -, hL, hPartA, hPartB, hUnit, hE⟩ K F _ _ _ _ _ D u s f B hB C
  have hTwoNeZero : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have s0 : ∀ x, (C.S x).projectedUnitValuation 2 < 1 := fun x => by simpa using (C.S x).small
  have s2 : ∀ x d, (C.S x).w d 2 < 1 := fun x d => by
    simpa using DirectionalValuationSystem.direction_lt_of_base_lt9 (C.S x) d (g := 2) (h := 1) (by simpa using s0 x)
  have bs : ∀ x, ∃ t, IsDerivativeControlParameter2 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.localSpec x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hF K F D u s _ _ t (s0 x) (C.S x).generatorPencil2 h.1
  choose q0 hq using hq
  have sub : ∀ δ q, pairing_radical_bound D δ u ⊆ extendedComparisonSet D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  obtain ⟨d0⟩ := C.nonempty_dir s hB C.root
  have hTwoOrdZero : ∀ x d, secondaryOrder ((C.S x).w d 2) = 0 := fun x d => by simpa [map_ofNat] using (C.S x).const d 2
  obtain ⟨Z, hZNeZero, hZOrdZero, hZMax⟩ := C.max (fun e => (C.S e.1).w e.2 2) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨by simpa using hTwoNeZero, by simp only [(C.S x).size]⟩, fun _ => hTwoOrdZero x⟩)
    (fun e e' he n => C.dim_sub_order_of_edge he (sub _ _ (mem_bounded_products_of_mem4 (by norm_num) (by simp [comparisonList]))) n)
    (fun e => .inr (hTwoOrdZero _ _).ge) (e0 := ⟨_, d0⟩) (by simpa using hTwoNeZero) trivial
  have hSFirst := fun x d => (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1
  have rc := fun x => hC K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
  obtain ⟨X, hXNeZero, hXOrdZero, hX⟩ := C.max (fun e => pairingGrowth D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) u) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨hSFirst x d', (rc x d').trans (rc x d).symm⟩, fun h d' => by
      obtain ⟨g, g1, g2, hgBound⟩ := hL K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
      exact le_antisymm (eq_zero_of_nonneg_of_finsum_nonpos g1 (fun i => (h i).trans (g2 i)) hgBound d' ▸ g2 d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨a, -, l, -, h⟩ := C.edge e e' he
      obtain ⟨g, hg, g1, g2⟩ := (hE K F D u s _ _ _ (C.q e.1 e.2)).1 fun g hg => (h g (sub _ _ hg)).2.2
      rw [← a, g1, g2]; exact C.dim_sub_order_of_edge he (sub _ _ hg) (g1 ▸ n))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      rintro (⟨R, h1, h2⟩ | ⟨v, hvProp5, to_absolute_value_apply, h1, h2, h3⟩)
      · exact (hPartA K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).1
          ⟨R, h1, fun g hg => ⟨(h2 g hg).1, (h2 g hg).2.1, (h2 g hg).2.2.2⟩⟩
      · simpa using hPartB K F D u s _ _ v 0 1 7 hvProp5 (by norm_num) (by norm_num) (by simpa using h1)
          (fun g => (h2 g).1) (f v hvProp5 to_absolute_value_apply) fun g hg => h3 g (sub _ _ hg))
    (e0 := ⟨_, d0⟩) (hSFirst _ _) trivial
  have hSBase := fun x => hS K F D u s _ _ _ (s0 x) (C.S x).generatorPencil2 (hq x)
  have hRadiusEqX : ∀ x, pairingGrowth D (C.S x).projectedUnitValuation (C.S x).δ0 u = X := fun x => by
    obtain ⟨d⟩ := C.nonempty_dir s hB x
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).projectedUnitValuation _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    exact eq_of_dim_eq_of_valuation_order_eq4 (hSBase x).1 hXNeZero ((rc x d).symm.trans (congrArg size2 (hX ⟨x, d⟩))) (by rw [g1, (C.S x).real2, hXOrdZero])
  have hTwoEqZ : ∀ x, (C.S x).projectedUnitValuation 2 = Z := fun x => by
    obtain ⟨d⟩ := C.nonempty_dir s hB x
    exact eq_of_dim_eq_of_valuation_order_eq4 (by simpa using hTwoNeZero) hZNeZero (((C.S x).size d 2).symm.trans (congrArg size2 (hZMax ⟨x, d⟩)))
      (by rw [(C.S x).real2, hZOrdZero])
  set τ := Z ^ 49 * X with hτ
  have hTauNeZero : τ ≠ 0 := mul_ne_zero (pow_ne_zero _ hZNeZero) hXNeZero
  have hTauOrdZero : secondaryOrder τ = 0 := by rw [valuation_order_mul29 (pow_ne_zero _ hZNeZero) hXNeZero, valuation_order_pow16 hZNeZero, hZOrdZero, hXOrdZero]; simp
  have hDimLt3 : size2 τ < size2 X := by
    have := s0 C.root
    rw [hTwoEqZ, lt_iff_dim_lt_or_eq_and_order_gt hZNeZero one_ne_zero, hZOrdZero, valuation_order_one5, dim_one17] at this
    rw [dim_mul23 (pow_ne_zero _ hZNeZero) hXNeZero, dim_pow hZNeZero]
    rcases this with h | h
    · push_cast; linarith
    · exact absurd h.2 (lt_irrefl _)
  let val := fun k (e : Σ x, (C.S x).Dir) => to_absolute_value_apply D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) (C.q e.1 e.2) u k
  have form : ∀ k x d, ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧
      IsAdmissibleAuxiliaryValue D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ σ) E ∧ val k ⟨x, d⟩ = nu2 ((C.S x).w d) (u ∘ σ) E := by
    intro k x d
    obtain ⟨σ, E, h⟩ := (hN K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1 k
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧
      IsAdmissibleAuxiliaryValue D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), h⟩
    exact ⟨_, _, h'.choose_spec.1, h'.choose_spec.2, dif_pos h'⟩
  have vle : ∀ k e, val k e ≤ X := fun k ⟨x, d⟩ => by
    obtain ⟨σ, E, -, h, e⟩ := form k x d
    rw [e, ← hX ⟨x, d⟩, ← (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2.1 σ]
    exact ((hN K F D _ (s.comp_perm σ) _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2 E h).1
  have v2 : ∀ k e e', C.Edge e e' → val k e ≠ 0 →
      val k e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ size2 (val k e') = size2 (val k e) - l * secondaryOrder (val k e) := fun k e e' he n => by
    obtain ⟨a, a', l, -, h⟩ := C.edge e e' he
    rcases (hE K F D u s _ _ _ _).2.2 (fun g hg => (h g hg).2.2) k with z | ⟨g, hg, g1, g2⟩
    · exact absurd z.1 n
    · simp only [val] at n ⊢
      rw [← a, ← a', g1, g2]; exact C.dim_sub_order_of_edge he hg (g1 ▸ n)
  have v3 : ∀ k e, (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (val k e) := fun k e => (C.kinds e.1 e.2).imp_right <| by
    rintro (h | h)
    · exact (hPartA K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).2 h k
    · rcases eq_or_ne (val k e) 0 with z | n
      · rw [z]; simp [secondaryOrder]
      · exact (hUnit K F D u s _ _ _ (bs _) (hq _) (C.frob _) f e.2 k h n).1
  have hValConstant : ∀ k e, val k e ≠ 0 → size2 τ < size2 (val k e) → ∃ Y, Y ≠ 0 ∧ secondaryOrder Y = 0 ∧ ∀ e, val k e = Y := by
    intro k e n c
    refine C.max (val k) (size2 τ < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n c => ?_) (v2 k) (v3 k) n c
    obtain ⟨scaleUnit, hStandardEnv, hTraceLift, h0⟩ := (hN K F D u s _ _ _ (s0 x) (C.S x).generatorPencil2 (hq x)).1 k
    set a := (∏ i, u i) ^ 2 / u k
    have hValForm : ∀ d, ∃ E, val k ⟨x, d⟩ = (C.S x).w d ((a * E ^ 7) ^ 7) ∧
        ((C.S x).projectedUnitValuation a * (C.S x).projectedUnitValuation (hStandardEnv - E) ^ 7) ^ 7 ≤ τ := fun d => by
      obtain ⟨σ, E, hSigmaEq, h, e⟩ := form k x d
      have := hA K F D _ (s.comp_perm scaleUnit) _ _ _ (bs x) (hq x) (C.frob x) d (scaleUnit⁻¹ * σ) hStandardEnv E (by simp [hSigmaEq, ← hTraceLift]) h0
        (by convert h using 1; ext; simp)
      rw [nu_comp_perm_eq, hTraceLift, (hSBase x).2.1, hTwoEqZ, hRadiusEqX] at this
      exact ⟨E, by rw [e, nu_comp_perm_eq, hSigmaEq]; simp [a], this⟩
    obtain ⟨E, e, le⟩ := hValForm d
    have lt : τ < ((C.S x).projectedUnitValuation a * (C.S x).projectedUnitValuation E ^ 7) ^ 7 := by
      rw [e] at n c
      rw [← map_pow, ← map_mul, ← map_pow, lt_iff_dim_lt_or_eq_and_order_gt hTauNeZero (by simpa using n)]
      exact .inl ((C.S x).size d _ ▸ c)
    rw [← (C.S x).projectedUnitValuation.map_eq_of_sub_lt (lt_of_mul_seventh_pow_seventh_lt (le.trans_lt lt))] at lt
    have all : ∀ d', val k ⟨x, d'⟩ = (C.S x).w d' ((a * hStandardEnv ^ 7) ^ 7) := fun d' => by
      obtain ⟨E', e', le'⟩ := hValForm d'
      have := DirectionalValuationSystem.direction_lt_of_base_lt9 (C.S x) d' (lt_of_mul_seventh_pow_seventh_lt (le'.trans_lt lt))
      rw [Valuation.map_sub_swap] at this
      rw [e']; simp only [map_pow, map_mul, ((C.S x).w d').map_eq_of_sub_lt this]
    simp only [all] at n ⊢
    exact ⟨fun d' => ⟨by simpa using n, by simp only [(C.S x).size]⟩,
      fun h => eq_zero_of_nonneg_of_finsum_nonpos ((C.S x).fin _) h ((C.S x).sum _).le⟩
  have low : ∀ k, (∀ e, val k e ≠ 0 → size2 (val k e) ≤ size2 τ) → ∀ e, val k e ≤ τ := fun k h e => by
    rcases eq_or_ne (val k e) 0 with z | n
    · rw [z]; exact zero_le'
    rw [le_iff_dim_lt_or_eq_and_order_ge2 n hTauNeZero, hTauOrdZero]
    refine (h e n).lt_or_eq.imp_right fun c => ⟨c, (v3 k e).elim (fun ⟨e', he⟩ => ?_) id⟩
    obtain ⟨n', l, hl, el⟩ := v2 k e e' he n
    have := h e' n'
    have : (0 : ℝ) ≤ secondaryOrder (val k e) := by nlinarith
    exact_mod_cast this
  refine ⟨⟨{k | ∀ e, val k e = X}, ⟨X, hRadiusEqX⟩, fun x => ⟨fun d => (congrArg secondaryOrder (hX ⟨x, d⟩)).trans hXOrdZero, fun k d =>
    ⟨fun h => (h ⟨x, d⟩).trans (hRadiusEqX x).symm, fun h => ?_⟩⟩⟩, ?_⟩
  · rw [hRadiusEqX]
    by_cases c : ∀ e, val k e ≠ 0 → size2 (val k e) ≤ size2 τ
    · exact ⟨τ, hTauOrdZero, low k c ⟨x, d⟩, (lt_iff_dim_lt_or_eq_and_order_gt hTauNeZero hXNeZero).2 (.inl hDimLt3)⟩
    · push_neg at c
      obtain ⟨e, n, c⟩ := c
      obtain ⟨Y, -, hYOrder, hY⟩ := hValConstant k e n c
      exact ⟨Y, hYOrder, (hY ⟨x, d⟩).le, lt_of_le_of_ne (hY e ▸ vle k e) fun z => h fun e => (hY e).trans z⟩
  · by_cases c : ∀ k e, val k e ≠ 0 → size2 (val k e) ≤ size2 τ
    · refine .inr fun x d k => ?_
      rw [show (C.S x).w d 2 = Z from hZMax ⟨x, d⟩, show pairingGrowth D ((C.S x).w d) ((C.S x).δ d) u = X from hX ⟨x, d⟩]
      exact low k (c k) ⟨x, d⟩
    · push_neg at c
      obtain ⟨k, e, n, c⟩ := c
      obtain ⟨Y, hYNeZero, hYOrder, hY⟩ := hValConstant k e n c
      exact .inl fun x d h => (hUnit K F D u s _ _ _ (bs _) (hq _) (C.frob _) f d k h
        (fun z => hYNeZero ((hY ⟨x, d⟩).symm.trans z))).2 ((congrArg secondaryOrder (hY ⟨x, d⟩)).trans hYOrder)

end ArithmeticCore.DiophantineExamples
