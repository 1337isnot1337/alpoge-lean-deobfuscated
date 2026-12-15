/- Reading edition
Tracks correction values of sorted quadruples along atlas edges, proving dimension shift
relations, constancy on chains and symmetric maximizers, and combines these size bounds to
derive the edge stability contradiction.
-/

import P.Arithmetic.Q.QuadrilateralProofDependencies

noncomputable section

namespace ArithmeticCore.QuadrilateralBound

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples
open Equiv

namespace EdgeStability

section
theorem le_iff_dim_lt_or_dim_eq_and_order_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a ≤ b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b ≤ secondaryOrder
    a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
      WithZero.coe_le_coe,
    neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem eq_of_dim_eq_of_order_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : size2 a = size2 b) (h' : secondaryOrder a = secondaryOrder b) : a = b :=
  le_antisymm ((le_iff_dim_lt_or_dim_eq_and_order_le ha hb).2 (.inr ⟨h, h'.ge⟩)) ((le_iff_dim_lt_or_dim_eq_and_order_le hb ha).2 (.inr ⟨h.symm, h'.le⟩))

theorem lt_iff_dim_lt_or_order_gt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : a < b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b < secondaryOrder
    a) := by
  rw [← not_le, le_iff_dim_lt_or_dim_eq_and_order_le hb ha]
  constructor
  · intro h
    rcases lt_trichotomy (size2 a) (size2 b) with c | c | c
    · exact .inl c
    · exact .inr ⟨c, not_le.1 fun e => h (.inr ⟨c.symm, e⟩)⟩
    · exact (h (.inl c)).elim
  · rintro (c | ⟨c, e⟩) (f | ⟨f, g⟩) <;> first | linarith | omega

theorem dim_mul18 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, size2, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  rfl

theorem valuationOrder_mul3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [← WithZero.coe_mul, secondaryOrder, WithZero.coe_ne_zero, dif_neg, not_false_eq_true,
      WithZero.unzero_coe]
  exact neg_add _ _

theorem dim_one13 : size2 1 = 0 := by have := dim_mul18 one_ne_zero one_ne_zero; simp at this; exact this
theorem valuationOrder_one3 : secondaryOrder 1 = 0 := by have := valuationOrder_mul3 one_ne_zero one_ne_zero; simp at this; exact this
theorem dim_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one13]
  | succ n h => rw [pow_succ, dim_mul18 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem valuationOrder_pow2 {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => simp [valuationOrder_one3]
  | succ n h => rw [pow_succ, valuationOrder_mul3 (pow_ne_zero _ ha) ha, h]; push_cast; ring
theorem exists_unit_with_dim (r : ℝ) : ∃ Y : Γ, Y ≠ 0 ∧ size2 Y = r ∧ secondaryOrder Y = 0 :=
  ⟨((Multiplicative.ofAdd (toLex (r, 0)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, by
      simp [size2], by simp [secondaryOrder]⟩

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem boundedProducts_finite (N : ℕ) (L : List F) : (boundedLaurentProducts N L).Finite := by
  have h : {e : Fin L.length → ℤ | ∀ i, e i ∈ Set.Icc (-(N : ℤ)) N}.Finite :=
    Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (h.image fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

theorem mem_combos_of_mem {N : ℕ} (hN : 0 < N) {L : List F} {a : F} (ha : a ∈ L) : a ∈ boundedLaurentProducts N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  refine ⟨fun t => if t = i then 1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp; omega
  · rw [Finset.prod_eq_single i] <;> simp +contextual

theorem div_mem_combos_of_mem {N : ℕ} (hN : 0 < N) {L : List F} {a b : F} (ha : a ∈ L) (hb : b ∈ L) (h0 : b
    ≠ 0) :
    a / b ∈ boundedLaurentProducts N L := by
  obtain ⟨i, rfl⟩ := List.get_of_mem ha
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  by_cases h : i = j
  · subst h; exact ⟨0, fun t => by simp, by rw [div_self h0]; simp⟩
  refine ⟨fun t => if t = i then 1 else if t = j then -1 else 0, fun t => ?_, ?_⟩
  · dsimp only; split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul i j h] <;> simp +contextual [Ne.symm h, div_eq_mul_inv]

theorem baseSet_finite (u : Fin 4 → F) : (DiophantineExamples.base_proof u).Finite :=
  ((Set.finite_range u).union (Set.finite_range fun c : Fin 4 × Fin 4 => u c.1 + u c.2)).subset <|
      by
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    exacts [.inl ⟨i, rfl⟩, .inr ⟨(i, j), rfl⟩]

theorem mem_coneGenerators (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ DiophantineExamples.comparisonList
    D δ u := by
  unfold DiophantineExamples.comparisonList
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨i,
      rfl⟩)))

theorem second_joint_eq_of_pairing_agree {D : Derivation K F F} {δ : F → F} {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {w v :
    Valuation F Γ}
    (h : ∀ g ∈ DiophantineExamples.pairing_radical_bound D δ u, secondaryOrder (w g) = secondaryOrder (v g) ∧ (w g ≤ 1 → v g ≤ 1)) (i : Fin 4) : normalizedCoordOrder w u i
        = normalizedCoordOrder v u i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hWitness : n746359 v u = v (u j) := by
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (f := fun i => v (u i))
        (Finset.mem_univ j))
    have h1 := (h _ (div_mem_combos_of_mem (by norm_num) (mem_coneGenerators D δ u k) (mem_coneGenerators D δ u j) (hu
        j))).2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu j])), div_le_one₀ (zero_lt_iff.2
        (by simp [hu j]))] at h1
    exact h1 (hj ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k))
  have e := fun k => (h _ (mem_combos_of_mem (by norm_num) (mem_coneGenerators D δ u k))).1
  unfold normalizedCoordOrder
  rw [hWitness, show n746359 w u = w (u j) from hj, e, e]

variable {D : Derivation K F F}

theorem directional_lt_of_base_lt {p : ℕ} (S : DirectionalValuationSystem p K F D) (d : S.Dir) {g h : F} (H : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g
    < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lt_iff_dim_lt_or_order_gt (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.real2, S.real2]; exact lt_irrefl _)

theorem finsum_nonneg_eq_zero {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ᶠ
    i, f i ≤ 0)
    (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T)

theorem induction_on_edges (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x)
    (y : C.V) :
    P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem edge_values_eq_constant_unit (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (size2 (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ size2 (val ⟨x, d'⟩) =
        size2 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ secondaryOrder (val ⟨x, d'⟩)) → ∀ d', secondaryOrder (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ size2 (val e') = size2 (val e) -
        l * secondaryOrder (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (val e)) {e0} (n0 : val e0 ≠ 0) (prodB : b (size2 (val e0))) :
    ∃ Y, Y ≠ 0 ∧ secondaryOrder Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (size2 (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then size2 (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (size2 (val ⟨x, d⟩)) → m x = size2 (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, valuation_second_log_deriv_diff_eq_one⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, prodB⟩
  rw [hm x0 d0 n1 valuation_second_log_deriv_diff_eq_one] at hx
  set M := size2 (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ size2 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ size2 (val ⟨x, d⟩) = M ∧ secondaryOrder (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ valuation_second_log_deriv_diff_eq_one)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (secondaryOrder (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < size2 (val e') := by rw [el, (p d').2, c]; nlinarith
      have scaleK := hb _ _ valuation_second_log_deriv_diff_eq_one lt.le
      exact absurd (hm e'.1 e'.2 n' scaleK ▸ hx e'.1 ⟨e'.2, n', scaleK⟩) (not_le.2 lt)
    · exact h
  have all := induction_on_edges C (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ size2 (val ⟨x, d⟩) = M) (fun e e' he h =>
      by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show secondaryOrder (val e) = 0 from o, show size2 (val e) = M from c]; simp⟩) ⟨d0,
        n1, rfl⟩
  have hUnitPoint := (top _ (all x0) d0).2.2
  exact ⟨_, n1, hUnitPoint, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; eq_of_dim_eq_of_order_eq n n1 c (o.trans
      hUnitPoint.symm)⟩

theorem edge_preserves_nonzero_dim_shift {e e'} (he : C.Edge e e') {g : F} (hg : g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n : (C.S e.1).w e.2 g ≠ 0) : (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      size2 ((C.S e'.1).w e'.2 g) = size2 ((C.S e.1).w e.2 g) - l * secondaryOrder ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩

theorem matchedBasic_comp_perm {u : Fin 4 → F} (s : DiophantineExamples.NondegenerateSolution D u) (σ : Equiv.Perm (Fin 4)) : DiophantineExamples.NondegenerateSolution D (u ∘ σ)
    where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  exists_nondegenerate_index := have ⟨i, j, h⟩ := s.exists_nondegenerate_index; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem dir_nonempty_of_matched {u : Fin 4 → F} (s : DiophantineExamples.NondegenerateSolution D u) (hB : DiophantineExamples.base_proof u ⊆ B) (x : C.V) : Nonempty
    (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.exists_nondegenerate_index
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  induction_on_edges C (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem nu_comp_perm (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    nu2 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold nu2
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring
end

theorem base_eq_max_iff_directional_maximal {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : DirectionalValuationSystem 2 K F D) (hS : ¬ HasNonconstantReduction u S) (d : S.Dir)
    (k : Fin 4) : S.projectedUnitValuation (u k) = n746359 S.projectedUnitValuation u ↔ ∀ m, S.w d (u m) ≤ S.w d (u k) := by
  have h1 : ∀ c : K, S.projectedUnitValuation (algebraMap K F c) ≤ 1 → S.w d (algebraMap K F c) ≤ 1 := by
    intro c h
    rcases eq_or_ne (algebraMap K F c) 0 with h0 | h0
    · simp [h0]
    have n0 : S.projectedUnitValuation (algebraMap K F c) ≠ 0 := by simpa using h0
    have nd : S.w d (algebraMap K F c) ≠ 0 := by simpa using h0
    rw [le_iff_dim_lt_or_dim_eq_and_order_le n0 one_ne_zero] at h
    rw [le_iff_dim_lt_or_dim_eq_and_order_le nd one_ne_zero, S.size, S.const, valuationOrder_one3]
    rcases h with h | h
    · exact .inl h
    · exact .inr ⟨h.1, le_rfl⟩
  have h2 : ∀ g, S.projectedUnitValuation g < 1 → S.w d g < 1 := fun g h => by
    simpa using directional_lt_of_base_lt S d (g := g) (h := 1) (by simpa using h)
  have hle : ∀ m, S.projectedUnitValuation (u m) ≤ n746359 S.projectedUnitValuation u := fun m =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ m)
  have pos : ∀ m, 0 < S.w d (u m) := fun m => zero_lt_iff.2 (by simpa using hu m)
  unfold HasNonconstantReduction at hS
  push Not at hS
  constructor
  · intro hk m
    by_cases hm : S.projectedUnitValuation (u m) = n746359 S.projectedUnitValuation u
    · obtain ⟨c, hc⟩ := hS k m hk
      have g1 : S.projectedUnitValuation (u m / u k) = 1 := by
        rw [map_div₀, hm, hk, div_self]
        rw [← hk]; simpa using hu k
      have c1 : S.projectedUnitValuation (algebraMap K F c) ≤ 1 := by
        have := S.projectedUnitValuation.map_sub (u m / u k) (u m / u k - algebraMap K F c)
        rw [sub_sub_cancel, g1] at this
        exact this.trans (max_le le_rfl hc.le)
      have := S.w d |>.map_add (u m / u k - algebraMap K F c) (algebraMap K F c)
      rw [sub_add_cancel] at this
      have h3 := this.trans (max_le (h2 _ hc).le (h1 c c1))
      rwa [map_div₀, div_le_one₀ (pos k)] at h3
    · have lt : S.projectedUnitValuation (u m) < S.projectedUnitValuation (u k) := hk ▸ lt_of_le_of_ne (hle m) hm
      exact (directional_lt_of_base_lt S d lt).le
  · intro h
    by_contra hk
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.projectedUnitValuation (u i)
    have lt : S.projectedUnitValuation (u k) < S.projectedUnitValuation (u i) := by
      have : S.projectedUnitValuation (u i) = n746359 S.projectedUnitValuation u := hi.symm
      exact this ▸ lt_of_le_of_ne (hle k) hk
    exact absurd (h i) (not_le.2 (directional_lt_of_base_lt S d lt))

theorem exists_labelSymmetric_vertex {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) {B : Set F} (hB : fourthPowerBaseSet D u ⊆ B)
    (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) : ∃ x, HasNonconstantReduction u (C.S x) := by
  by_contra hno
  push Not at hno
  have hu := hs.ne
  have hmem : ∀ (δ : F → F) (m k : Fin 4), u m / u k ∈ fourthPowerComparisonSet D δ u := fun δ m k =>
    div_mem_combos_of_mem (by norm_num) (List.mem_append_left _ (mem_coneGenerators D δ u m))
      (List.mem_append_left _ (mem_coneGenerators D δ u k)) (hu k)
  have conv : ∀ (w : Valuation F Γ) (m k : Fin 4), w (u m / u k) ≤ 1 ↔ w (u m) ≤ w (u k) :=
    fun w m k => by rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hu k))]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => (C.S C.root).projectedUnitValuation (u i)
  have top : ∀ x, (C.S x).projectedUnitValuation (u i) = n746359 (C.S x).projectedUnitValuation u := by
    intro x
    refine induction_on_edges C (fun x => (C.S x).projectedUnitValuation (u i) = n746359 (C.S x).projectedUnitValuation u) (fun e e' he h => ?_)
      (x := C.root) hi.symm x
    obtain ⟨-, -, len, -, H⟩ := C.edge e e' he
    have a := (base_eq_max_iff_directional_maximal hu _ (hno e.1) e.2 i).1 h
    refine (base_eq_max_iff_directional_maximal hu _ (hno e'.1) e'.2 i).2 fun m => ?_
    exact (conv _ m i).1 (((H _ (hmem _ m i)).2.2).1 ((conv _ m i).2 (a m)))
  have hD : ∀ m, D (u i / u m) = 0 := by
    intro m
    by_contra hD
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl (.inl ⟨i, rfl⟩))) _ (hB (.inl (.inl ⟨m, rfl⟩))) hD
    exact absurd ((base_eq_max_iff_directional_maximal hu _ (hno x) d i).1 (top x) m) (not_le.2 lt)
  obtain ⟨a, b, hab⟩ := hs.exists_nondegenerate_index
  apply hab
  have e : u a / u b = (u i / u b) / (u i / u a) := by
    have := hu a; have := hu b; have := hu i; field_simp
  rw [e, Derivation.leibniz_div, hD, hD]
  simp

theorem shift_relation_mul {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ secondaryOrder a' = -secondaryOrder a ∧ size2 a' = size2 a - len * secondaryOrder a)
    (hb : (b = 0 ↔ b' = 0) ∧ secondaryOrder b' = -secondaryOrder b ∧ size2 b' = size2 b - len * secondaryOrder b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ secondaryOrder (a' * b') = -secondaryOrder (a * b) ∧
      size2 (a' * b') = size2 (a * b) - len * secondaryOrder (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have hAtZero : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 hAtZero
    rw [e1, e2]
    simp [secondaryOrder, size2]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have nonzero2 : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' nonzero2)⟩, ?_, ?_⟩
    · rw [valuationOrder_mul3 na' nonzero2, valuationOrder_mul3 h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [dim_mul18 na' nonzero2, dim_mul18 h0.1 h0.2, valuationOrder_mul3 h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem shift_relation_pow {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ secondaryOrder a' = -secondaryOrder a ∧ size2 a' = size2 a - len * secondaryOrder a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ secondaryOrder (a' ^ n) = -secondaryOrder (a ^ n) ∧
      size2 (a' ^ n) = size2 (a ^ n) - len * secondaryOrder (a ^ n) := by
  induction n with
  | zero => simp [valuationOrder_one3, dim_one13]
  | succ n ih => rw [pow_succ, pow_succ]; exact shift_relation_mul ih ha

theorem shift_relation_div {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ secondaryOrder a' = -secondaryOrder a ∧ size2 a' = size2 a - len * secondaryOrder a)
    (hb : (b = 0 ↔ b' = 0) ∧ secondaryOrder b' = -secondaryOrder b ∧ size2 b' = size2 b - len * secondaryOrder b) (nb : b ≠ 0) :
    (a / b = 0 ↔ a' / b' = 0) ∧ secondaryOrder (a' / b') = -secondaryOrder (a / b) ∧
      size2 (a' / b') = size2 (a / b) - len * secondaryOrder (a / b) := by
  have nonzero2 : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → secondaryOrder c⁻¹ = -secondaryOrder c ∧ size2 c⁻¹ = -size2 c := fun c hc => by
    have h1 := valuationOrder_mul3 (inv_ne_zero hc) hc
    have h2 := dim_mul18 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, valuationOrder_one3] at h1
    rw [inv_mul_cancel₀ hc, dim_one13] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ secondaryOrder b'⁻¹ = -secondaryOrder b⁻¹ ∧
      size2 b'⁻¹ = size2 b⁻¹ - len * secondaryOrder b⁻¹ := by
    refine ⟨by simp [nb, nonzero2], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' nonzero2).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' nonzero2).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact shift_relation_mul ha hi

theorem correctionValue_shift_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ fourthPowerComparisonSet D δ u, secondaryOrder (w' g) = -secondaryOrder (w g) ∧
      size2 (w' g) = size2 (w g) - len * secondaryOrder (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, swapPairs3 u]) :
    secondaryOrder (orderedDeltaFourthPowerValue D w' δ b) = -secondaryOrder (orderedDeltaFourthPowerValue D w δ b) ∧
      size2 (orderedDeltaFourthPowerValue D w' δ b) = size2 (orderedDeltaFourthPowerValue D w δ b) - len * secondaryOrder (orderedDeltaFourthPowerValue D w δ b) := by
  have G : ∀ g ∈ fourthPowerComparisonSet D δ u, (w g = 0 ↔ w' g = 0) ∧ secondaryOrder (w' g) = -secondaryOrder (w g) ∧
      size2 (w' g) = size2 (w g) - len * secondaryOrder (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ fourthPowerComparisonSet D δ u := fun i =>
    mem_combos_of_mem (by norm_num) (List.mem_append_left _ (mem_coneGenerators D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (div_mem_combos_of_mem (by norm_num) (List.mem_append_left _ (mem_coneGenerators D δ u j))
      (List.mem_append_left _ (mem_coneGenerators D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  have hB : ∀ i j, w (u i) ≤ w (u j) ↔ w' (u i) ≤ w' (u j) := fun i j => by
    rw [← not_lt, ← not_lt, hA]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [swapPairs3, Equiv.swap_apply_def]
  have hRangeAux6 : reindex_eq_ordered_or_swapped w (u ∘ ρ) = reindex_eq_ordered_or_swapped w' (u ∘ ρ) := by
    simp only [reindex_eq_ordered_or_swapped, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), reindex_eq_ordered_or_swapped w (u ∘ ρ) = u ∘ τ := by
    unfold reindex_eq_ordered_or_swapped
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  unfold orderedDeltaFourthPowerValue
  rw [← hRangeAux6, hτ]
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w ((u ∘ τ) i)
  have hn : n746359 w (u ∘ τ) = w (u (τ k)) := hk
  have hn' : n746359 w' (u ∘ τ) = w' (u (τ k)) :=
    le_antisymm (Finset.sup_le fun i _ => (hB _ _).1
      (hk ▸ Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ i)))
      (Finset.le_sup (f := fun i => w' ((u ∘ τ) i)) (Finset.mem_univ k))
  have my : ∀ c ∈ ({1 / 7, 0} : Set F), mixedQuadraticCorrection D δ (u ∘ τ) c ∈ fourthPowerComparisonSet D δ u := fun c hc => by
    refine mem_combos_of_mem (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2
      ⟨⇑τ, by simp, ?_⟩))
    rcases hc with rfl | rfl <;> simp
  unfold hTripleLeQuadruple
  rw [hn, hn']
  simp only [Function.comp_apply, map_mul, map_pow, hA]
  have gy := G _ (my (if w' (u (τ 0)) < w' (u (τ 1)) then 1 / 7 else 0) (by split_ifs <;> simp))
  have r := shift_relation_div (shift_relation_mul (shift_relation_mul (G _ (mu (τ 0)))
    (G _ (mu (τ 1)))) (shift_relation_pow gy 4)) (shift_relation_pow (G _ (mu (τ k))) 2)
    (pow_ne_zero _ (by simp [hs.ne]))
  exact ⟨r.2.1, r.2.2⟩

theorem edge_correctionValue_shift {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) {B : Set F}
    (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e') :
    ∃ len : ℝ, 0 < len ∧ ∀ b ∈ [u, swapPairs3 u],
      secondaryOrder (orderedDeltaFourthPowerValue D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = -secondaryOrder (orderedDeltaFourthPowerValue D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) ∧
      size2 (orderedDeltaFourthPowerValue D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b) = size2 (orderedDeltaFourthPowerValue D ((C.S e.1).w e.2) ((C.S e.1).δ
               e.2) b) - len * secondaryOrder (orderedDeltaFourthPowerValue D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  refine ⟨len, hlen, fun b hb => ?_⟩
  rw [← hδ]
  exact correctionValue_shift_relation hs _ _ _ len (fun g hg => H g hg) b hb

theorem sortPairs_swapHalves_comm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    reindex_eq_ordered_or_swapped w (swapPairs3 u) = swapPairs3 (reindex_eq_ordered_or_swapped w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [reindex_eq_ordered_or_swapped, swapPairs3, h1, h2, Equiv.swap_apply_def]

theorem correction_order_nonneg_of_subalgebra {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (w : Valuation F Γ) (δ : F → F)
    (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R ∧ 0 ≤ secondaryOrder (w g)) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) : 0 ≤ secondaryOrder (hTripleLeQuadruple D w δ s) := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2 : (2 : F) ∈ R := by have := hc 2; rwa [map_ofNat] at this
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have hDivEq2 : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, logDeriv2 D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (hDivEq2 i j).1).1 (hDivEq2 i j).2
  have htA : normalizedLogDerivRatio D s ∈ R := hd _ _ (hom 0 1) hl
  have hValMem2 : normalizedHalfSymbol D δ s ∈ R := by
    have a := hDivEq2 0 1
    have b := hDivEq2 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2.1 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2.1 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  have hyc : ∀ c : F, c ∈ R → mixedQuadraticCorrection D δ s c ∈ R := fun c hc' => by
    have b := hDivEq2 1 3
    exact R.add_mem (R.sub_mem (hR _ htA).2.1 (hd _ _ (R.mul_mem (hd _ _ (hR _ b.1).2.1 b.2)
      (hR _ htA).1) hl)) (R.mul_mem (R.mul_mem (R.mul_mem hc' htA) h2) hValMem2)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (s i)
  unfold hTripleLeQuadruple
  rw [show n746359 w s = w (s j) from hj, ← map_pow, ← map_div₀]
  refine (hR _ (hd _ _ (R.mul_mem (R.mul_mem (hs 0).1 (hs 1).1) (R.pow_mem (hyc _ ?_) 4)) ?_)).2.2
  · split_ifs
    · have := hc (1 / 7); rwa [map_div₀, map_one, map_ofNat] at this
    · exact R.zero_mem
  · rw [← inv_pow]; exact R.pow_mem (hs j).2 2

theorem leaf_correctionValue_order_nonneg {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (hu : AtNormalizedPlaces K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : fourthPowerBaseSet D u ⊆ B) (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) {L Θ : Γ}
    (hN : ∀ x, UniformValuationHypotheses u (C.S x) L Θ) (hDataZ : ∀ x, UniformFourthPowerBound u (C.S x) Θ) (hEZ : DirectionalOrderEstimates) (x : C.V) (d : (C.S
        x).Dir)
    (hd : ¬ ∃ e', C.Edge ⟨x, d⟩ e') : ∀ b ∈ [u, swapPairs3 u], 0 ≤ secondaryOrder (orderedDeltaFourthPowerValue D ((C.S x).w d) ((C.S x).δ d)
        b) := by
  intro b hb
  have hb' : b = u ∨ b = swapPairs3 u := by simpa using hb
  rcases C.kinds x d with h | h | h
  · exact absurd h hd
  · obtain ⟨R, hB', hR⟩ := h
    have hlist : ∀ i, ∃ k, b i = u k := fun i => by
      rcases hb' with rfl | rfl
      · exact ⟨i, rfl⟩
      · fin_cases i
        exacts [⟨2, by simp [swapPairs3]⟩, ⟨3, by simp [swapPairs3]⟩, ⟨0, by simp [swapPairs3]⟩,
          ⟨1, by simp [swapPairs3]⟩]
    have hRangeAux6 : ∀ i, ∃ k, reindex_eq_ordered_or_swapped ((C.S x).w d) b i = u k := fun i => by
      simp only [reindex_eq_ordered_or_swapped, Function.comp_apply]; exact hlist _
    have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
      hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
    obtain ⟨a, ha⟩ := hRangeAux6 1
    obtain ⟨c, hc⟩ := hRangeAux6 3
    have hl : lam D (reindex_eq_ordered_or_swapped ((C.S x).w d) b) = logDeriv2 D (u a / u c) := by unfold lam; rw [ha, hc]
    refine correction_order_nonneg_of_subalgebra R _ _ (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1, (hR g hg).2.2.2⟩) _
      (fun i => ?_) ?_
    · obtain ⟨k, hk⟩ := hRangeAux6 i; rw [hk]; exact hu' k
    · rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2
  · have h2 := hEZ K F D u hs (C.S x) L Θ (hN x) hu d (C.q x d) h
    unfold orderedDeltaFourthPowerValue
    rcases hb' with rfl | rfl
    · exact (h2 _ (by simp)).2.1
    · rw [sortPairs_swapHalves_comm]; exact (h2 _ (by simp)).2.1

theorem two_ne_zero_of_charZero {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem order_base_div_maxSq_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (g : F) (a : Fin 4 → F) : secondaryOrder (S.projectedUnitValuation g / n746359 S.projectedUnitValuation a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => S.projectedUnitValuation (a i)
  unfold n746359
  rw [hi, ← map_pow, ← map_div₀]
  exact S.real2 _

theorem order_coordFunction_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (u : Fin 4 → F) : secondaryOrder (maxSwappedBound D S.projectedUnitValuation S.δ0 u) = 0 := by
  unfold maxSwappedBound
  rcases max_choice (orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 u) (orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 (swapPairs3 u)) with h | h <;> rw [h] <;>
    · unfold orderedDeltaFourthPowerValue hTripleLeQuadruple; exact order_base_div_maxSq_eq_zero S _ _

theorem dim_le_dim_max {a Y : Γ} (ha : a ≠ 0) : size2 a ≤ size2 (max a Y) := by
  have hm : max a Y ≠ 0 := ((zero_lt_iff.2 ha).trans_le (le_max_left _ _)).ne'
  rcases (le_iff_dim_lt_or_dim_eq_and_order_le ha hm).1 (le_max_left _ _) with h | h
  · exact h.le
  · exact h.1.le

theorem base_two_constant_across_vertices {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u)
    (y z : C.V) : (C.S y).projectedUnitValuation 2 = (C.S z).projectedUnitValuation 2 := by
  have h2 := two_ne_zero_of_charZero (K := K) (F := F)
  have hc : ∀ x d, secondaryOrder ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine induction_on_edges C (fun x => (C.S x).projectedUnitValuation 2 = (C.S z).projectedUnitValuation 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ fourthPowerComparisonSet D ((C.S e.1).δ e.2) u := by
    unfold fourthPowerComparisonSet
    exact mem_combos_of_mem (by norm_num) (List.mem_append_left _ (by unfold DiophantineExamples.comparisonList; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := edge_preserves_nonzero_dim_shift C he hm n
  rw [← h]
  refine eq_of_dim_eq_of_order_eq (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).real2, (C.S _).real2])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp


theorem maximizer_satisfies_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (hu : AtNormalizedPlaces K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : fourthPowerBaseSet D u ⊆ B) (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) {L Θ : Γ}
    (hN : ∀ x, UniformValuationHypotheses u (C.S x) L Θ) (hDataZ : ∀ x, UniformFourthPowerBound u (C.S x) Θ) (hNonneg10 : TruncatedValuationStability) (hEZ : DirectionalOrderEstimates) (x : C.V)
    (hx : ∀ y, maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u ≤ maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u) : DeltaMaximumBounds u (C.S x) Θ := by
  have h2 := two_ne_zero_of_charZero (K := K) (F := F)
  have hw := base_two_constant_across_vertices C
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have hT0 : (C.S x).projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using h2)) (pow_ne_zero _ hΘ)
  have hySpec3 : ∀ y, (C.S y).projectedUnitValuation 2 ^ 4 * Θ ^ 2 = (C.S x).projectedUnitValuation 2 ^ 4 * Θ ^ 2 := fun y => by rw [hw y x]
  obtain ⟨z, hz⟩ := exists_labelSymmetric_vertex hs hB C
  have hTLower : (C.S x).projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u :=
    (hySpec3 z).symm.le.trans (((hNonneg10 K F D u hs (C.S z) L Θ (hN z) (hDataZ z)).1 hz).trans (hx z))
  have hMBound : maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u ≠ 0 := ((zero_lt_iff.2 hT0).trans_le hTLower).ne'
  have hZero4 := order_coordFunction_eq_zero (C.S x) u
  have key : ∀ y, ∃ Y : Γ, Y ≠ 0 ∧ ∀ d, ∀ b ∈ [u, swapPairs3 u],
      size2 (max (orderedDeltaFourthPowerValue D ((C.S y).w d) ((C.S y).δ d) b) Y) ≤ size2 (maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u) := by
    intro y
    obtain ⟨Y, hYNonneg, -, hStrictUpper2, hY⟩ := (hNonneg10 K F D u hs (C.S y) L Θ (hN y) (hDataZ y)).2
    refine ⟨Y, hYNonneg, fun d b hb => ?_⟩
    rw [hY d b hb]
    have hyb : orderedDeltaFourthPowerValue D (C.S y).projectedUnitValuation (C.S y).δ0 b ≤ maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hle : max (orderedDeltaFourthPowerValue D (C.S y).projectedUnitValuation (C.S y).δ0 b) Y ≤ maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u :=
      max_le (hyb.trans (hx y)) (hStrictUpper2.le.trans (max_le (hx y) ((hySpec3 y).le.trans hTLower)))
    have hm0 : max (orderedDeltaFourthPowerValue D (C.S y).projectedUnitValuation (C.S y).δ0 b) Y ≠ 0 :=
      ((zero_lt_iff.2 hYNonneg).trans_le (le_max_right _ _)).ne'
    rcases (le_iff_dim_lt_or_dim_eq_and_order_le hm0 hMBound).1 hle with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨hTLower, fun d => ?_⟩
  have hb : ∀ b ∈ [u, swapPairs3 u],
      orderedDeltaFourthPowerValue D ((C.S x).w d) ((C.S x).δ d) b ≤ maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u := by
    intro b hb
    by_contra hlt
    rw [not_le] at hlt
    have ha : orderedDeltaFourthPowerValue D ((C.S x).w d) ((C.S x).δ d) b ≠ 0 := (zero_le.trans_lt hlt).ne'
    obtain ⟨Y, -, hY⟩ := key x
    have l1 := (dim_le_dim_max (Y := Y) ha).trans (hY d b hb)
    rcases (lt_iff_dim_lt_or_order_gt hMBound ha).1 hlt with h | ⟨heq, ho⟩
    · linarith
    rw [hZero4] at ho
    by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
    · obtain ⟨e', heBound2⟩ := he
      obtain ⟨len, hlen, hB'⟩ := edge_correctionValue_shift hs C ⟨x, d⟩ e' heBound2
      obtain ⟨ho', hl'⟩ := hB' b hb
      dsimp only at ho' hl'
      have ha' : orderedDeltaFourthPowerValue D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
        intro h0
        rw [h0, show secondaryOrder (0 : Γ) = 0 by simp [secondaryOrder]] at ho'
        omega
      obtain ⟨Y', -, hY'⟩ := key e'.1
      have routing_lower_bound := (dim_le_dim_max (Y := Y') ha').trans (hY' e'.2 b hb)
      have hr : ((secondaryOrder (orderedDeltaFourthPowerValue D ((C.S x).w d) ((C.S x).δ d) b) : ℤ) : ℝ) < 0 := by exact_mod_cast ho
      have := mul_neg_of_pos_of_neg hlen hr
      linarith
    · exact absurd (leaf_correctionValue_order_nonneg hs hu hB C hN hDataZ hEZ x d he b hb) (not_le.2 ho)
  exact max_le (hb u (by simp)) (hb (swapPairs3 u) (by simp))

theorem correctionValue_eq_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : ∃ g, orderedDeltaFourthPowerValue D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (reindex_eq_ordered_or_swapped w b i)
  unfold orderedDeltaFourthPowerValue hTripleLeQuadruple
  refine ⟨reindex_eq_ordered_or_swapped w b 0 * reindex_eq_ordered_or_swapped w b 1 * mixedQuadraticCorrection D δ (reindex_eq_ordered_or_swapped w b)
    (if w (reindex_eq_ordered_or_swapped w b 0) < w (reindex_eq_ordered_or_swapped w b 1) then 1 / 7 else 0) ^ 4 / reindex_eq_ordered_or_swapped w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold n746359
  rw [hj]

theorem correctionValue_ne_zero_of_same_order {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j)) (h : orderedDeltaFourthPowerValue D w δ b ≠ 0) :
    orderedDeltaFourthPowerValue D w' δ b ≠ 0 := by
  have hs : reindex_eq_ordered_or_swapped w b = reindex_eq_ordered_or_swapped w' b := by unfold reindex_eq_ordered_or_swapped; simp only [hc 1 0, hc 3 2]
  obtain ⟨hK6, e0⟩ : ∃ k, reindex_eq_ordered_or_swapped w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨k1_2, e1⟩ : ∃ k, reindex_eq_ordered_or_swapped w' b 1 = b k := ⟨_, rfl⟩
  unfold orderedDeltaFourthPowerValue hTripleLeQuadruple at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc hK6 k1_2] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold n746359
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (reindex_eq_ordered_or_swapped w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb hK6

theorem coordFunction_eq_along_edge_of_maximal {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u)
    (hu : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : fourthPowerBaseSet D u ⊆ B)
    (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) {L Θ : Γ} (hN : ∀ x, UniformValuationHypotheses u (C.S x) L Θ)
    (hDataZ : ∀ x, UniformFourthPowerBound u (C.S x) Θ) (hNonneg10 : TruncatedValuationStability) (hYCast : MaximizerPersistsWithoutSymmetry) (hEZ : DirectionalOrderEstimates)
    (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (hx : ∀ y, maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u ≤ maxSwappedBound D (C.S e.1).projectedUnitValuation (C.S e.1).δ0 u)
    (hnm : ¬ HasNonconstantReduction u (C.S e.1)) :
    maxSwappedBound D (C.S e'.1).projectedUnitValuation (C.S e'.1).δ0 u = maxSwappedBound D (C.S e.1).projectedUnitValuation (C.S e.1).δ0 u := by
  obtain ⟨x, d⟩ := e
  obtain ⟨y, d'⟩ := e'
  dsimp only at hx hnm ⊢
  set M := maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u with hM
  have hT := maximizer_satisfies_bound hs hu hB C hN hDataZ hNonneg10 hEZ x hx
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have hWeightAux4 : ∀ w : Valuation F Γ, w 2 ≠ 0 := fun w => (map_ne_zero w).2 h2
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have hPhiAux2 : (C.S x).projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have hMBound : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (hWeightAux4 _)) (pow_ne_zero 2 hΘ)
    (le_antisymm (h0 ▸ hPhiAux2) zero_le')
  have exists_period_representation2 : ∀ z : C.V, ∀ b, secondaryOrder (orderedDeltaFourthPowerValue D (C.S z).projectedUnitValuation (C.S z).δ0 b) = 0 := fun z b => by
    obtain ⟨g, hg⟩ := correctionValue_eq_valuation D (C.S z).projectedUnitValuation (C.S z).δ0 b
    rw [hg]
    exact (C.S z).real2 g
  obtain ⟨b, hSizeEq2, hb⟩ : ∃ b ∈ [u, swapPairs3 u], orderedDeltaFourthPowerValue D (C.S x).projectedUnitValuation (C.S x).δ0 b = M := by
    rcases max_choice (orderedDeltaFourthPowerValue D (C.S x).projectedUnitValuation (C.S x).δ0 u) (orderedDeltaFourthPowerValue D (C.S x).projectedUnitValuation (C.S x).δ0 (swapPairs3 u))
      with h | h
    · exact ⟨u, by simp, by simp only [hM, maxSwappedBound]; exact h.symm⟩
    · exact ⟨swapPairs3 u, by simp, by simp only [hM, maxSwappedBound]; exact h.symm⟩
  have hMod : secondaryOrder M = 0 := hb ▸ exists_period_representation2 x b
  have hFlat3 := hYCast K F D u hs (C.S x) L Θ (hN x) (hDataZ x) hT hnm b hSizeEq2 hb d
  obtain ⟨len, -, hBe⟩ := edge_correctionValue_shift hs C ⟨x, d⟩ ⟨y, d'⟩ he
  obtain ⟨hOrderCoord, hNormAux3⟩ := hBe b hSizeEq2
  dsimp only at hOrderCoord hNormAux3
  rw [hFlat3, hMod] at hOrderCoord hNormAux3
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at hOrderCoord hNormAux3
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge ⟨x, d⟩ ⟨y, d'⟩ he
  have hDeltaPos : (C.S x).δ d = (C.S y).δ d' := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hSizeEq2
    rcases hSizeEq2 with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hbNeZero : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ fourthPowerComparisonSet D ((C.S x).δ d) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact div_mem_combos_of_mem (by norm_num) (List.mem_append_left _ (mem_coneGenerators D _ u k'))
      (List.mem_append_left _ (mem_coneGenerators D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S x).w d (b i) < (C.S x).w d (b j) ↔
      (C.S y).w d' (b i) < (C.S y).w d' (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    dsimp only at this
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hbNeZero i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using hbNeZero i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : orderedDeltaFourthPowerValue D ((C.S y).w d') ((C.S y).δ d') b ≠ 0 := by
    rw [← hDeltaPos]
    exact correctionValue_ne_zero_of_same_order D _ hbNeZero hcmp (hFlat3 ▸ hMBound)
  have hExpBound : (C.S y).projectedUnitValuation 2 = (C.S x).projectedUnitValuation 2 := by
    have hTwoM : (2 : F) ∈ fourthPowerComparisonSet D ((C.S x).δ d) u :=
      mem_combos_of_mem (by norm_num) (List.mem_append_left _ (by unfold DiophantineExamples.comparisonList; simp))
    obtain ⟨-, hLogTwo3, -⟩ := hg 2 hTwoM
    dsimp only at hLogTwo3
    have hc : ∀ z (hInvol : (C.S z).Dir), secondaryOrder ((C.S z).w hInvol 2) = 0 := fun z hInvol => by
      have := (C.S z).const hInvol 2
      rwa [map_ofNat] at this
    rw [hc] at hLogTwo3
    simp only [Int.cast_zero, mul_zero, sub_zero] at hLogTwo3
    apply eq_of_dim_eq_of_order_eq (hWeightAux4 _) (hWeightAux4 _)
    · rw [← (C.S y).size d' 2, hLogTwo3, (C.S x).size d 2]
    · rw [(C.S y).real2, (C.S x).real2]
  obtain ⟨-, Y, hYNonneg, hYBound25, hStrictUpper2, hYOrder2⟩ := hNonneg10 K F D u hs (C.S y) L Θ (hN y) (hDataZ y)
  have hYComparison : Y < M := lt_of_lt_of_le hStrictUpper2 (max_le (hx y) (by rw [hExpBound]; exact hPhiAux2))
  have hDimEq14 : size2 Y < size2 M := by
    rcases (lt_iff_dim_lt_or_order_gt hYNonneg hMBound).1 hYComparison with h | ⟨-, h⟩
    · exact h
    · rw [hMod, hYBound25] at h
      exact absurd h (lt_irrefl _)
  have heEstimate2 : max (orderedDeltaFourthPowerValue D ((C.S y).w d') ((C.S y).δ d') b) Y =
      orderedDeltaFourthPowerValue D ((C.S y).w d') ((C.S y).δ d') b :=
    max_eq_left ((lt_iff_dim_lt_or_order_gt hYNonneg hne').2 (.inl (hNormAux3 ▸ hDimEq14))).le
  have hy := hYOrder2 d' b hSizeEq2
  rw [heEstimate2, hNormAux3] at hy
  have hy0 : Y < orderedDeltaFourthPowerValue D (C.S y).projectedUnitValuation (C.S y).δ0 b := by
    rcases lt_or_ge Y (orderedDeltaFourthPowerValue D (C.S y).projectedUnitValuation (C.S y).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have heq : orderedDeltaFourthPowerValue D (C.S y).projectedUnitValuation (C.S y).δ0 b = M :=
    eq_of_dim_eq_of_order_eq (zero_le'.trans_lt hy0).ne' hMBound hy.symm (by rw [exists_period_representation2, hMod])
  refine le_antisymm (hx y) ?_
  rw [← heq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hSizeEq2
  rcases hSizeEq2 with h | h <;> rw [h] <;> unfold maxSwappedBound
  exacts [le_max_left _ _, le_max_right _ _]

theorem exists_symmetric_maximizer {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (hu : AtNormalizedPlaces K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : fourthPowerBaseSet D u ⊆ B) (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) {L Θ : Γ}
    (hN : ∀ x, UniformValuationHypotheses u (C.S x) L Θ) (hDataZ : ∀ x, UniformFourthPowerBound u (C.S x) Θ) (hNonneg10 : TruncatedValuationStability) (hYCast : MaximizerPersistsWithoutSymmetry) (hEZ :
        DirectionalOrderEstimates) :
    ∃ x, HasNonconstantReduction u (C.S x) ∧ ∀ y, maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u ≤ maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u := by
  have := C.finite
  obtain ⟨x0, -, hx0⟩ := Set.exists_max_image (Set.univ : Set C.V)
    (fun y => maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u) Set.finite_univ ⟨C.root, trivial⟩
  by_contra hNonzero
  simp only [not_exists, not_and, not_forall, not_le] at hNonzero
  have step : ∀ e e', C.Edge e e' →
      maxSwappedBound D (C.S e.1).projectedUnitValuation (C.S e.1).δ0 u = maxSwappedBound D (C.S x0).projectedUnitValuation (C.S x0).δ0 u →
      maxSwappedBound D (C.S e'.1).projectedUnitValuation (C.S e'.1).δ0 u = maxSwappedBound D (C.S x0).projectedUnitValuation (C.S x0).δ0 u := by
    intro e e' he h
    have hx : ∀ y, maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u ≤ maxSwappedBound D (C.S e.1).projectedUnitValuation (C.S e.1).δ0 u :=
      fun y => h ▸ hx0 y trivial
    have hnm : ¬ HasNonconstantReduction u (C.S e.1) := fun hm => by
      obtain ⟨y, hy⟩ := hNonzero _ hm
      exact absurd (hx y) (not_le.2 hy)
    rw [coordFunction_eq_along_edge_of_maximal hs hu hB C hN hDataZ hNonneg10 hYCast hEZ e e' he hx hnm, h]
  obtain ⟨originalWittFamily, hm⟩ := exists_labelSymmetric_vertex hs hB C
  have imported_bound_spec := induction_on_edges C (fun y => maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u =
    maxSwappedBound D (C.S x0).projectedUnitValuation (C.S x0).δ0 u) step rfl originalWittFamily
  obtain ⟨y, hy⟩ := hNonzero originalWittFamily hm
  exact absurd (imported_bound_spec ▸ hx0 y trivial) (not_le.2 hy)

theorem mem_pair_entries_perm {F : Type} {u b : Fin 4 → F} (hb : b ∈ [u, swapPairs3 u]) (i : Fin 4) :
    (∃ k, b i = u k) ∧ ∃ k, u i = b k := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨⟨i, rfl⟩, ⟨i, rfl⟩⟩
  · rw [List.mem_singleton.1 h]
    fin_cases i
    exacts [⟨⟨2, rfl⟩, ⟨2, rfl⟩⟩, ⟨⟨3, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩, ⟨⟨1, rfl⟩, ⟨1, rfl⟩⟩]

theorem valuation_pair_sums_eq {F : Type} [Field F] {u b : Fin 4 → F} (hsum : ∑ i, u i = 0)
    (hb : b ∈ [u, swapPairs3 u]) (w : Valuation F Γ) :
    w (b 0 + b 1) = w (u 0 + u 1) ∧ w (b 2 + b 3) = w (u 0 + u 1) := by
  rw [Fin.sum_univ_four] at hsum
  have e : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  rcases List.mem_cons.1 hb with rfl | h
  · exact ⟨rfl, e⟩
  · rw [List.mem_singleton.1 h]; exact ⟨e, rfl⟩

theorem small_pair_forces_large_pair {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hle : ∀ i, w (a i) ≤ N) (hex : ∃ i, w (a i) = N) (hPair2 : w (a 0 + a 1) < N)
    (h23 : w (a 2 + a 3) < N) (h : w (a 0) < N ∨ w (a 1) < N) :
    w (a 0) < N ∧ w (a 1) < N ∧ w (a 2) = N ∧ w (a 3) = N := by
  have h0 : w (a 0) < N ∧ w (a 1) < N := by
    rcases h with h | h
    · refine ⟨h, lt_of_le_of_ne (hle 1) fun e => ?_⟩
      have := Valuation.map_add_eq_of_lt_right w (show w (a 0) < w (a 1) by rw [e]; exact h)
      exact absurd hPair2 (by rw [this, e]; exact lt_irrefl _)
    · refine ⟨lt_of_le_of_ne (hle 0) fun e => ?_, h⟩
      have := Valuation.map_add_eq_of_lt_left w (show w (a 1) < w (a 0) by rw [e]; exact h)
      exact absurd hPair2 (by rw [this, e]; exact lt_irrefl _)
  obtain ⟨i, hi⟩ := hex
  have hi' : w (a 2) = N ∨ w (a 3) = N := by
    fin_cases i
    exacts [absurd hi (ne_of_lt h0.1), absurd hi (ne_of_lt h0.2), .inl hi, .inr hi]
  rcases hi' with hi | hi
  · refine ⟨h0.1, h0.2, hi, le_antisymm (hle 3) (not_lt.1 fun c => ?_)⟩
    have := Valuation.map_add_eq_of_lt_left w (show w (a 3) < w (a 2) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)
  · refine ⟨h0.1, h0.2, le_antisymm (hle 2) (not_lt.1 fun c => ?_), hi⟩
    have := Valuation.map_add_eq_of_lt_right w (show w (a 2) < w (a 3) by rw [hi]; exact c)
    exact absurd h23 (by rw [this, hi]; exact lt_irrefl _)

theorem rearranged_small_pair_forces_large {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hsum : ∑ i, u i = 0) (hb : b ∈ [u, swapPairs3 u]) (hPair2 : w (u 0 + u 1) < n746359 w u)
    (h : w (b 0) < n746359 w u ∨ w (b 1) < n746359 w u) :
    w (b 0) < n746359 w u ∧ w (b 1) < n746359 w u ∧ w (b 2) = n746359 w u ∧ w (b 3) = n746359 w u := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  obtain ⟨hInvBounds, hPP23Le⟩ := valuation_pair_sums_eq hsum hb w
  obtain ⟨k, hk⟩ := (mem_pair_entries_perm hb j).2
  exact small_pair_forces_large_pair w b _
    (fun i => by obtain ⟨l, hl⟩ := (mem_pair_entries_perm hb i).1; rw [hl]; exact hle l)
    ⟨k, by rw [← hk]; exact hj.symm⟩ (by rw [hInvBounds]; exact hPair2) (by rw [hPP23Le]; exact hPair2) h

theorem not_labelSymmetry_of_small_pair {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (hPair2 : S.projectedUnitValuation (u 0 + u 1) < n746359 S.projectedUnitValuation u)
    (h : (S.projectedUnitValuation (u 0) < n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (u 1) < n746359 S.projectedUnitValuation u) ∨
      (S.projectedUnitValuation (u 2) < n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (u 3) < n746359 S.projectedUnitValuation u)) : ¬ HasNonconstantReduction u S := by
  rintro ⟨i, j, hi, hj⟩
  have hsum := hs.eq
  rw [Fin.sum_univ_four] at hsum
  have h23 : S.projectedUnitValuation (u 2 + u 3) < n746359 S.projectedUnitValuation u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]; exact hPair2
  have hAux2 : S.projectedUnitValuation (u 1 + u 0) < n746359 S.projectedUnitValuation u := by rw [add_comm]; exact hPair2
  have h32 : S.projectedUnitValuation (u 3 + u 2) < n746359 S.projectedUnitValuation u := by rw [add_comm]; exact h23
  have hNonzero : ∀ k, u k ≠ 0 := hs.ne
  have pos : 0 < S.projectedUnitValuation (u i) := zero_lt_iff.2 ((map_ne_zero S.projectedUnitValuation).2 (hNonzero i))
  have no : S.projectedUnitValuation (u i) < n746359 S.projectedUnitValuation u → False := fun c => (ne_of_lt c) hi
  have c0 : S.projectedUnitValuation (u j) < n746359 S.projectedUnitValuation u → False := fun c => hj 0 (by
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ pos, hi]; exact c)
  have c1 : j = i → False := fun c => hj 1 (by
    rw [c, div_self (hNonzero i), map_one, sub_self, map_zero]; exact zero_lt_one)
  have c2 : S.projectedUnitValuation (u j + u i) < n746359 S.projectedUnitValuation u → False := fun c => hj (-1) (by
    rw [map_neg, map_one, sub_neg_eq_add, div_add_one (hNonzero i), map_div₀, div_lt_one₀ pos, hi]
    exact c)
  rcases h with ⟨relativeMass, l1⟩ | ⟨routing_lower_bound, routing_index_count_le_two_pow_T⟩
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no relativeMass
        | exact no l1
        | exact c0 relativeMass
        | exact c0 l1
        | exact c2 h23
        | exact c2 h32
  · fin_cases i <;> fin_cases j <;>
      first
        | exact c1 rfl
        | exact no routing_lower_bound
        | exact no routing_index_count_le_two_pow_T
        | exact c0 routing_lower_bound
        | exact c0 routing_index_count_le_two_pow_T
        | exact c2 hPair2
        | exact c2 hAux2

theorem all_entries_max_of_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (hPair2 : S.projectedUnitValuation (u 0 + u 1) < n746359 S.projectedUnitValuation u)
    (hM : HasNonconstantReduction u S) (k : Fin 4) : S.projectedUnitValuation (u k) = n746359 S.projectedUnitValuation u := by
  have hle : ∀ i, S.projectedUnitValuation (u i) ≤ n746359 S.projectedUnitValuation u := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ i)
  have hu : u ∈ [u, swapPairs3 u] := List.mem_cons_self ..
  have ha : swapPairs3 u ∈ [u, swapPairs3 u] := List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  by_contra hk
  have lt := lt_of_le_of_ne (hle k) hk
  apply not_labelSymmetry_of_small_pair hs S hPair2 _ hM
  fin_cases k
  · have r := rearranged_small_pair_forces_large S.projectedUnitValuation hs.eq hu hPair2 (.inl lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := rearranged_small_pair_forces_large S.projectedUnitValuation hs.eq hu hPair2 (.inr lt); exact .inl ⟨r.1, r.2.1⟩
  · have r := rearranged_small_pair_forces_large S.projectedUnitValuation hs.eq ha hPair2 (.inl lt); exact .inr ⟨r.1, r.2.1⟩
  · have r := rearranged_small_pair_forces_large S.projectedUnitValuation hs.eq ha hPair2 (.inr lt); exact .inr ⟨r.1, r.2.1⟩

theorem not_symmetry_and_eq_of_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (hPair2 : S.projectedUnitValuation (u 0 + u 1) < n746359 S.projectedUnitValuation u)
    {b : Fin 4 → F} (hb : b ∈ [u, swapPairs3 u]) (hlt : S.projectedUnitValuation (b 1) < S.projectedUnitValuation (b 3)) :
    ¬ HasNonconstantReduction u S ∧ S.projectedUnitValuation (b 2) = S.projectedUnitValuation (b 3) := by
  have hStepLe9 : S.projectedUnitValuation (b 3) ≤ n746359 S.projectedUnitValuation u := by
    obtain ⟨l, hl⟩ := (mem_pair_entries_perm hb 3).1
    rw [hl]; exact Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ l)
  obtain ⟨hrZeroCond, r1, r2, hImageEq2⟩ :=
    rearranged_small_pair_forces_large S.projectedUnitValuation hs.eq hb hPair2 (.inr (lt_of_lt_of_le hlt hStepLe9))
  refine ⟨not_labelSymmetry_of_small_pair hs S hPair2 ?_, r2.trans hImageEq2.symm⟩
  rcases List.mem_cons.1 hb with rfl | h
  · exact .inl ⟨hrZeroCond, r1⟩
  · rw [List.mem_singleton.1 h] at hrZeroCond r1; exact .inr ⟨hrZeroCond, r1⟩

theorem order_correction_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (δ : F → F) (a : Fin 4 → F) : secondaryOrder (hTripleLeQuadruple D S.projectedUnitValuation δ a) = 0 := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.projectedUnitValuation (a i)
  unfold hTripleLeQuadruple
  rw [show n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a k) from hk, ← map_pow, ← map_div₀]
  exact S.real2 _

theorem order_coordFunction_eq_zero_general {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (δ : F → F) (u : Fin 4 → F) : secondaryOrder (maxSwappedBound D S.projectedUnitValuation δ u) = 0 := by
  unfold maxSwappedBound orderedDeltaFourthPowerValue
  rcases max_choice (hTripleLeQuadruple D S.projectedUnitValuation δ (reindex_eq_ordered_or_swapped S.projectedUnitValuation u)) (hTripleLeQuadruple D S.projectedUnitValuation δ (reindex_eq_ordered_or_swapped S.projectedUnitValuation (swapPairs3 u))) with h | h <;>
    rw [h] <;> exact order_correction_eq_zero S δ _

theorem correctionValue_le_coordFunction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hb : b ∈ [u, swapPairs3 u]) :
    orderedDeltaFourthPowerValue D w δ b ≤ maxSwappedBound D w δ u := by
  rcases List.mem_cons.1 hb with rfl | h
  · exact le_max_left _ _
  · rw [List.mem_singleton.1 h]; exact le_max_right _ _

theorem directional_two_eq_base {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat _ 2).symm
  have hNonzero : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  refine eq_of_dim_eq_of_order_eq ((map_ne_zero _).2 hNonzero) ((map_ne_zero _).2 hNonzero) (S.size d 2) ?_
  rw [S.real2, h2]; exact S.const d 2

theorem order_valuation_div {F : Type} [Field F] (w : Valuation F Γ) {a c : F} (ha : a ≠ 0)
    (hc : c ≠ 0) : secondaryOrder (w (a / c)) = secondaryOrder (w a) - secondaryOrder (w c) := by
  have h := valuationOrder_mul3 (a := w (a / c)) (b := w c) ((map_ne_zero _).2 (div_ne_zero ha hc))
    ((map_ne_zero _).2 hc)
  rw [← map_mul, div_mul_cancel₀ a hc] at h
  omega

theorem ratio_mem_boundedSet {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (k l : Fin 4) : u k / u l ∈ fourthPowerComparisonSet D δ u :=
  div_mem_combos_of_mem (by norm_num) (List.mem_append_left _ (mem_coneGenerators D δ u k))
    (List.mem_append_left _ (mem_coneGenerators D δ u l)) (hu l)

theorem edge_preserves_comparisons {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) (hu : ∀ i, u i ≠ 0)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') (k l : Fin 4) :
    ((C.S e.1).w e.2 (u k) < (C.S e.1).w e.2 (u l) ↔
      (C.S e'.1).w e'.2 (u k) < (C.S e'.1).w e'.2 (u l)) := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have := (h _ (ratio_mem_boundedSet D _ hu l k)).2.2
  have p : ∀ v : Valuation F Γ, 0 < v (u k) := fun v => zero_lt_iff.2 ((map_ne_zero v).2 (hu k))
  rw [map_div₀, map_div₀, div_le_one₀ (p _), div_le_one₀ (p _)] at this
  rw [← not_le, ← not_le, this]

theorem sortPairs_eq_of_same_comparisons {F : Type} [Field F] (w w' : Valuation F Γ) (b : Fin 4 → F)
    (h : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j))) : reindex_eq_ordered_or_swapped w b = reindex_eq_ordered_or_swapped w' b := by
  unfold reindex_eq_ordered_or_swapped; simp only [h 1 0, h 3 2]

theorem sortPairs_entries {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    reindex_eq_ordered_or_swapped w b 0 = (if w (b 1) < w (b 0) then b 1 else b 0) ∧
    reindex_eq_ordered_or_swapped w b 1 = (if w (b 1) < w (b 0) then b 0 else b 1) ∧
    reindex_eq_ordered_or_swapped w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold reindex_eq_ordered_or_swapped
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem sortPairs_comm_swapHalves {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    reindex_eq_ordered_or_swapped w (swapPairs3 u) = swapPairs3 (reindex_eq_ordered_or_swapped w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [reindex_eq_ordered_or_swapped, swapPairs3, h1, h2, Equiv.swap_apply_def]

theorem two_ne_zero_of_algebra2 (K : Type) {F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  rw [show (2 : F) = algebraMap K F 2 from (map_ofNat _ 2).symm]
  exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero

theorem base_two_eq_along_edge {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).projectedUnitValuation 2 = (C.S e.1).projectedUnitValuation 2 := by
  obtain ⟨-, -, len, -, h⟩ := C.edge e e' he
  have h2 := (h 2 (mem_combos_of_mem (by norm_num) (List.mem_append_left _
      (by unfold DiophantineExamples.comparisonList; simp)))).2.1
  have o : ∀ (S : DirectionalValuationSystem 2 K F D) d, secondaryOrder (S.w d 2) = 0 := fun S d => by
    rw [directional_two_eq_base]; exact S.real2 2
  have n : ∀ (S : DirectionalValuationSystem 2 K F D) d, S.w d 2 ≠ 0 := fun S d =>
    (map_ne_zero _).2 (two_ne_zero_of_algebra2 K)
  rw [← directional_two_eq_base (C.S e'.1) e'.2, ← directional_two_eq_base (C.S e.1) e.2]
  exact eq_of_dim_eq_of_order_eq (n _ _) (n _ _) (by rw [h2, o]; simp) (by rw [o, o])

theorem correctionValue_ne_zero_of_entries {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ : F → F) {u b : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hMul3 : ∀ i, ∃ k, b i = u k) (hcmp : ∀ k l, (w (u k) < w (u l) ↔ w' (u k) < w' (u l)))
    (h : orderedDeltaFourthPowerValue D w δ b ≠ 0) : orderedDeltaFourthPowerValue D w' δ b ≠ 0 := by
  have hb' : ∀ i j, (w (b i) < w (b j) ↔ w' (b i) < w' (b j)) := fun i j => by
    obtain ⟨k, hk⟩ := hMul3 i; obtain ⟨l, hl⟩ := hMul3 j; rw [hk, hl]; exact hcmp k l
  have hAMem2 : ∀ i, ∃ k, reindex_eq_ordered_or_swapped w' b i = u k := fun i => by unfold reindex_eq_ordered_or_swapped; exact hMul3 _
  have ha' : ∀ i j, (w (reindex_eq_ordered_or_swapped w' b i) < w (reindex_eq_ordered_or_swapped w' b j) ↔ w' (reindex_eq_ordered_or_swapped w' b i) < w' (reindex_eq_ordered_or_swapped w' b j)) :=
    fun i j => by
      obtain ⟨k, hk⟩ := hAMem2 i; obtain ⟨l, hl⟩ := hAMem2 j; rw [hk, hl]; exact hcmp k l
  have ha0 : ∀ i, reindex_eq_ordered_or_swapped w' b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := hAMem2 i; rw [hk]; exact hu k
  unfold orderedDeltaFourthPowerValue hTripleLeQuadruple at h ⊢
  rw [sortPairs_eq_of_same_comparisons w w' b hb'] at h
  simp only [ha' 0 1] at h
  refine div_ne_zero ((map_ne_zero w').2 fun c => h ?_) (pow_ne_zero _ ?_)
  · rw [c, map_zero, zero_div]
  · exact (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w').2 (ha0 0)))
      (Finset.le_sup (f := fun i => w' (reindex_eq_ordered_or_swapped w' b i)) (Finset.mem_univ 0))).ne'

theorem base_correction_eq_of_directional_max {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (hNonneg10 : TruncatedValuationStability) {L Θ :
        Γ}
    (S : DirectionalValuationSystem 2 K F D) (hN : UniformValuationHypotheses u S L Θ) (hDataZ : UniformFourthPowerBound u S Θ) {M : Γ} (hMBound : M ≠ 0)
    (hMod : secondaryOrder M = 0) (hPhiAux2 : S.projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ M) (hYY : maxSwappedBound D S.projectedUnitValuation S.δ0 u ≤ M)
    {b : Fin 4 → F} (hb : b ∈ [u, swapPairs3 u]) (d : S.Dir) (hd : orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b = M) :
    orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b = M := by
  obtain ⟨-, Y, hYNonneg, hYBound25, hStrictUpper2, hYOrder2⟩ := hNonneg10 K F D u hs S L Θ hN hDataZ
  have hYComparison : Y < M := lt_of_lt_of_le hStrictUpper2 (max_le hYY hPhiAux2)
  have hDimEq14 : size2 Y < size2 M := by
    rcases (lt_iff_dim_lt_or_order_gt hYNonneg hMBound).1 hYComparison with h | h
    · exact h
    · rw [hMod, hYBound25] at h; exact absurd h.2 (lt_irrefl _)
  have e := hYOrder2 d b hb
  rw [hd, max_eq_left hYComparison.le] at e
  have hz : secondaryOrder (orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b) = 0 := order_correction_eq_zero S S.δ0 _
  rcases le_or_gt (orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 b) Y with c | c
  · rw [max_eq_right c] at e; linarith
  · rw [max_eq_left c.le] at e
    exact eq_of_dim_eq_of_order_eq (lt_of_le_of_lt zero_le c).ne' hMBound e.symm (by rw [hz, hMod])

theorem order_sorted_ratio_ne_zero {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u)
    (hu : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) {L Θ : Γ} (hEZ : DirectionalOrderEstimates) (S : DirectionalValuationSystem 2 K F D)
    (hN : UniformValuationHypotheses u S L Θ) (d : S.Dir) (q : F → F) (productConfig : HasCompatibleBoundaryPlace S q (fourthPowerComparisonSet D (S.δ d) u) d)
    {b : Fin 4 → F} (hb : b ∈ [u, swapPairs3 u]) (hpos : 0 < secondaryOrder (S.w d (b 1 / b 3)))
    (hlg : size2 (S.w d (b 2)) = size2 (S.w d (b 3))) :
    secondaryOrder (S.w d (reindex_eq_ordered_or_swapped (S.w d) b 0 / reindex_eq_ordered_or_swapped (S.w d) b 1)) ≠ 0 := by
  have hNonneg6 : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := (mem_pair_entries_perm hb i).1; rw [hk]; exact hs.ne k
  have hmem : reindex_eq_ordered_or_swapped (S.w d) b ∈ [reindex_eq_ordered_or_swapped (S.w d) u, swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u)] := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact List.mem_cons_self ..
    · rw [List.mem_singleton.1 h, sortPairs_comm_swapHalves]
      exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
  have h13 := ((hEZ K F D u hs S L Θ hN hu d q productConfig) _ hmem).1
  obtain ⟨v0, v1, v3⟩ := sortPairs_entries (S.w d) b
  rw [v1, v3] at h13
  rw [v0, v1]
  have one_le_Co : secondaryOrder (S.w d (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3)) ≤ secondaryOrder (S.w d (b 3)) := by
    split_ifs with h
    · rcases (lt_iff_dim_lt_or_order_gt ((map_ne_zero _).2 (hNonneg6 3)) ((map_ne_zero _).2 (hNonneg6 2))).1 h with h' | h'
      · exact absurd hlg (ne_of_gt h')
      · exact h'.2.le
    · exact le_refl _
  have sampleDegrees : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) ≠ 0 := by
    split_ifs <;> exact hNonneg6 _
  generalize hc3 : (if S.w d (b 3) < S.w d (b 2) then b 2 else b 3) = finiteness_branch_of_auxiliary_results at h13 one_le_Co sampleDegrees
  rw [order_valuation_div _ (hNonneg6 1) (hNonneg6 3)] at hpos
  by_cases hPair2 : S.w d (b 1) < S.w d (b 0)
  · rw [if_pos hPair2, if_pos hPair2, order_valuation_div _ (hNonneg6 1) (hNonneg6 0)]
    rw [if_pos hPair2, order_valuation_div _ (hNonneg6 0) sampleDegrees] at h13
    omega
  · rw [if_neg hPair2, order_valuation_div _ (hNonneg6 1) sampleDegrees] at h13
    omega

theorem maximizer_reaches_large_correction {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (hu : AtNormalizedPlaces K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : fourthPowerBaseSet D u ⊆ B) (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) {L Θ : Γ}
    (hN : ∀ x, UniformValuationHypotheses u (C.S x) L Θ) (hDataZ : ∀ x, UniformFourthPowerBound u (C.S x) Θ) (hNonneg10 : TruncatedValuationStability) (hYCast : MaximizerPersistsWithoutSymmetry) (hEZ :
        DirectionalOrderEstimates) (x : C.V) (hM : HasNonconstantReduction u (C.S x))
    (hx : ∀ y, maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u ≤ maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, swapPairs3 u]) (d : (C.S x).Dir)
    (hlt : (C.S x).w d (b 1) < (C.S x).w d (b 3)) (hya : orderedDeltaFourthPowerValue D ((C.S x).w d) ((C.S x).δ d) b = maxSwappedBound D
        (C.S x).projectedUnitValuation (C.S x).δ0 u) :
    ∃ (y : C.V) (d' : (C.S y).Dir), HasCompatibleBoundaryPlace (C.S y) (C.q y d') (fourthPowerComparisonSet D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
      orderedDeltaFourthPowerValue D ((C.S y).w d') ((C.S y).δ d') b = maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u ∧
      (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ orderedDeltaFourthPowerValue D ((C.S y).w d') ((C.S y).δ d') b ∧ secondaryOrder (orderedDeltaFourthPowerValue D ((C.S y).w d')
          ((C.S y).δ d') b) = 0 ∧
      secondaryOrder ((C.S y).w d' (reindex_eq_ordered_or_swapped ((C.S y).w d') b 0 / reindex_eq_ordered_or_swapped ((C.S y).w d') b 1)) ≠ 0 := by
  have hfin := C.finite
  have hu0 : ∀ i, u i ≠ 0 := hs.ne
  have hMul3 := mem_pair_entries_perm hb
  have hNonneg6 : ∀ i, b i ≠ 0 := fun i => by obtain ⟨k, hk⟩ := (hMul3 i).1; rw [hk]; exact hu0 k
  have hg : ∀ δ, b 1 / b 3 ∈ fourthPowerComparisonSet D δ u := fun δ => by
    obtain ⟨k, hk⟩ := (hMul3 1).1; obtain ⟨l, hl⟩ := (hMul3 3).1
    rw [hk, hl]; exact ratio_mem_boundedSet D δ hu0 k l
  have hgne : b 1 / b 3 ≠ 0 := div_ne_zero (hNonneg6 1) (hNonneg6 3)
  have hAux10 : ∀ y, (C.S y).projectedUnitValuation (u 0 + u 1) < n746359 (C.S y).projectedUnitValuation u := fun y => (hN y).2.2.2.2.2.1.2.1
  have hTMul2 := maximizer_satisfies_bound hs hu hB C hN hDataZ hNonneg10 hEZ x hx
  set M := maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u with hMDef
  have hThetaProductNeZero : (C.S x).projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).2 (two_ne_zero_of_algebra2 K)))
      (pow_ne_zero _ (hN x).2.2.1)
  have hMBound : M ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 hThetaProductNeZero) hTMul2.1).ne'
  have hMod : secondaryOrder M = 0 := order_coordFunction_eq_zero_general _ _ _
  have hTop : ∀ y, maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u = M → DeltaMaximumBounds u (C.S y) Θ := fun y hy =>
    maximizer_satisfies_bound hs hu hB C hN hDataZ hNonneg10 hEZ y (fun z => (hx z).trans hy.ge)
  have key : ∀ n : ℕ, ∀ (y : C.V) (e : (C.S y).Dir),
      {z | size2 ((C.S z).projectedUnitValuation (b 1 / b 3)) < size2 ((C.S y).projectedUnitValuation (b 1 / b 3))}.ncard < n →
      maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u = M → size2 ((C.S y).projectedUnitValuation (b 2)) = size2 ((C.S y).projectedUnitValuation (b 3)) →
      orderedDeltaFourthPowerValue D ((C.S y).w e) ((C.S y).δ e) b = M → 0 < secondaryOrder ((C.S y).w e (b 1 / b 3)) →
      size2 ((C.S y).projectedUnitValuation (b 1 / b 3)) ≤ 0 →
      ∃ (y : C.V) (d' : (C.S y).Dir), HasCompatibleBoundaryPlace (C.S y) (C.q y d') (fourthPowerComparisonSet D ((C.S y).δ d') u) d' ∧
      (¬ ∃ e', C.Edge ⟨y, d'⟩ e') ∧
        orderedDeltaFourthPowerValue D ((C.S y).w d') ((C.S y).δ d') b = M ∧
        (C.S y).w d' 2 ^ 4 * Θ ^ 2 ≤ orderedDeltaFourthPowerValue D ((C.S y).w d') ((C.S y).δ d') b ∧
        secondaryOrder (orderedDeltaFourthPowerValue D ((C.S y).w d') ((C.S y).δ d') b) = 0 ∧
        secondaryOrder ((C.S y).w d' (reindex_eq_ordered_or_swapped ((C.S y).w d') b 0 / reindex_eq_ordered_or_swapped ((C.S y).w d') b 1)) ≠ 0 := by
    intro n
    induction n with
    | zero => intro y e hn; exact absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro y e hn hYY hlg hya hpos hP
      rcases Classical.em (∃ e', C.Edge ⟨y, e⟩ e') with ⟨⟨y', d'⟩, he⟩ | hNormBound7
      ·
        obtain ⟨hδ, -, len, hlen, hT⟩ := C.edge _ _ he
        obtain ⟨hOrderCoord, hNormAux3, -⟩ := hT _ (hg _)
        dsimp only at hδ hOrderCoord hNormAux3
        have hRatioOrderRealPos : (0 : ℝ) < secondaryOrder ((C.S y).w e (b 1 / b 3)) := by exact_mod_cast hpos
        have hlt : size2 ((C.S y').projectedUnitValuation (b 1 / b 3)) < size2 ((C.S y).projectedUnitValuation (b 1 / b 3)) := by
          rw [← (C.S y').size d', ← (C.S y).size e, hNormAux3]
          have := mul_pos hlen hRatioOrderRealPos
          linarith
        have hStrict3 : (C.S y').projectedUnitValuation (b 1 / b 3) < 1 :=
          (lt_iff_dim_lt_or_order_gt ((map_ne_zero _).2 hgne) one_ne_zero).2 (.inl (by rw [dim_one13]; linarith))
        rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (hNonneg6 3)))] at hStrict3
        obtain ⟨hFirstPair2, h23⟩ := not_symmetry_and_eq_of_lt hs (C.S y') (hAux10 y') hb hStrict3
        have hValueEq9 : orderedDeltaFourthPowerValue D ((C.S y').w d') ((C.S y').δ d') b = M := by
          obtain ⟨len', -, hB'⟩ := edge_correctionValue_shift hs C ⟨y, e⟩ ⟨y', d'⟩ he
          obtain ⟨one_le_I_one, l1⟩ := hB' b hb
          dsimp only at one_le_I_one l1
          rw [hya] at one_le_I_one l1
          have ne : orderedDeltaFourthPowerValue D ((C.S y').w d') ((C.S y').δ d') b ≠ 0 := by
            rw [← hδ]
            exact correctionValue_ne_zero_of_entries D _ _ _ hu0 (fun i => (hMul3 i).1)
              (fun k l => edge_preserves_comparisons C hu0 he k l) (by rw [hya]; exact hMBound)
          exact eq_of_dim_eq_of_order_eq ne hMBound (by rw [l1, hMod]; simp) (by rw [one_le_I_one, hMod]; simp)
        have hThetaLeM : (C.S y').projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ M := by
          rw [base_two_eq_along_edge C he]; exact (hTop y hYY).1.trans hYY.le
        have hLocalEq := base_correction_eq_of_directional_max hs hNonneg10 (C.S y') (hN y') (hDataZ y') hMBound hMod hThetaLeM
          (hx y') hb d' hValueEq9
        have hyy' : maxSwappedBound D (C.S y').projectedUnitValuation (C.S y').δ0 u = M :=
          le_antisymm (hx y') ((le_of_eq hLocalEq.symm).trans (correctionValue_le_coordFunction _ _ hb))
        have hFlat3 := hYCast K F D u hs (C.S y') L Θ (hN y') (hDataZ y') (hTop y' hyy') hFirstPair2 b hb
          (hLocalEq.trans hyy'.symm)
        obtain ⟨d'', hdAux4⟩ : ∃ d'', 0 < secondaryOrder ((C.S y').w d'' (b 1 / b 3)) := by
          by_contra hZeroCase2
          have hcon : ∀ d, secondaryOrder ((C.S y').w d (b 1 / b 3)) ≤ 0 := fun d =>
            not_lt.1 fun h => hZeroCase2 ⟨d, h⟩
          have z := finsum_nonneg_eq_zero (f := fun d => -secondaryOrder ((C.S y').w d (b 1 / b 3)))
            (by simpa [Function.support] using (C.S y').fin (b 1 / b 3))
            (fun d => by linarith [hcon d]) (by rw [finsum_neg_distrib, (C.S y').sum]; simp) d'
          omega
        have hsub : {z | size2 ((C.S z).projectedUnitValuation (b 1 / b 3)) < size2 ((C.S y').projectedUnitValuation (b 1 / b 3))} ⊂
            {z | size2 ((C.S z).projectedUnitValuation (b 1 / b 3)) < size2 ((C.S y).projectedUnitValuation (b 1 / b 3))} :=
          (Set.ssubset_iff_of_subset fun z hz => lt_trans hz hlt).2
            ⟨y', hlt, fun h => lt_irrefl (size2 ((C.S y').projectedUnitValuation (b 1 / b 3))) h⟩
        exact ih y' d'' (lt_of_lt_of_le (Set.ncard_lt_ncard hsub) (Nat.lt_succ_iff.1 hn)) hyy'
          (congrArg size2 h23) ((hFlat3 d'').trans hyy') hdAux4 (by linarith)
      rcases C.kinds y e with hEPrime | hVanish | productConfig
      · exact absurd hEPrime hNormBound7
      ·
        exfalso
        obtain ⟨R, hR, hSqBound⟩ := hVanish
        have hB1 : ∀ i, b i ∈ B := fun i => by
          obtain ⟨k, hk⟩ := (hMul3 i).1; exact hB (Or.inl (Or.inl ⟨k, hk⟩))
        have m1 : b 1 / b 3 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 1)).1 (hR _ (hB1 3)).2
        have rho_inv_mul_rho : b 3 / b 1 ∈ R := by
          rw [div_eq_mul_inv]; exact mul_mem (hR _ (hB1 3)).1 (hR _ (hB1 1)).2
        have one_le_I_one := (hSqBound _ m1).2.2.2
        have three_le_two_pow_I_one := (hSqBound _ rho_inv_mul_rho).2.2.2
        rw [order_valuation_div _ (hNonneg6 1) (hNonneg6 3)] at one_le_I_one hpos
        rw [order_valuation_div _ (hNonneg6 3) (hNonneg6 1)] at three_le_two_pow_I_one
        omega
      ·
        refine ⟨y, e, productConfig, hNormBound7, hya, ?_, by rw [hya]; exact hMod, ?_⟩
        · rw [hya, directional_two_eq_base]; exact (hTop y hYY).1.trans hYY.le
        · exact order_sorted_ratio_ne_zero hs hu hEZ (C.S y) (hN y) e (C.q y e) productConfig hb hpos
            (by rw [(C.S y).size, (C.S y).size]; exact hlg)
  have hDistBound := all_entries_max_of_symmetry hs (C.S x) (hAux10 x) hM
  have hBaseCoordEqMax : ∀ i, (C.S x).projectedUnitValuation (b i) = n746359 (C.S x).projectedUnitValuation u := fun i => by
    obtain ⟨k, hk⟩ := (hMul3 i).1; rw [hk]; exact hDistBound k
  have hDimFamily : ∀ i, size2 ((C.S x).w d (b i)) = size2 ((C.S x).projectedUnitValuation (b 3)) := fun i => by
    rw [(C.S x).size, hBaseCoordEqMax, hBaseCoordEqMax]
  have hRatioOrderPos : 0 < secondaryOrder ((C.S x).w d (b 1 / b 3)) := by
    rw [order_valuation_div _ (hNonneg6 1) (hNonneg6 3)]
    rcases (lt_iff_dim_lt_or_order_gt ((map_ne_zero _).2 (hNonneg6 1)) ((map_ne_zero _).2 (hNonneg6 3))).1 hlt with h | h
    · rw [hDimFamily 1, hDimFamily 3] at h; exact absurd h (lt_irrefl _)
    · exact sub_pos.2 h.2
  have hPx : size2 ((C.S x).projectedUnitValuation (b 1 / b 3)) ≤ 0 := le_of_eq (by
    rw [map_div₀, hBaseCoordEqMax, hBaseCoordEqMax,
      div_self (by rw [← hBaseCoordEqMax 3]; exact (map_ne_zero _).2 (hNonneg6 3)), dim_one13])
  exact key _ x d (Nat.lt_succ_self _) rfl (by rw [hBaseCoordEqMax, hBaseCoordEqMax]) hya hRatioOrderPos hPx

namespace CorrectionChain

theorem sortPairs_swapHalves_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    reindex_eq_ordered_or_swapped w (swapPairs3 u) = swapPairs3 (reindex_eq_ordered_or_swapped w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [reindex_eq_ordered_or_swapped, swapPairs3, h1, h2, Equiv.swap_apply_def]

theorem sortPairs_perm_entries {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, reindex_eq_ordered_or_swapped w b i = b j) ∧ ∃ j, reindex_eq_ordered_or_swapped w b j = b i := by
  simp only [reindex_eq_ordered_or_swapped, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem lt_one_of_dim_neg4 {a : Γ} (h : size2 a < 0) : a < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_one
  · exact (lt_iff_dim_lt_or_order_gt ha one_ne_zero).2 (.inl (by rw [dim_one13]; exact h))

theorem one_le_of_dim_nonneg_order_zero {a : Γ} (ha : a ≠ 0) (hl : 0 ≤ size2 a) (ho : secondaryOrder a = 0) : 1 ≤ a := by
  refine (le_iff_dim_lt_or_dim_eq_and_order_le one_ne_zero ha).2 ?_
  rcases hl.lt_or_eq with h | h
  · exact .inl (by rw [dim_one13]; exact h)
  · exact .inr ⟨by rw [dim_one13]; exact h, by rw [ho, valuationOrder_one3]⟩

theorem order_eq_zero_of_all_nonneg {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (g : F) (h : ∀ d, 0 ≤ secondaryOrder (S.w d g)) (d : S.Dir) : secondaryOrder (S.w d g) = 0 :=
  finsum_nonneg_eq_zero (S.fin g) h (S.sum g).le d

theorem dim_div6 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (a / b) = size2 a - size2 b := by
  have h := dim_mul18 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem sorted_ratio_le_one_dim_abs {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) : w (reindex_eq_ordered_or_swapped w b 0 / reindex_eq_ordered_or_swapped w b 1) ≤ 1 ∧
      size2 (w (reindex_eq_ordered_or_swapped w b 0 / reindex_eq_ordered_or_swapped w b 1)) = -|size2 (w (b 0)) - size2 (w (b 1))| := by
  have hw0 : w (b 0) ≠ 0 := (map_ne_zero w).2 h0
  have hw1 : w (b 1) ≠ 0 := (map_ne_zero w).2 h1
  simp only [reindex_eq_ordered_or_swapped, Function.comp_apply]
  by_cases h : w (b 1) < w (b 0)
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_true, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw0.symm)).2 h.le, ?_⟩
    rw [dim_div6 hw1 hw0]
    have hl : size2 (w (b 1)) ≤ size2 (w (b 0)) := by
      rcases (le_iff_dim_lt_or_dim_eq_and_order_le hw1 hw0).1 h.le with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonneg (by linarith)]
    ring
  · have e0 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 0) = 0 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    have e1 : ((if w (b 3) < w (b 2) then swap 2 3 else 1 : Perm (Fin 4)) 1) = 1 := by
      split_ifs <;> simp [Equiv.swap_apply_def]
    rw [e0, e1]
    simp only [h, ite_false, Equiv.Perm.one_apply]
    have h' : w (b 0) ≤ w (b 1) := not_lt.1 h
    rw [map_div₀]
    refine ⟨(div_le_one₀ (lt_of_le_of_ne zero_le hw1.symm)).2 h', ?_⟩
    rw [dim_div6 hw0 hw1]
    have hl : size2 (w (b 0)) ≤ size2 (w (b 1)) := by
      rcases (le_iff_dim_lt_or_dim_eq_and_order_le hw0 hw1).1 h' with c | ⟨c, _⟩
      · exact c.le
      · exact c.le
    rw [abs_of_nonpos (by linarith)]
    ring

theorem pair_entries_sum_properties {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) {b : Fin 4 → F} (hb : b ∈ [u, swapPairs3 u]) :
    (∀ k, ∃ j, b k = u j) ∧ (∀ j, ∃ k, u j = b k) ∧ b 0 + b 1 + b 2 + b 3 = 0 ∧
      (b 0 + b 1 = u 0 + u 1 ∨ b 0 + b 1 = -(u 0 + u 1)) := by
  have he := hs.eq
  simp only [Fin.sum_univ_four] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨fun k => ⟨k, rfl⟩, fun j => ⟨j, rfl⟩, he, .inl rfl⟩
  · refine ⟨fun k => ?_, fun j => ?_, ?_, .inr ?_⟩
    · fin_cases k
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
    · simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination he
    · simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination he

theorem valuation_eq_of_sum_zero_lt {F : Type} [Field F] (v : Valuation F Γ) {x y z : F}
    (h : x + y + z = 0) (hx : v x < v y) : v z = v y := by
  have hz : z = -(x + y) := by linear_combination h
  rw [hz, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ hx]

theorem not_symmetry_of_unequal_dims {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) {L Θ : Γ} (S : DirectionalValuationSystem 2 K F D)
    (hN : UniformValuationHypotheses u S L Θ) (b : Fin 4 → F) (hb : b ∈ [u, swapPairs3 u])
    (hQ : size2 (S.projectedUnitValuation (b 0)) ≠ size2 (S.projectedUnitValuation (b 1))) :
    ¬ HasNonconstantReduction u S ∧ ∀ d, reindex_eq_ordered_or_swapped (S.w d) b = reindex_eq_ordered_or_swapped S.projectedUnitValuation b := by
  obtain ⟨hbu, hUpperBound7, hsum, hpPow⟩ := pair_entries_sum_properties hs hb
  have hbNeZero : ∀ k, b k ≠ 0 := fun k => by obtain ⟨j, hj⟩ := hbu k; rw [hj]; exact hs.ne j
  have hO : S.projectedUnitValuation (u 0 + u 1) < n746359 S.projectedUnitValuation u := hN.2.2.2.2.2.1.2.1
  have hle : ∀ k, S.projectedUnitValuation (b k) ≤ n746359 S.projectedUnitValuation u := fun k => by
    obtain ⟨j, hj⟩ := hbu k
    rw [hj]
    exact Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ j)
  obtain ⟨hInvJNonneg, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.projectedUnitValuation (u i)
  have hM : ∃ k, S.projectedUnitValuation (b k) = n746359 S.projectedUnitValuation u := by
    obtain ⟨k, hk⟩ := hUpperBound7 hInvJNonneg
    exact ⟨k, by rw [← hk]; exact hj0.symm⟩
  have hPair2 : S.projectedUnitValuation (b 0 + b 1) < n746359 S.projectedUnitValuation u := by
    rcases hpPow with h | h <;> rw [h]
    · exact hO
    · rwa [Valuation.map_neg]
  have hNonzero : S.projectedUnitValuation (b 0) ≠ S.projectedUnitValuation (b 1) := fun h => hQ (by rw [h])
  have hmax : S.projectedUnitValuation (b 0 + b 1) = max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) :=
    Valuation.map_add_of_distinct_val _ hNonzero
  have hNonneg6 : S.projectedUnitValuation (b 0) < n746359 S.projectedUnitValuation u := lt_of_le_of_lt (hmax ▸ le_max_left _ _) hPair2
  have hb1 : S.projectedUnitValuation (b 1) < n746359 S.projectedUnitValuation u := lt_of_le_of_lt (hmax ▸ le_max_right _ _) hPair2
  have hSqrtLe4 : (b 0 + b 1) + b 3 + b 2 = 0 := by linear_combination hsum
  have hAuxBound2 : (b 0 + b 1) + b 2 + b 3 = 0 := by linear_combination hsum
  have h23 : S.projectedUnitValuation (b 2) = n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (b 3) = n746359 S.projectedUnitValuation u := by
    obtain ⟨k, hk⟩ := hM
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk hNonneg6.ne
    · exact absurd hk hb1.ne
    · exact ⟨hk, (valuation_eq_of_sum_zero_lt _ hAuxBound2 (hk ▸ hPair2)).trans hk⟩
    · exact ⟨(valuation_eq_of_sum_zero_lt _ hSqrtLe4 (hk ▸ hPair2)).trans hk, hk⟩
  have hProdLt : S.projectedUnitValuation (b 0 + b 1) < S.projectedUnitValuation (b 3) := h23.2 ▸ hPair2
  have htop : ∀ k, S.projectedUnitValuation (b k) = n746359 S.projectedUnitValuation u → b k = b 2 ∨ b k = b 3 := fun k hk => by
    revert hk
    fin_cases k <;> intro hk
    · exact absurd hk hNonneg6.ne
    · exact absurd hk hb1.ne
    · exact .inl rfl
    · exact .inr rfl
  have hpos : 0 < n746359 S.projectedUnitValuation u := lt_of_le_of_lt zero_le' hNonneg6
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨killing_inv_mul, hki⟩ := hUpperBound7 i
    rw [hki] at hi
    obtain ⟨mul_eq_add_pred_mul, hkj⟩ := hUpperBound7 j
    by_cases hjl : S.projectedUnitValuation (u j) < n746359 S.projectedUnitValuation u
    · refine hj 0 ?_
      rw [map_zero, sub_zero, map_div₀, hki, hi, div_lt_one₀ hpos]
      exact hjl
    · have hjProp : S.projectedUnitValuation (b mul_eq_add_pred_mul) = n746359 S.projectedUnitValuation u := le_antisymm (hle mul_eq_add_pred_mul) (hkj ▸ not_lt.1 hjl)
      have hLeftNeZero := hbNeZero 2
      have huThreeVal := hbNeZero 3
      have hOff2 : S.projectedUnitValuation (b 2 + b 3) < n746359 S.projectedUnitValuation u := by
        rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg]
        exact hPair2
      rw [hki, hkj] at hj
      rcases htop killing_inv_mul hi with e1 | e1 <;> rcases htop mul_eq_add_pred_mul hjProp with e2 | e2 <;> rw [e1, e2] at hj
      · exact hj 1 (by rw [div_self hLeftNeZero, map_one, sub_self, map_zero]; exact zero_lt_one)
      · refine hj (-1) ?_
        rw [show b 3 / b 2 - algebraMap K F (-1) = (b 2 + b 3) / b 2 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.1, div_lt_one₀ hpos]
        exact hOff2
      · refine hj (-1) ?_
        rw [show b 2 / b 3 - algebraMap K F (-1) = (b 2 + b 3) / b 3 by
          rw [map_neg, map_one]; field_simp; ring]
        rw [map_div₀, h23.2, div_lt_one₀ hpos]
        exact hOff2
      · exact hj 1 (by rw [div_self huThreeVal, map_one, sub_self, map_zero]; exact zero_lt_one)
  · have e2_zero : ¬ S.projectedUnitValuation (b 3) < S.projectedUnitValuation (b 2) := by rw [h23.1, h23.2]; exact lt_irrefl _
    have hNotLt32_2 : ¬ S.w d (b 3) < S.w d (b 2) := by
      rw [valuation_eq_of_sum_zero_lt _ hSqrtLe4 (directional_lt_of_base_lt                          S d hProdLt)]
      exact lt_irrefl _
    by_cases h : S.projectedUnitValuation (b 1) < S.projectedUnitValuation (b 0)
    · have h' : S.w d (b 1) < S.w d (b 0) := directional_lt_of_base_lt          S d h
      simp only [reindex_eq_ordered_or_swapped, if_pos h, if_pos h', if_neg         hNotLt32_2, if_neg e2_zero]
    · have h'' : S.projectedUnitValuation (b 0) < S.projectedUnitValuation (b 1) := lt_of_le_of_ne (not_lt.1 h) hNonzero
      have h' : ¬ S.w d (b 1) < S.w d (b 0) := not_lt.2       (directional_lt_of_base_lt S d h'').le
      simp only [reindex_eq_ordered_or_swapped, if_neg h, if_neg h', if_neg         hNotLt32_2, if_neg e2_zero]

theorem shift_rel_mul {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ secondaryOrder a' = -secondaryOrder a ∧ size2 a' = size2 a - len * secondaryOrder a)
    (hb : (b = 0 ↔ b' = 0) ∧ secondaryOrder b' = -secondaryOrder b ∧ size2 b' = size2 b - len * secondaryOrder b) :
    (a * b = 0 ↔ a' * b' = 0) ∧ secondaryOrder (a' * b') = -secondaryOrder (a * b) ∧
      size2 (a' * b') = size2 (a * b) - len * secondaryOrder (a * b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have hAtZero : a' = 0 ∨ b' = 0 := h0.imp ha.1.1 hb.1.1
    have e1 : a * b = 0 := mul_eq_zero.2 h0
    have e2 : a' * b' = 0 := mul_eq_zero.2 hAtZero
    rw [e1, e2]
    simp [secondaryOrder, size2]
  · rw [not_or] at h0
    have na' : a' ≠ 0 := fun h => h0.1 (ha.1.2 h)
    have nonzero2 : b' ≠ 0 := fun h => h0.2 (hb.1.2 h)
    refine ⟨⟨fun h => absurd h (mul_ne_zero h0.1 h0.2),
      fun h => absurd h (mul_ne_zero na' nonzero2)⟩, ?_, ?_⟩
    · rw [valuationOrder_mul3 na' nonzero2, valuationOrder_mul3 h0.1 h0.2, ha.2.1, hb.2.1]; ring
    · rw [dim_mul18 na' nonzero2, dim_mul18 h0.1 h0.2, valuationOrder_mul3 h0.1 h0.2, ha.2.2, hb.2.2]; push_cast; ring

theorem shift_rel_pow {len : ℝ} {a a' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ secondaryOrder a' = -secondaryOrder a ∧ size2 a' = size2 a - len * secondaryOrder a) (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ secondaryOrder (a' ^ n) = -secondaryOrder (a ^ n) ∧
      size2 (a' ^ n) = size2 (a ^ n) - len * secondaryOrder (a ^ n) := by
  induction n with
  | zero => simp [valuationOrder_one3, dim_one13]
  | succ n ih => rw [pow_succ, pow_succ]; exact shift_rel_mul ih ha

theorem shift_rel_div {len : ℝ} {a a' b b' : Γ}
    (ha : (a = 0 ↔ a' = 0) ∧ secondaryOrder a' = -secondaryOrder a ∧ size2 a' = size2 a - len * secondaryOrder a)
    (hb : (b = 0 ↔ b' = 0) ∧ secondaryOrder b' = -secondaryOrder b ∧ size2 b' = size2 b - len * secondaryOrder b) :
    (a / b = 0 ↔ a' / b' = 0) ∧ secondaryOrder (a' / b') = -secondaryOrder (a / b) ∧
      size2 (a' / b') = size2 (a / b) - len * secondaryOrder (a / b) := by
  by_cases nb : b = 0
  · rw [nb, hb.1.1 nb, div_zero, div_zero]
    simp [secondaryOrder, size2]
  have nonzero2 : b' ≠ 0 := fun h => nb (hb.1.2 h)
  have inv : ∀ c : Γ, c ≠ 0 → secondaryOrder c⁻¹ = -secondaryOrder c ∧ size2 c⁻¹ = -size2 c := fun c hc => by
    have h1 := valuationOrder_mul3 (inv_ne_zero hc) hc
    have h2 := dim_mul18 (inv_ne_zero hc) hc
    rw [inv_mul_cancel₀ hc, valuationOrder_one3] at h1
    rw [inv_mul_cancel₀ hc, dim_one13] at h2
    exact ⟨by linarith, by linarith⟩
  have hi : (b⁻¹ = 0 ↔ b'⁻¹ = 0) ∧ secondaryOrder b'⁻¹ = -secondaryOrder b⁻¹ ∧
      size2 b'⁻¹ = size2 b⁻¹ - len * secondaryOrder b⁻¹ := by
    refine ⟨by simp [nb, nonzero2], ?_, ?_⟩
    · rw [(inv b nb).1, (inv b' nonzero2).1, hb.2.1]
    · rw [(inv b nb).2, (inv b' nonzero2).2, (inv b nb).1, hb.2.2]; push_cast; ring
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact shift_rel_mul ha hi

theorem blockVector_ratio_mem_coneGenerators {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    logDeriv2 D (u i / u j) ∈ DiophantineExamples.comparisonList D δ u := by
  unfold DiophantineExamples.comparisonList
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i,
    List.mem_finRange i, ?_⟩))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨j, rfl⟩))

theorem sorted_shift_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (w w' : Valuation F Γ) (δ : F → F)
    (len : ℝ) (H : ∀ g ∈ fourthPowerComparisonSet D δ u, secondaryOrder (w' g) = -secondaryOrder (w g) ∧
      size2 (w' g) = size2 (w g) - len * secondaryOrder (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1))
    (b : Fin 4 → F) (hb : b ∈ [u, swapPairs3 u]) :
    reindex_eq_ordered_or_swapped w' b = reindex_eq_ordered_or_swapped w b ∧ ∀ g ∈ [reindex_eq_ordered_or_swapped w b 0 / reindex_eq_ordered_or_swapped w b 1,
            reindex_eq_ordered_or_swapped w b 0 / reindex_eq_ordered_or_swapped w b 1 * normalizedLogDerivRatio D (reindex_eq_ordered_or_swapped w b) ^ 8,
            reindex_eq_ordered_or_swapped w b 0 / reindex_eq_ordered_or_swapped w b 1 * normalizedHalfSymbol D δ (reindex_eq_ordered_or_swapped w b) ^ 8],
      secondaryOrder (w' g) = -secondaryOrder (w g) ∧ size2 (w' g) = size2 (w g) - len * secondaryOrder (w g) := by
  have G : ∀ g ∈ fourthPowerComparisonSet D δ u, (w g = 0 ↔ w' g = 0) ∧ secondaryOrder (w' g) = -secondaryOrder (w g) ∧
      size2 (w' g) = size2 (w g) - len * secondaryOrder (w g) := fun g hg =>
    ⟨by simp, (H g hg).1, (H g hg).2.1⟩
  have mu : ∀ i, u i ∈ fourthPowerComparisonSet D δ u := fun i =>
    mem_combos_of_mem (by norm_num) (List.mem_append_left _ (mem_coneGenerators D δ u i))
  have hA : ∀ i j, w (u i) < w (u j) ↔ w' (u i) < w' (u j) := fun i j => by
    have h := (H _ (div_mem_combos_of_mem (by norm_num) (List.mem_append_left _ (mem_coneGenerators D δ u j))
      (List.mem_append_left _ (mem_coneGenerators D δ u i)) (hs.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i])),
      div_le_one₀ (zero_lt_iff.2 (by simp [hs.ne i]))] at h
    rw [← not_le, ← not_le, h]
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Perm (Fin 4), b = u ∘ ρ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ⟨1, rfl⟩
    · refine ⟨swap 0 2 * swap 1 3, funext fun i => ?_⟩
      fin_cases i <;> simp [swapPairs3, Equiv.swap_apply_def]
  have hRangeAux6 : reindex_eq_ordered_or_swapped w (u ∘ ρ) = reindex_eq_ordered_or_swapped w' (u ∘ ρ) := by
    simp only [reindex_eq_ordered_or_swapped, Function.comp_apply, hA]
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), reindex_eq_ordered_or_swapped w (u ∘ ρ) = u ∘ τ := by
    unfold reindex_eq_ordered_or_swapped
    split_ifs
    · exact ⟨ρ * swap 0 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * swap 0 1 * 1, rfl⟩
    · exact ⟨ρ * 1 * swap 2 3, rfl⟩
    · exact ⟨ρ * 1 * 1, rfl⟩
  refine ⟨hRangeAux6.symm, ?_⟩
  rw [hτ]
  have hBlockRatioMem : ∀ i j, logDeriv2 D (u i / u j) ∈ fourthPowerComparisonSet D δ u := fun i j =>
    mem_combos_of_mem (by norm_num) (List.mem_append_left _ (blockVector_ratio_mem_coneGenerators D δ u i j))
  have gj : normalizedHalfSymbol D δ (u ∘ τ) ∈ fourthPowerComparisonSet D δ u :=
    mem_combos_of_mem (by norm_num) (List.mem_append_right _ (List.mem_flatMap.2 ⟨⇑τ, by simp, by simp⟩))
  have hPowBound2 := shift_rel_div (G _ (mu (τ 0))) (G _ (mu (τ 1)))
  have htA := shift_rel_div (G _ (hBlockRatioMem (τ 0) (τ 1))) (G _ (hBlockRatioMem (τ 1) (τ 3)))
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · simp only [Function.comp_apply, map_div₀]
    exact hPowBound2.2
  · simp only [normalizedLogDerivRatio, lam, Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (shift_rel_mul hPowBound2 (shift_rel_pow htA 8)).2
  · simp only [Function.comp_apply, map_mul, map_pow, map_div₀]
    exact (shift_rel_mul hPowBound2 (shift_rel_pow (G _ gj) 8)).2

theorem edge_sorted_shift_relation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) {B : Set F}
    (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (hb : b ∈ [u, swapPairs3 u]) :
    reindex_eq_ordered_or_swapped ((C.S e'.1).w e'.2) b = reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b ∧ (C.S e'.1).δ e'.2 = (C.S e.1).δ e.2 ∧
    ∃ len : ℝ, 0 < len ∧ ∀ g ∈ [reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b 0 / reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b 1,
        reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b 0 / reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b 1 * normalizedLogDerivRatio D (reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b) ^ 8,
        reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b 0 / reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b 1 *
          normalizedHalfSymbol D ((C.S e.1).δ e.2) (reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b) ^ 8],
      secondaryOrder ((C.S e'.1).w e'.2 g) = -secondaryOrder ((C.S e.1).w e.2 g) ∧
      size2 ((C.S e'.1).w e'.2 g) = size2 ((C.S e.1).w e.2 g) - len * secondaryOrder ((C.S e.1).w e.2 g) := by
  obtain ⟨hδ, -, len, hlen, H⟩ := C.edge e e' he
  have R := sorted_shift_relation hs ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) len
    (fun g hg => H g hg) b hb
  exact ⟨R.1, hδ.symm, len, hlen, R.2⟩

theorem correction_terms_mem_subalgebra {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R) (s : Fin 4 → F)
    (hs : ∀ i, s i ∈ R ∧ (s i)⁻¹ ∈ R) (hl : (lam D s)⁻¹ ∈ R) :
    s 0 / s 1 * normalizedLogDerivRatio D s ^ 8 ∈ R ∧ s 0 / s 1 * normalizedHalfSymbol D δ s ^ 8 ∈ R := by
  have hc : ∀ c : K, algebraMap K F c ∈ R := R.algebraMap_mem
  have h2' : (2 : F)⁻¹ ∈ R := by have := hc 2⁻¹; rwa [map_inv₀, map_ofNat] at this
  have hd : ∀ a b : F, a ∈ R → b⁻¹ ∈ R → a / b ∈ R := fun a b ha hb => by
    rw [div_eq_mul_inv]; exact R.mul_mem ha hb
  have hDivEq2 : ∀ i j, s i / s j ∈ R ∧ (s i / s j)⁻¹ ∈ R := fun i j => by
    rw [inv_div]
    exact ⟨hd _ _ (hs i).1 (hs j).2, hd _ _ (hs j).1 (hs i).2⟩
  have hom : ∀ i j, logDeriv2 D (s i / s j) ∈ R := fun i j => hd _ _ (hR _ (hDivEq2 i j).1).1 (hDivEq2 i j).2
  have htA : normalizedLogDerivRatio D s ∈ R := hd _ _ (hom 0 1) hl
  have hValMem2 : normalizedHalfSymbol D δ s ∈ R := by
    have a := hDivEq2 0 1
    have b := hDivEq2 1 3
    refine hd _ _ (hd _ _ (hd _ _ (R.sub_mem (R.mul_mem (hR _ a.1).2 (hR _ b.1).1)
      (R.mul_mem (hR _ b.1).2 (hR _ a.1).1)) ?_) h2') hl
    rw [mul_inv]; exact R.mul_mem a.2 b.2
  exact ⟨R.mul_mem (hDivEq2 0 1).1 (R.pow_mem htA 8), R.mul_mem (hDivEq2 0 1).1 (R.pow_mem hValMem2 8)⟩

theorem correction_terms_order_nonneg {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) {B : Set F} (hB : fourthPowerBaseSet D u ⊆ B)
    (S : DirectionalValuationSystem 2 K F D) (q : F → F) (d : S.Dir) (hf : HasStableBoundarySubalgebra S q B d) (b : Fin 4 → F)
    (hb : b ∈ [u, swapPairs3 u]) :
    0 ≤ secondaryOrder (S.w d (reindex_eq_ordered_or_swapped (S.w d) b 0 / reindex_eq_ordered_or_swapped (S.w d) b 1 * normalizedLogDerivRatio D (reindex_eq_ordered_or_swapped (S.w d) b) ^ 8)) ∧
    0 ≤ secondaryOrder (S.w d (reindex_eq_ordered_or_swapped (S.w d) b 0 / reindex_eq_ordered_or_swapped (S.w d) b 1 * normalizedHalfSymbol D (S.δ d) (reindex_eq_ordered_or_swapped (S.w d) b) ^ 8)) := by
  obtain ⟨R, hB', hR⟩ := hf
  have hb' : b = u ∨ b = swapPairs3 u := by simpa using hb
  have hlist : ∀ i, ∃ k, b i = u k := fun i => by
    rcases hb' with rfl | rfl
    · exact ⟨i, rfl⟩
    · fin_cases i
      exacts [⟨2, by simp [swapPairs3]⟩, ⟨3, by simp [swapPairs3]⟩, ⟨0, by simp [swapPairs3]⟩,
        ⟨1, by simp [swapPairs3]⟩]
  have hRangeAux6 : ∀ i, ∃ k, reindex_eq_ordered_or_swapped (S.w d) b i = u k := fun i => by
    simp only [reindex_eq_ordered_or_swapped, Function.comp_apply]; exact hlist _
  have hu' : ∀ k, u k ∈ R ∧ (u k)⁻¹ ∈ R := fun k =>
    hB' _ (hB (Set.mem_union_left _ (Or.inl ⟨k, rfl⟩)))
  obtain ⟨a, ha⟩ := hRangeAux6 1
  obtain ⟨c, hc⟩ := hRangeAux6 3
  have hl : lam D (reindex_eq_ordered_or_swapped (S.w d) b) = logDeriv2 D (u a / u c) := by unfold lam; rw [ha, hc]
  have hm := correction_terms_mem_subalgebra R (S.δ d) (fun g hg => ⟨(hR g hg).1, (hR g hg).2.1⟩)
    (reindex_eq_ordered_or_swapped (S.w d) b) (fun i => by obtain ⟨k, hk⟩ := hRangeAux6 i; rw [hk]; exact hu' k)
    (by rw [hl]; exact (hB' _ (hB (Set.mem_union_right _ (Or.inl ⟨a, c, rfl⟩)))).2)
  exact ⟨(hR _ hm.1).2.2.2, (hR _ hm.2).2.2.2⟩

theorem correction_terms_order_nonneg_of_frob {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (hu : AtNormalizedPlaces K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : DirectionalValuationSystem 2 K F D) (hN : UniformValuationHypotheses u S L Θ) (hEZ : DirectionalOrderEstimates) (d : S.Dir) (q : F → F)
    (productConfig : HasCompatibleBoundaryPlace S q (fourthPowerComparisonSet D (S.δ d) u) d) (b : Fin 4 → F) (hb : b ∈ [u, swapPairs3 u])
    (hy : orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b ≠ 0) (hy0 : secondaryOrder (orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b) = 0) :
    0 ≤ secondaryOrder (S.w d (reindex_eq_ordered_or_swapped (S.w d) b 0 / reindex_eq_ordered_or_swapped (S.w d) b 1 * normalizedLogDerivRatio D (reindex_eq_ordered_or_swapped (S.w d) b) ^ 8)) ∧
    0 ≤ secondaryOrder (S.w d (reindex_eq_ordered_or_swapped (S.w d) b 0 / reindex_eq_ordered_or_swapped (S.w d) b 1 * normalizedHalfSymbol D (S.δ d) (reindex_eq_ordered_or_swapped (S.w d) b) ^ 8)) := by
  have hb' : reindex_eq_ordered_or_swapped (S.w d) b ∈ [reindex_eq_ordered_or_swapped (S.w d) u, swapPairs3 (reindex_eq_ordered_or_swapped (S.w d) u)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl
    · exact .inl rfl
    · exact .inr (sortPairs_swapHalves_eq _ _)
  have hE := (hEZ K F D u hs S L Θ hN hu d q productConfig) _ hb'
  have hy' : hTripleLeQuadruple D (S.w d) (S.δ d) (reindex_eq_ordered_or_swapped (S.w d) b) ≠ 0 := hy
  have hValNeZero : secondaryOrder (hTripleLeQuadruple D (S.w d) (S.δ d) (reindex_eq_ordered_or_swapped (S.w d) b)) = 0 := hy0
  apply hE.2.2.1
  by_cases h0 : secondaryOrder (S.w d (reindex_eq_ordered_or_swapped (S.w d) b 0 / reindex_eq_ordered_or_swapped (S.w d) b 1)) = 0
  · rw [h0]; exact dvd_zero 8
  · have hMulLe33 := (hE.2.2.2 h0 hy' hValNeZero).1
    rw [hMulLe33]

theorem dim_le_of_le12 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rcases (le_iff_dim_lt_or_dim_eq_and_order_le ha hb).1 h with h | h
  · exact h.le
  · exact h.1.le

theorem dim_div_eq_sub2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (a / b) = size2 a - size2 b := by
  have h := dim_mul18 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem sortPairs_first_sum {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    reindex_eq_ordered_or_swapped w b 0 + reindex_eq_ordered_or_swapped w b 1 = b 0 + b 1 := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [reindex_eq_ordered_or_swapped, h1, h2, Equiv.swap_apply_def, add_comm]

theorem sortPairs_second_le {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (reindex_eq_ordered_or_swapped w b 2) ≤ w (reindex_eq_ordered_or_swapped w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [reindex_eq_ordered_or_swapped, h1, h2, Equiv.swap_apply_def]
  · exact h2.le
  · exact not_lt.1 h2
  · exact h2.le
  · exact not_lt.1 h2

theorem maxEntry_le_of_subset {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : n746359 w a ≤ n746359 w b :=
  Finset.sup_le fun i _ => by
    obtain ⟨j, hj⟩ := h i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem correction_terms_lt_one {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) {L Θ : Γ} (S : DirectionalValuationSystem 2 K F D)
    (hN : UniformValuationHypotheses u S L Θ) (d : S.Dir) (b : Fin 4 → F) (hb : b ∈ [u, swapPairs3 u])
    (h1 : S.w d (reindex_eq_ordered_or_swapped (S.w d) b 0 / reindex_eq_ordered_or_swapped (S.w d) b 1) < 1)
    (h0 : size2 (S.w d (reindex_eq_ordered_or_swapped (S.w d) b 0 / reindex_eq_ordered_or_swapped (S.w d) b 1)) = 0) :
    S.w d (reindex_eq_ordered_or_swapped (S.w d) b 0 / reindex_eq_ordered_or_swapped (S.w d) b 1 * normalizedLogDerivRatio D (reindex_eq_ordered_or_swapped (S.w d) b) ^ 8) < 1 ∧
    S.w d (reindex_eq_ordered_or_swapped (S.w d) b 0 / reindex_eq_ordered_or_swapped (S.w d) b 1 * normalizedHalfSymbol D (S.δ d) (reindex_eq_ordered_or_swapped (S.w d) b) ^ 8) < 1 := by
  obtain ⟨-, -, hThetaPos, hThetaUpper2, hThetaOne, -, imported_bound_spec⟩ := hN
  obtain ⟨-, hsum, hMatrixH, hHLocal⟩ := imported_bound_spec d
  have hNonneg6 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [swapPairs3, hs.ne]
  have hErrorBound : LocalRadiusBounds D (S.w d) (S.δ d) (reindex_eq_ordered_or_swapped (S.w d) b) Θ ∧ S.w d (b 0 + b 1) < n746359 (S.w d) b := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact ⟨hMatrixH, hsum⟩
    · rw [List.mem_singleton.1 h, CorrectionChain.sortPairs_swapHalves_eq]
      refine ⟨hHLocal, ?_⟩
      have h4 := hs.eq
      simp only [Fin.sum_univ_four] at h4
      have e1 : swapPairs3 u 0 + swapPairs3 u 1 = -(u 0 + u 1) := by
        simp only [swapPairs3]; simp; linear_combination h4
      have e2 : n746359 (S.w d) (swapPairs3 u) = n746359 (S.w d) u := le_antisymm
        (maxEntry_le_of_subset _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
        (maxEntry_le_of_subset _ _ _ fun i => ⟨![2, 3, 0, 1] i, by fin_cases i <;> rfl⟩)
      rw [e1, Valuation.map_neg, e2]; exact hsum
  obtain ⟨hH, hsb⟩ := hErrorBound
  set w := S.w d with hw
  set b' := reindex_eq_ordered_or_swapped w b with hb'
  have hbNe : ∀ i, b' i ≠ 0 := fun i => by
    obtain ⟨j, hj⟩ := (CorrectionChain.sortPairs_perm_entries w b i).1
    rw [hb', hj]; exact hNonneg6 j
  have hnA : n746359 w b' = n746359 w b := le_antisymm
    (maxEntry_le_of_subset w _ _ fun i => (CorrectionChain.sortPairs_perm_entries w b i).1)
    (maxEntry_le_of_subset w _ _ fun i => by
      obtain ⟨j, hj⟩ := (CorrectionChain.sortPairs_perm_entries w b i).2; exact ⟨j, hj.symm⟩)
  have hMax01Lt : w (b' 0) < w (b' 1) := by
    have hFirst := h1
    rw [map_div₀] at hFirst
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hbNe 1)))).1 hFirst
  have hC1_2 : w (b' 1) < n746359 w b' := by
    rw [← Valuation.map_add_eq_of_lt_right w hMax01Lt, hb', sortPairs_first_sum, ← hb', hnA]
    exact hsb
  have h3 : w (b' 3) = n746359 w b' := by
    by_contra hNonzero
    have hle : w (b' 3) ≤ n746359 w b' := Finset.le_sup (f := fun i => w (b' i)) (Finset.mem_univ 3)
    have hThreeLt := lt_of_le_of_ne hle hNonzero
    have : n746359 w b' < n746359 w b' := by
      refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hC1_2)).2 fun i _ => ?_
      fin_cases i
      · exact lt_trans hMax01Lt hC1_2
      · exact hC1_2
      · exact lt_of_le_of_lt (sortPairs_second_le w b) hThreeLt
      · exact hThreeLt
    exact lt_irrefl _ this
  obtain ⟨hc1, -, hc3, hcFour, -⟩ := hH h3
  have hValTwo2 : S.projectedUnitValuation 2 ≠ 0 := (map_ne_zero _).2 (two_ne_zero_of_charZero (K := K))
  have hTwoNe2 : (2 : F) ≠ 0 := fun h => hValTwo2 (by rw [h, map_zero])
  have hWeightAux4 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 hTwoNe2
  have hDimTwoNeg : size2 (w 2) < 0 := by
    rw [hw, S.size]
    have hOff2 := S.small
    have ho := S.real2 2
    simp only [Nat.cast_ofNat] at hOff2
    rcases (lt_iff_dim_lt_or_order_gt hValTwo2 one_ne_zero).1 hOff2 with h | h
    · rwa [dim_one13] at h
    · rw [valuationOrder_one3, ho] at h; exact absurd h.2 (lt_irrefl 0)
  have hDimThetaNeg2 : size2 Θ < 0 := by
    rcases (lt_iff_dim_lt_or_order_gt hThetaPos one_ne_zero).1 hThetaOne with h | h
    · rwa [dim_one13] at h
    · rw [valuationOrder_one3, hThetaUpper2] at h; exact absurd h.2 (lt_irrefl 0)
  have hNonneg : w (b' 0 / b' 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero (hbNe 0) (hbNe 1))
  have hRatioOrderPos2 : 0 < secondaryOrder (w (b' 0 / b' 1)) := by
    rcases (lt_iff_dim_lt_or_order_gt hNonneg one_ne_zero).1 h1 with h | h
    · rw [dim_one13, h0] at h; exact absurd h (lt_irrefl 0)
    · exact h.2
  constructor
  · by_cases hX : w (b' 0 / b' 1 * normalizedLogDerivRatio D b' ^ 8) = 0
    · rw [hX]; exact zero_lt_one
    have key : w (b' 0 / b' 1 * normalizedLogDerivRatio D b' ^ 7) ^ 8 =
        w (b' 0 / b' 1 * normalizedLogDerivRatio D b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have hT : w (b' 0 / b' 1 * normalizedLogDerivRatio D b' ^ 7) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hX) hNonneg k.symm
    have hl := congrArg size2 key
    rw [dim_pow hT, dim_mul18 (pow_ne_zero _ hX) hNonneg, dim_pow hX, h0] at hl
    have hRBound : w (b' 1 / b' 3) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (div_ne_zero (hbNe 1) (hbNe 3))
    have hReal : size2 Θ ≤ size2 (w (b' 1 / b' 3)) := dim_le_of_le12 hThetaPos hc1
    have hM : size2 (max (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7)) < 0 := by
      rcases max_choice (w 2 ^ 7 * Θ ^ 4 / w (b' 1 / b' 3) ^ 3) (Θ ^ 7) with h | h <;> rw [h]
      · rw [dim_div_eq_sub2 (mul_ne_zero (pow_ne_zero _ hWeightAux4) (pow_ne_zero _ hThetaPos))
          (pow_ne_zero _ hRBound), dim_mul18 (pow_ne_zero _ hWeightAux4) (pow_ne_zero _ hThetaPos), dim_pow hWeightAux4,
          dim_pow hThetaPos, dim_pow hRBound]
        push_cast; linarith
      · rw [dim_pow hThetaPos]; push_cast; linarith
    have hTLower := dim_le_of_le12 hT hc3
    push_cast at hl
    exact CorrectionChain.lt_one_of_dim_neg4 (by linarith)
  · by_cases hY : w (b' 0 / b' 1 * normalizedHalfSymbol D (S.δ d) b' ^ 8) = 0
    · rw [hY]; exact zero_lt_one
    have key : w ((b' 0 / b' 1) ^ 2 * normalizedHalfSymbol D (S.δ d) b' ^ 14) ^ 4 =
        w (b' 0 / b' 1 * normalizedHalfSymbol D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) := by
      rw [← map_pow, ← map_pow, ← map_mul]; congr 1; ring
    have hIndexJ : w ((b' 0 / b' 1) ^ 2 * normalizedHalfSymbol D (S.δ d) b' ^ 14) ≠ 0 := fun h => by
      have k := key
      rw [h, zero_pow (by norm_num)] at k
      exact mul_ne_zero (pow_ne_zero _ hY) hNonneg k.symm
    have hl := congrArg size2 key
    rw [dim_pow hIndexJ, dim_mul18 (pow_ne_zero _ hY) hNonneg, dim_pow hY, h0] at hl
    push_cast at hl
    rcases max_choice (w 2 ^ 7) (w (b' 0 / b' 1) ^ 2) with h | h <;> rw [h] at hcFour
    · have hJLog := dim_le_of_le12 hIndexJ hcFour
      rw [dim_pow hWeightAux4] at hJLog
      push_cast at hJLog
      exact CorrectionChain.lt_one_of_dim_neg4 (by linarith)
    · have hMulLe33 : w (b' 0 / b' 1 * normalizedHalfSymbol D (S.δ d) b' ^ 8) ^ 7 * w (b' 0 / b' 1) ≤
          w (b' 0 / b' 1) ^ 8 := by
        rw [← key, show w (b' 0 / b' 1) ^ 8 = (w (b' 0 / b' 1) ^ 2) ^ 4 by rw [← pow_mul]]
        exact pow_le_pow_left' hcFour 4
      rcases (le_iff_dim_lt_or_dim_eq_and_order_le (mul_ne_zero (pow_ne_zero _ hY) hNonneg) (pow_ne_zero _ hNonneg)).1 hMulLe33 with h | h
      · rw [dim_mul18 (pow_ne_zero _ hY) hNonneg, dim_pow hY, dim_pow hNonneg, h0] at h
        push_cast at h
        exact CorrectionChain.lt_one_of_dim_neg4 (by linarith)
      · obtain ⟨hlg, reduction_main2⟩ := h
        rw [valuationOrder_mul3 (pow_ne_zero _ hY) hNonneg, valuationOrder_pow2 hY, valuationOrder_pow2 hNonneg] at reduction_main2
        rw [dim_mul18 (pow_ne_zero _ hY) hNonneg, dim_pow hY, dim_pow hNonneg, h0] at hlg
        push_cast at reduction_main2 hlg
        refine (lt_iff_dim_lt_or_order_gt hY one_ne_zero).2 (.inr ⟨?_, ?_⟩)
        · rw [dim_one13]; linarith
        · rw [valuationOrder_one3]; linarith

theorem correction_difference_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (ψ : F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : (2 : F) ≠ 0)
    (hl : lam D u ≠ 0) :
    normalizedHalfSymbol D δ u - normalizedHalfSymbol D δ' u =
      (δ (u 0 / u 1) - δ' (u 0 / u 1) - ψ * D (u 0 / u 1)) / (2 * (u 0 / u 1)) -
        (δ (u 1 / u 3) - δ' (u 1 / u 3) - ψ * D (u 1 / u 3)) / (2 * (u 1 / u 3)) * normalizedLogDerivRatio D u := by
  have hg : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hh : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  simp only [normalizedHalfSymbol, halfSymbol, symbol, normalizedLogDerivRatio, lam, logDeriv2] at hl ⊢
  generalize u 0 / u 1 = g at hg hl ⊢
  generalize u 1 / u 3 = h at hh hl ⊢
  have hDEstimate : D h ≠ 0 := by
    intro e
    simp [e] at hl
  field_simp
  ring

theorem valuation_div_two_mul_le_one {F : Type} [Field F] (v : Valuation F Γ) (x g : F)
    (h : v x ≤ v 2 * v g) : v (x / (2 * g)) ≤ 1 := by
  rw [map_div₀, map_mul]
  exact div_le_one_of_le₀ h zero_le

theorem dim_lt_of_correction_bounds {X T A J : Γ} (hX : X ≠ 0) (hSizeBound2 : X ≤ max 1 T) (hNonneg : A ≠ 0)
    (hAOpen : secondaryOrder A = 0) (hLeT : secondaryOrder (A * T ^ 8) = 0) (hA : A < 1) (ht : A * T ^ 8 < 1)
    (hj : 1 ≤ A * J ^ 8) : size2 X < size2 J := by
  have hIndexJ : J ≠ 0 := by
    rintro rfl
    simp at hj
  have hlAux : size2 A < 0 := by
    rcases (lt_iff_dim_lt_or_order_gt hNonneg one_ne_zero).1 hA with c | ⟨_, c⟩
    · simpa [dim_one13] using c
    · rw [valuationOrder_one3, hAOpen] at c
      exact absurd c (lt_irrefl 0)
  have hDvd : A * J ^ 8 ≠ 0 := mul_ne_zero hNonneg (pow_ne_zero _ hIndexJ)
  have hDimJPow := dim_pow hIndexJ 8
  push_cast at hDimJPow
  have hDimAJNonneg : 0 ≤ size2 A + 8 * size2 J := by
    rcases (le_iff_dim_lt_or_dim_eq_and_order_le one_ne_zero hDvd).1 hj with c | ⟨c, _⟩
    · rw [dim_one13, dim_mul18 hNonneg (pow_ne_zero _ hIndexJ), hDimJPow] at c
      linarith
    · rw [dim_one13, dim_mul18 hNonneg (pow_ne_zero _ hIndexJ), hDimJPow] at c
      linarith
  have hX1 : X ≤ 1 → size2 X ≤ 0 := by
    intro h
    rcases (le_iff_dim_lt_or_dim_eq_and_order_le hX one_ne_zero).1 h with c | ⟨c, _⟩
    · rw [dim_one13] at c
      linarith
    · rw [dim_one13] at c
      linarith
  by_cases hT : T = 0
  · subst hT
    rw [max_eq_left zero_le] at hSizeBound2
    have := hX1 hSizeBound2
    linarith
  · have hATPowNe : A * T ^ 8 ≠ 0 := mul_ne_zero hNonneg (pow_ne_zero _ hT)
    have hDimTPow := dim_pow hT 8
    push_cast at hDimTPow
    have hDimATNeg : size2 A + 8 * size2 T < 0 := by
      rcases (lt_iff_dim_lt_or_order_gt hATPowNe one_ne_zero).1 ht with c | ⟨_, c⟩
      · rw [dim_one13, dim_mul18 hNonneg (pow_ne_zero _ hT), hDimTPow] at c
        exact c
      · rw [valuationOrder_one3, hLeT] at c
        exact absurd c (lt_irrefl 0)
    rcases le_max_iff.1 hSizeBound2 with h | h
    · have := hX1 h
      linarith
    · rcases (le_iff_dim_lt_or_dim_eq_and_order_le hX hT).1 h with c | ⟨c, _⟩
      · linarith
      · linarith

theorem directional_correction_eq {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D :
    Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hA : S.projectedUnitValuation (u 0 / u 1) < 1)
    (ht : S.projectedUnitValuation (u 0 / u 1 * normalizedLogDerivRatio D u ^ 8) < 1) (d : S.Dir)
    (hj : 1 ≤ S.projectedUnitValuation (u 0 / u 1 * normalizedHalfSymbol D (S.δ d) u ^ 8)) (d' : S.Dir) :
    S.w d' (u 0 / u 1 * normalizedHalfSymbol D (S.δ d') u ^ 8) = S.w d' (u 0 / u 1 * normalizedHalfSymbol D (S.δ d) u ^ 8) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨φ', hφ'⟩ := S.compat d'
  simp only [Nat.cast_ofNat] at hφ hφ'
  suffices key : S.w d' (normalizedHalfSymbol D (S.δ d') u) = S.w d' (normalizedHalfSymbol D (S.δ d) u) by
    rw [map_mul, map_mul, map_pow, map_pow, key]
  by_cases hab : normalizedHalfSymbol D (S.δ d) u = normalizedHalfSymbol D (S.δ d') u
  · rw [hab]
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hl : lam D u ≠ 0 := by
    intro hl
    apply hab
    simp [normalizedHalfSymbol, hl]
  have hd := correction_difference_formula D (S.δ d) (S.δ d') (φ - φ') u hu hTwoNe2 hl
  have hBounded3 : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ d' g - (φ - φ') * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := by
    intro g
    have e : S.δ d g - S.δ d' g - (φ - φ') * D g =
        (S.δ d g - S.δ0 g - φ * D g) - (S.δ d' g - S.δ0 g - φ' * D g) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (hφ g) (hφ' g))
  have hX : S.projectedUnitValuation (normalizedHalfSymbol D (S.δ d) u - normalizedHalfSymbol D (S.δ d') u) ≤ max 1 (S.projectedUnitValuation (normalizedLogDerivRatio D u)) := by
    rw [hd]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · exact valuation_div_two_mul_le_one _ _ _ (hBounded3 _)
    · rw [map_mul]
      exact mul_le_of_le_one_left'
        (valuation_div_two_mul_le_one _ _ _ (hBounded3 _))
  have hNonzero : normalizedHalfSymbol D (S.δ d) u - normalizedHalfSymbol D (S.δ d') u ≠ 0 := sub_ne_zero.2 hab
  have hNonneg : S.projectedUnitValuation (u 0 / u 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (hu 0) (hu 1))
  have hLeT := S.real2 (u 0 / u 1 * normalizedLogDerivRatio D u ^ 8)
  rw [map_mul, map_pow] at hLeT ht hj
  have hlt := dim_lt_of_correction_bounds ((Valuation.ne_zero_iff _).2 hNonzero) hX hNonneg (S.real2 _) hLeT hA ht hj
  have ha0 : normalizedHalfSymbol D (S.δ d) u ≠ 0 := by
    intro e
    rw [e, map_zero] at hj
    simp at hj
  have hw : S.w d' (normalizedHalfSymbol D (S.δ d) u - normalizedHalfSymbol D (S.δ d') u) < S.w d' (normalizedHalfSymbol D (S.δ d) u) := by
    refine (lt_iff_dim_lt_or_order_gt ((Valuation.ne_zero_iff _).2 hNonzero) ((Valuation.ne_zero_iff _).2 ha0)).2 (.inl ?_)
    rw [S.size, S.size]
    exact hlt
  have e : normalizedHalfSymbol D (S.δ d') u = normalizedHalfSymbol D (S.δ d) u - (normalizedHalfSymbol D (S.δ d) u - normalizedHalfSymbol D (S.δ d') u) := by ring
  rw [e]
  exact Valuation.map_sub_eq_of_lt_left _ hw

theorem dim_neg_inside_region {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B :
    Set F}
    {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T) (P : Set C.V) (val : (Σ x, (C.S x).Dir) → Γ)
    (h1 : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ size2 (val ⟨x, d⟩) →
      (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ size2 (val ⟨x, d'⟩) = size2 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ secondaryOrder (val ⟨x, d'⟩)) → ∀ d', secondaryOrder (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → e.1 ∈ P → val e ≠ 0 → val e' ≠ 0 ∧ secondaryOrder (val e') = -secondaryOrder (val e) ∧
      ∃ l : ℝ, 0 < l ∧ size2 (val e') = size2 (val e) - l * secondaryOrder (val e))
    (h3 : ∀ x ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ secondaryOrder (val ⟨x, d⟩))
    (h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → val e' < 1)
    (hout : ∃ x, x ∉ P) (e : Σ x, (C.S x).Dir) (he : e.1 ∈ P) (hNonzero : val e ≠ 0) : size2 (val e) < 0 :=
        by
  by_contra hc
  rw [not_lt] at hc
  have := C.finite
  let A : Set C.V := {x | x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ 0 ≤ size2 (val ⟨x, d⟩)}
  let m : C.V → ℝ := fun x => if h : x ∈ A then size2 (val ⟨x, h.2.choose⟩) else 0
  have hm : ∀ x ∈ P, ∀ d, val ⟨x, d⟩ ≠ 0 → 0 ≤ size2 (val ⟨x, d⟩) → m x = size2 (val ⟨x, d⟩) :=
    fun x hx d n c => by
      have h : x ∈ A := ⟨hx, d, n, c⟩
      simp only [m, dif_pos h]
      exact ((h1 x hx d n c).1 _).2
  obtain ⟨x0, ⟨hx0, d0, n1, valuation_second_log_deriv_diff_eq_one⟩, hx⟩ :=
    Set.exists_max_image A m (Set.toFinite _) ⟨e.1, he, e.2, hNonzero, hc⟩
  rw [hm x0 hx0 d0 n1 valuation_second_log_deriv_diff_eq_one] at hx
  set M := size2 (val ⟨x0, d0⟩)
  have top : ∀ x ∈ P, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ size2 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ size2 (val ⟨x, d⟩) = M ∧ secondaryOrder (val ⟨x, d⟩) = 0 := by
    rintro x hxP ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x hxP d n (by rw [c]; exact valuation_second_log_deriv_diff_eq_one)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    by_cases hE : ∃ e', C.Edge ⟨x, d'⟩ e'
    · obtain ⟨e', heBound2⟩ := hE
      obtain ⟨n', -, l, hl, el⟩ := h2 _ _ heBound2 hxP (p d').1
      by_contra hn
      have : (secondaryOrder (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < size2 (val e') := by rw [el, (p d').2, c]; nlinarith
      by_cases hP' : e'.1 ∈ P
      · have scaleK : 0 ≤ size2 (val ⟨e'.1, e'.2⟩) := valuation_second_log_deriv_diff_eq_one.trans lt.le
        exact absurd (hm e'.1 hP' e'.2 n' scaleK ▸ hx e'.1 ⟨hP', e'.2, n', scaleK⟩) (not_le.2 lt)
      · have hOneLt3 : 1 < val e' := (lt_iff_dim_lt_or_order_gt one_ne_zero n').2 (.inl (by rw [dim_one13]; linarith))
        exact absurd (h4 _ _ heBound2 hxP hP') (not_lt.2 hOneLt3.le)
    · exact h3 x hxP d' hE
  have all := induction_on_edges C (fun x => x ∈ P ∧ ∃ d, val ⟨x, d⟩ ≠ 0 ∧ size2 (val ⟨x, d⟩) = M)
    (fun e e' heBound2 h => by
      obtain ⟨n, c, o⟩ := top _ h.1 h.2 e.2
      obtain ⟨n', o', l, -, el⟩ := h2 _ _ heBound2 h.1 n
      have eq_zero_of_vanishing_on_point_tower : size2 (val e') = M := by
        rw [el, show secondaryOrder (val e) = 0 from o, show size2 (val e) = M from c]; simp
      have hP' : e'.1 ∈ P := by
        by_contra hP'
        have hUnitPoint : secondaryOrder (val e') = 0 := by rw [o', show secondaryOrder (val e) = 0 from o]; simp
        exact absurd (h4 _ _ heBound2 h.1 hP')
          (not_lt.2 (one_le_of_dim_nonneg_order_zero n' (by rw [eq_zero_of_vanishing_on_point_tower]; exact valuation_second_log_deriv_diff_eq_one) hUnitPoint))
      exact ⟨hP', e'.2, n', eq_zero_of_vanishing_on_point_tower⟩) ⟨hx0, d0, n1, rfl⟩
  obtain ⟨y, hy⟩ := hout
  exact hy (all y).1

theorem two_ne_zero_charZero {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  intro h
  apply two_ne_zero (α := K)
  apply (algebraMap K F).injective
  rw [map_ofNat, h, map_zero]

theorem order_base_div_maxSq_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (g : F) (a : Fin 4 → F) :
    secondaryOrder (S.projectedUnitValuation g / n746359 S.projectedUnitValuation a ^ 2) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => S.projectedUnitValuation (a i)
  unfold n746359
  rw [hi, ← map_pow, ← map_div₀]
  exact S.real2 _

theorem order_coordFunction_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (u : Fin 4 → F) : secondaryOrder (maxSwappedBound D S.projectedUnitValuation S.δ0 u) = 0 := by
  unfold maxSwappedBound
  rcases max_choice (orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 u) (orderedDeltaFourthPowerValue D S.projectedUnitValuation S.δ0 (swapPairs3 u)) with h | h <;> rw [h] <;>
    · unfold orderedDeltaFourthPowerValue hTripleLeQuadruple; exact order_base_div_maxSq_zero S _ _

theorem base_two_eq_all_vertices {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {B : Set F} (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u)
    (y z : C.V) : (C.S y).projectedUnitValuation 2 = (C.S z).projectedUnitValuation 2 := by
  have h2 := two_ne_zero_charZero (K := K) (F := F)
  have hc : ∀ x d, secondaryOrder ((C.S x).w d 2) = 0 := fun x d => by
    have := (C.S x).const d 2
    rwa [map_ofNat] at this
  refine induction_on_edges C (fun x => (C.S x).projectedUnitValuation 2 = (C.S z).projectedUnitValuation 2) (fun e e' he h => ?_) rfl y
  have hm : (2 : F) ∈ fourthPowerComparisonSet D ((C.S e.1).δ e.2) u := by
    unfold fourthPowerComparisonSet
    exact mem_combos_of_mem (by norm_num) (List.mem_append_left _ (by unfold DiophantineExamples.comparisonList; simp))
  have n : (C.S e.1).w e.2 2 ≠ 0 := by simpa using h2
  obtain ⟨-, l, -, hl⟩ := edge_preserves_nonzero_dim_shift C he hm n
  rw [← h]
  refine eq_of_dim_eq_of_order_eq (by simpa using h2) (by simpa using h2) ?_ (by rw [(C.S _).real2, (C.S _).real2])
  rw [← (C.S e'.1).size e'.2, hl, hc, (C.S e.1).size]
  simp

theorem correctionValue_is_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    ∃ g, orderedDeltaFourthPowerValue D w δ b = w g := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => w (reindex_eq_ordered_or_swapped w b i)
  unfold orderedDeltaFourthPowerValue hTripleLeQuadruple
  refine ⟨reindex_eq_ordered_or_swapped w b 0 * reindex_eq_ordered_or_swapped w b 1 * mixedQuadraticCorrection D δ (reindex_eq_ordered_or_swapped w b)
    (if w (reindex_eq_ordered_or_swapped w b 0) < w (reindex_eq_ordered_or_swapped w b 1) then 1 / 7 else 0) ^ 4 / reindex_eq_ordered_or_swapped w b j ^ 2, ?_⟩
  rw [map_div₀, map_pow]
  unfold n746359
  rw [hj]

theorem correctionValue_ne_zero_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w w' : Valuation F Γ} (δ : F → F) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hc : ∀ i j, w (b i) < w (b j) ↔ w' (b i) < w' (b j))
    (h : orderedDeltaFourthPowerValue D w δ b ≠ 0) : orderedDeltaFourthPowerValue D w' δ b ≠ 0 := by
  have hs : reindex_eq_ordered_or_swapped w b = reindex_eq_ordered_or_swapped w' b := by unfold reindex_eq_ordered_or_swapped; simp only [hc 1 0, hc 3 2]
  obtain ⟨hK6, e0⟩ : ∃ k, reindex_eq_ordered_or_swapped w' b 0 = b k := ⟨_, rfl⟩
  obtain ⟨k1_2, e1⟩ : ∃ k, reindex_eq_ordered_or_swapped w' b 1 = b k := ⟨_, rfl⟩
  unfold orderedDeltaFourthPowerValue hTripleLeQuadruple at h ⊢
  rw [hs, e0, e1] at h
  simp only [hc hK6 k1_2] at h
  rw [e0, e1]
  refine div_ne_zero (fun h0 => h ?_) (pow_ne_zero _ ?_)
  · rw [map_eq_zero] at h0
    rw [h0, map_zero, zero_div]
  · unfold n746359
    refine (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w' (reindex_eq_ordered_or_swapped w' b i)) (Finset.mem_univ 0))).ne'
    simpa [e0, zero_lt_iff] using hb hK6

theorem correctionValue_preserved_along_edge {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) {B : Set F}
    (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) (e e' : Σ x, (C.S x).Dir) (he : C.Edge e e')
    (b : Fin 4 → F) (hSizeEq2 : b ∈ [u, swapPairs3 u]) {M : Γ} (hMBound : M ≠ 0) (hMod : secondaryOrder M = 0)
    (h : orderedDeltaFourthPowerValue D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) b = M) :
    orderedDeltaFourthPowerValue D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b = M := by
  obtain ⟨len, -, hBe⟩ := edge_correctionValue_shift hs C e e' he
  obtain ⟨hOrderCoord, hNormAux3⟩ := hBe b hSizeEq2
  rw [h, hMod] at hOrderCoord hNormAux3
  simp only [neg_zero, Int.cast_zero, mul_zero, sub_zero] at hOrderCoord hNormAux3
  obtain ⟨hδ, -, l, -, hg⟩ := C.edge e e' he
  have hDeltaPos : (C.S e.1).δ e.2 = (C.S e'.1).δ e'.2 := hδ
  have hbu : ∀ i, ∃ k, b i = u k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hSizeEq2
    rcases hSizeEq2 with rfl | rfl
    · exact fun i => ⟨i, rfl⟩
    · intro i; fin_cases i
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hbNeZero : ∀ i, b i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hbu i
    rw [hk]
    exact hs.ne k
  have hmem : ∀ i j, b j / b i ∈ fourthPowerComparisonSet D ((C.S e.1).δ e.2) u := fun i j => by
    obtain ⟨k, hk⟩ := hbu i
    obtain ⟨k', hk'⟩ := hbu j
    rw [hk, hk']
    exact div_mem_combos_of_mem (by norm_num) (List.mem_append_left _ (mem_coneGenerators D _ u k'))
      (List.mem_append_left _ (mem_coneGenerators D _ u k)) (hs.ne k)
  have hcmp : ∀ i j, (C.S e.1).w e.2 (b i) < (C.S e.1).w e.2 (b j) ↔
      (C.S e'.1).w e'.2 (b i) < (C.S e'.1).w e'.2 (b j) := fun i j => by
    have := (hg _ (hmem i j)).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hbNeZero i)),
      div_le_one₀ (zero_lt_iff.2 (by simpa using hbNeZero i))] at this
    rw [← not_le, ← not_le, this]
  have hne' : orderedDeltaFourthPowerValue D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) b ≠ 0 := by
    rw [← hDeltaPos]
    exact correctionValue_ne_zero_transfer D _ hbNeZero hcmp (by rw [h]; exact hMBound)
  exact eq_of_dim_eq_of_order_eq hne' hMBound hNormAux3 (hOrderCoord.trans hMod.symm)

theorem correctionValue_constant_on_component {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u)
    (hu : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F} (hB : fourthPowerBaseSet D u ⊆ B)
    (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) {L Θ : Γ} (hN : ∀ x, UniformValuationHypotheses u (C.S x) L Θ)
    (hDataZ : ∀ x, UniformFourthPowerBound u (C.S x) Θ) (hNonneg10 : TruncatedValuationStability) (hYCast : MaximizerPersistsWithoutSymmetry) (hEZ : DirectionalOrderEstimates) (x : C.V)
    (hx : ∀ y, maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u ≤ maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u) (b : Fin 4 → F)
    (hb : b ∈ [u, swapPairs3 u]) (z : C.V) (d0 : (C.S z).Dir)
    (h0 : orderedDeltaFourthPowerValue D ((C.S z).w d0) ((C.S z).δ d0) b = maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u)
    (hQ : size2 ((C.S z).projectedUnitValuation (b 0)) ≠ size2 ((C.S z).projectedUnitValuation (b 1))) :
    ∀ d, orderedDeltaFourthPowerValue D ((C.S z).w d) ((C.S z).δ d) b = maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u := by
  set M := maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u with hM
  have hT := maximizer_satisfies_bound hs hu hB C hN hDataZ hNonneg10 hEZ x hx
  have h2 := two_ne_zero_charZero (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have hPhiAux2 : (C.S x).projectedUnitValuation 2 ^ 4 * Θ ^ 2 ≤ M := hT.1
  have hMBound : M ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 4 (by simpa using h2))
    (pow_ne_zero 2 hΘ) (le_antisymm (h0 ▸ hPhiAux2) zero_le')
  have hMod : secondaryOrder M = 0 := order_coordFunction_zero _ u
  obtain ⟨-, Y, hYNonneg, hYBound25, hStrictUpper2, hYOrder2⟩ := hNonneg10 K F D u hs (C.S z) L Θ (hN z) (hDataZ z)
  have hYComparison : Y < M := lt_of_lt_of_le hStrictUpper2
    (max_le (hx z) (by rw [base_two_eq_all_vertices C z x]; exact hPhiAux2))
  have hDimEq14 : size2 Y < size2 M := by
    rcases (lt_iff_dim_lt_or_order_gt hYNonneg hMBound).1 hYComparison with h | ⟨-, h⟩
    · exact h
    · rw [hMod, hYBound25] at h
      exact absurd h (lt_irrefl _)
  have hy := hYOrder2 d0 b hb
  rw [h0, max_eq_left hYComparison.le] at hy
  have hy0 : Y < orderedDeltaFourthPowerValue D (C.S z).projectedUnitValuation (C.S z).δ0 b := by
    rcases lt_or_ge Y (orderedDeltaFourthPowerValue D (C.S z).projectedUnitValuation (C.S z).δ0 b) with h | hle
    · exact h
    rw [max_eq_right hle] at hy
    linarith
  rw [max_eq_left hy0.le] at hy
  have exists_period_representation2 : secondaryOrder (orderedDeltaFourthPowerValue D (C.S z).projectedUnitValuation (C.S z).δ0 b) = 0 := by
    obtain ⟨g, hg⟩ := correctionValue_is_valuation D (C.S z).projectedUnitValuation (C.S z).δ0 b
    rw [hg]
    exact (C.S z).real2 g
  have heq : orderedDeltaFourthPowerValue D (C.S z).projectedUnitValuation (C.S z).δ0 b = M :=
    eq_of_dim_eq_of_order_eq (zero_le'.trans_lt hy0).ne' hMBound hy.symm (by rw [exists_period_representation2, hMod])
  have hyz : maxSwappedBound D (C.S z).projectedUnitValuation (C.S z).δ0 u = M := by
    refine le_antisymm (hx z) ?_
    rw [← heq]
    have hb' := hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with h | h <;> rw [h] <;> unfold maxSwappedBound
    exacts [le_max_left _ _, le_max_right _ _]
  have hxz : ∀ y', maxSwappedBound D (C.S y').projectedUnitValuation (C.S y').δ0 u ≤ maxSwappedBound D (C.S z).projectedUnitValuation (C.S z).δ0 u :=
    fun y' => (hx y').trans hyz.ge
  have hSpecialization := maximizer_satisfies_bound hs hu hB C hN hDataZ hNonneg10 hEZ z hxz
  have hnm := (not_symmetry_of_unequal_dims hs (C.S z) (hN z) b hb hQ).1
  intro d
  rw [← hyz]
  exact hYCast K F D u hs (C.S z) L Θ (hN z) (hDataZ z) hSpecialization hnm b hb (heq.trans hyz.symm) d

theorem correctionValue_constant_on_chain {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K
    F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (hu : AtNormalizedPlaces K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : fourthPowerBaseSet D u ⊆ B) (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) {L Θ : Γ}
    (hN : ∀ x, UniformValuationHypotheses u (C.S x) L Θ) (hDataZ : ∀ x, UniformFourthPowerBound u (C.S x) Θ) (hNonneg10 : TruncatedValuationStability) (hYCast : MaximizerPersistsWithoutSymmetry) (hEZ :
        DirectionalOrderEstimates)
    (x : C.V) (hx : ∀ y, maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u ≤ maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u) (b : Fin 4 →
        F)
    (hb : b ∈ [u, swapPairs3 u]) (y : C.V) (d' : (C.S y).Dir)
    (hya : orderedDeltaFourthPowerValue D ((C.S y).w d') ((C.S y).δ d') b = maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u)
    (hQ : size2 ((C.S y).projectedUnitValuation (b 0)) ≠ size2 ((C.S y).projectedUnitValuation (b 1))) :
    maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u ≠ 0 ∧ secondaryOrder (maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u) = 0 ∧
    ∀ z, Relation.ReflTransGen (fun z z' : C.V => size2 ((C.S z).projectedUnitValuation (b 0)) ≠ size2 ((C.S z).projectedUnitValuation (b 1)) ∧
      size2 ((C.S z').projectedUnitValuation (b 0)) ≠ size2 ((C.S z').projectedUnitValuation (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩) y z →
    ∀ d, orderedDeltaFourthPowerValue D ((C.S z).w d) ((C.S z).δ d) b = maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u := by
  have hT := maximizer_satisfies_bound hs hu hB C hN hDataZ hNonneg10 hEZ x hx
  have h2 := two_ne_zero_charZero (K := K) (F := F)
  have hΘ : Θ ≠ 0 := (hN x).2.2.1
  have hMBound : maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero 4 (by simpa using h2)) (pow_ne_zero 2 hΘ)
      (le_antisymm (h0 ▸ hT.1) zero_le')
  have hMod := order_coordFunction_zero (C.S x) u
  refine ⟨hMBound, hMod, fun z hz => ?_⟩
  induction hz with
  | refl => exact correctionValue_constant_on_component hs hu hB C hN hDataZ hNonneg10 hYCast hEZ x hx b hb y d' hya hQ
  | tail _ hr ih =>
    obtain ⟨-, hQ', d, d'', he⟩ := hr
    exact correctionValue_constant_on_component hs hu hB C hN hDataZ hNonneg10 hYCast hEZ x hx b hb _ d''
      (correctionValue_preserved_along_edge hs C _ _ he b hb hMBound hMod (ih d)) hQ'

end CorrectionChain


theorem symmetric_maximizer_correction_lt_one {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (hu : AtNormalizedPlaces K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {B : Set F} (hB : fourthPowerBaseSet D u ⊆ B) (C : SquareStepGraph D B fun δ _ => fourthPowerComparisonSet D δ u) {L Θ : Γ}
    (hN : ∀ x, UniformValuationHypotheses u (C.S x) L Θ) (hDataZ : ∀ x, UniformFourthPowerBound u (C.S x) Θ) (hNonneg10 : TruncatedValuationStability) (hYCast : MaximizerPersistsWithoutSymmetry) (hEZ :
        DirectionalOrderEstimates) (x : C.V) (hM : HasNonconstantReduction u (C.S x))
    (hx : ∀ y, maxSwappedBound D (C.S y).projectedUnitValuation (C.S y).δ0 u ≤ maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u) (b : Fin 4 → F) (hb : b
        ∈ [u, swapPairs3 u]) (y : C.V) (d' : (C.S y).Dir)
    (productConfig : HasCompatibleBoundaryPlace (C.S y) (C.q y d') (fourthPowerComparisonSet D ((C.S y).δ d') u) d')
    (hya : orderedDeltaFourthPowerValue D ((C.S y).w d') ((C.S y).δ d') b = maxSwappedBound D (C.S x).projectedUnitValuation (C.S x).δ0 u)
    (reduction_main2 : secondaryOrder ((C.S y).w d' (reindex_eq_ordered_or_swapped ((C.S y).w d') b 0 / reindex_eq_ordered_or_swapped ((C.S y).w d') b 1)) ≠ 0) :
    (C.S y).w d' (reindex_eq_ordered_or_swapped ((C.S y).w d') b 0 / reindex_eq_ordered_or_swapped ((C.S y).w d') b 1 * normalizedHalfSymbol D ((C.S y).δ d') (reindex_eq_ordered_or_swapped ((C.S
        y).w d') b) ^ 8) < 1 := by
  have hNonneg6 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with rfl | h
    · exact hs.ne
    · rw [List.mem_singleton.1 h]
      intro i; fin_cases i <;> simp [swapPairs3, hs.ne]
  have hsb : ∀ (w : Valuation F Γ) i, reindex_eq_ordered_or_swapped w b i ≠ 0 := fun w i => by
    obtain ⟨j, hj⟩ := (CorrectionChain.sortPairs_perm_entries w b i).1
    rw [hj]; exact hNonneg6 j
  have pairedRowProduct : ∀ z (d : (C.S z).Dir), size2 ((C.S z).w d (reindex_eq_ordered_or_swapped ((C.S z).w d) b 0 / reindex_eq_ordered_or_swapped ((C.S z).w d) b 1))
      =
      -|size2 ((C.S z).projectedUnitValuation (b 0)) - size2 ((C.S z).projectedUnitValuation (b 1))| := fun z d => by
    rw [(CorrectionChain.sorted_ratio_le_one_dim_abs _ b (hNonneg6 0) (hNonneg6 1)).2, (C.S z).size, (C.S z).size]
  have hStrict3 : ∀ z (d : (C.S z).Dir), secondaryOrder ((C.S z).w d (reindex_eq_ordered_or_swapped ((C.S z).w d) b 0 / reindex_eq_ordered_or_swapped ((C.S z).w d) b
      1)) ≠ 0 →
      (C.S z).w d (reindex_eq_ordered_or_swapped ((C.S z).w d) b 0 / reindex_eq_ordered_or_swapped ((C.S z).w d) b 1) < 1 := fun z d h =>
    lt_of_le_of_ne (CorrectionChain.sorted_ratio_le_one_dim_abs _ b (hNonneg6 0) (hNonneg6 1)).1 fun e => h (by rw [e,
        valuationOrder_one3])
  by_cases hQLe8 : size2 ((C.S y).projectedUnitValuation (b 0)) = size2 ((C.S y).projectedUnitValuation (b 1))
  · refine (CorrectionChain.correction_terms_lt_one hs (C.S y) (hN y) d' b hb (hStrict3 y d' reduction_main2) ?_).2
    rw [pairedRowProduct, hQLe8, sub_self, abs_zero, neg_zero]
  obtain ⟨hYNonneg, hYBound25, hCoverFst⟩ := CorrectionChain.correctionValue_constant_on_chain hs hu hB C hN hDataZ hNonneg10 hYCast hEZ x
      hx b hb y d' hya hQLe8
  set R : C.V → C.V → Prop := fun z z' => size2 ((C.S z).projectedUnitValuation (b 0)) ≠ size2 ((C.S z).projectedUnitValuation (b 1)) ∧
    size2 ((C.S z').projectedUnitValuation (b 0)) ≠ size2 ((C.S z').projectedUnitValuation (b 1)) ∧ ∃ d d'', C.Edge ⟨z, d⟩ ⟨z', d''⟩ with hR
  set P : Set C.V := {z | Relation.ReflTransGen R y z} with hP
  have hPQ : ∀ z ∈ P, size2 ((C.S z).projectedUnitValuation (b 0)) ≠ size2 ((C.S z).projectedUnitValuation (b 1)) := fun z hz => by
    induction hz with
    | refl => exact hQLe8
    | tail _ h _ => exact h.2.1
  have hxP : x ∉ P := fun h => (CorrectionChain.not_symmetry_of_unequal_dims hs (C.S x) (hN x) b hb (hPQ x
      h)).1 hM
  let isScalar_apply_comp : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b 0 / reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b 1 * normalizedLogDerivRatio D (reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b) ^ 8)
  let dirValuation : (Σ z, (C.S z).Dir) → Γ := fun e => (C.S e.1).w e.2
    (reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b 0 / reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b 1 *
      normalizedHalfSymbol D ((C.S e.1).δ e.2) (reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b) ^ 8)
  have hTwoDivT : ∀ e e', C.Edge e e' → e.1 ∈ P → isScalar_apply_comp e ≠ 0 → isScalar_apply_comp e' ≠ 0 ∧ secondaryOrder (isScalar_apply_comp e') = -secondaryOrder (isScalar_apply_comp e)
      ∧
      ∃ l : ℝ, 0 < l ∧ size2 (isScalar_apply_comp e') = size2 (isScalar_apply_comp e) - l * secondaryOrder (isScalar_apply_comp e) := fun e e' he _ hNonzero => by
    obtain ⟨hRangeAux6, -, l, hl, hg⟩ := CorrectionChain.edge_sorted_shift_relation hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [isScalar_apply_comp] at hNonzero ⊢
    rw [hRangeAux6]
    exact ⟨by simpa using hNonzero, this.1, l, hl, this.2⟩
  have hDoubleJ : ∀ e e', C.Edge e e' → e.1 ∈ P → dirValuation e ≠ 0 → dirValuation e' ≠ 0 ∧ secondaryOrder (dirValuation e') = -secondaryOrder (dirValuation e)
      ∧
      ∃ l : ℝ, 0 < l ∧ size2 (dirValuation e') = size2 (dirValuation e) - l * secondaryOrder (dirValuation e) := fun e e' he _ hNonzero => by
    obtain ⟨hRangeAux6, hδ, l, hl, hg⟩ := CorrectionChain.edge_sorted_shift_relation hs C e e' he b hb
    have := hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    simp only [dirValuation] at hNonzero ⊢
    rw [hRangeAux6, hδ]
    exact ⟨by simpa using hNonzero, this.1, l, hl, this.2⟩
  have h3 : ∀ z ∈ P, ∀ d, (¬ ∃ e', C.Edge ⟨z, d⟩ e') → 0 ≤ secondaryOrder (isScalar_apply_comp ⟨z, d⟩) ∧ 0 ≤ secondaryOrder (dirValuation ⟨z, d⟩)
      :=
      fun z hz d hno => by
    rcases C.kinds z d with h | h | h
    · exact absurd h hno
    · exact CorrectionChain.correction_terms_order_nonneg hs hB (C.S z) (C.q z d) d h b hb
    · exact CorrectionChain.correction_terms_order_nonneg_of_frob hs hu (C.S z) (hN z) hEZ d (C.q z d) h b hb
        (by rw [hCoverFst z hz d]; exact hYNonneg) (by rw [hCoverFst z hz d]; exact hYBound25)
  have h4 : ∀ e e', C.Edge e e' → e.1 ∈ P → e'.1 ∉ P → isScalar_apply_comp e' < 1 ∧ dirValuation e' < 1 := fun e e' he hP1
      hP2 => by
    have hQ' : size2 ((C.S e'.1).projectedUnitValuation (b 0)) = size2 ((C.S e'.1).projectedUnitValuation (b 1)) := by
      by_contra hNonzero
      exact hP2 (Relation.ReflTransGen.tail hP1 ⟨hPQ _ hP1, hNonzero, e.2, e'.2, he⟩)
    obtain ⟨hRangeAux6, -, l, hl, hg⟩ := CorrectionChain.edge_sorted_shift_relation hs C e e' he b hb
    obtain ⟨ho, hlg⟩ := hg _ (List.mem_cons_self ..)
    have h0 : size2 ((C.S e'.1).w e'.2 (reindex_eq_ordered_or_swapped ((C.S e'.1).w e'.2) b 0 / reindex_eq_ordered_or_swapped ((C.S e'.1).w e'.2) b 1)) = 0
        := by
      rw [pairedRowProduct, hQ', sub_self, abs_zero, neg_zero]
    have hneg : size2 ((C.S e.1).w e.2 (reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b 0 / reindex_eq_ordered_or_swapped ((C.S e.1).w e.2) b 1)) < 0 :=
        by
      rw [pairedRowProduct]; exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hP1)))
    have hOrderCoord : secondaryOrder ((C.S e'.1).w e'.2 (reindex_eq_ordered_or_swapped ((C.S e'.1).w e'.2) b 0 / reindex_eq_ordered_or_swapped ((C.S e'.1).w e'.2) b 1)) ≠
        0 := by
      rw [hRangeAux6, ho]
      intro h
      rw [neg_eq_zero] at h
      have hAtZero := h0
      rw [hRangeAux6, hlg, h] at hAtZero
      simp only [Int.cast_zero, mul_zero, sub_zero] at hAtZero
      linarith
    exact CorrectionChain.correction_terms_lt_one hs (C.S e'.1) (hN e'.1) e'.2 b hb (hStrict3 _ _ hOrderCoord) h0
  have hT : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → isScalar_apply_comp e ≠ 0 → size2 (isScalar_apply_comp e) < 0 := by
    refine CorrectionChain.dim_neg_inside_region C P isScalar_apply_comp (fun z hz d hNonzero _ => ?_) hTwoDivT (fun z hz d hno
        => (h3 z hz d hno).1)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).1) ⟨x, hxP⟩
    have hc := (CorrectionChain.not_symmetry_of_unequal_dims hs (C.S z) (hN z) b hb (hPQ z hz)).2
    have hWitness : ∀ d', isScalar_apply_comp ⟨z, d'⟩ = (C.S z).w d' (reindex_eq_ordered_or_swapped (C.S z).projectedUnitValuation b 0 / reindex_eq_ordered_or_swapped (C.S z).projectedUnitValuation b 1 *
        normalizedLogDerivRatio D (reindex_eq_ordered_or_swapped (C.S z).projectedUnitValuation b) ^ 8) := fun d' => by simp only [isScalar_apply_comp]; rw [hc d']
    simp only [hWitness] at hNonzero ⊢
    exact ⟨fun d' => ⟨by simpa using hNonzero, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => CorrectionChain.order_eq_zero_of_all_nonneg (C.S z) _ h⟩
  have hIndexJ : ∀ e : Σ z, (C.S z).Dir, e.1 ∈ P → dirValuation e ≠ 0 → size2 (dirValuation e) < 0 := by
    refine CorrectionChain.dim_neg_inside_region C P dirValuation (fun z hz d hNonzero hlg => ?_) hDoubleJ (fun z hz d
        hno => (h3 z hz d hno).2)
      (fun e e' he h1 h2 => (h4 e e' he h1 h2).2) ⟨x, hxP⟩
    have hc := (CorrectionChain.not_symmetry_of_unequal_dims hs (C.S z) (hN z) b hb (hPQ z hz)).2
    set b' := reindex_eq_ordered_or_swapped (C.S z).projectedUnitValuation b with hb'
    have hWitness : ∀ d', dirValuation ⟨z, d'⟩ = (C.S z).w d' (b' 0 / b' 1 * normalizedHalfSymbol D ((C.S z).δ d') b' ^ 8) := fun d'
        => by
      simp only [dirValuation]; rw [hc d']
    have hA : (C.S z).projectedUnitValuation (b' 0 / b' 1) < 1 := by
      refine CorrectionChain.lt_one_of_dim_neg4 ?_
      rw [(CorrectionChain.sorted_ratio_le_one_dim_abs _ b (hNonneg6 0) (hNonneg6 1)).2]
      exact neg_neg_iff_pos.2 (abs_pos.2 (sub_ne_zero.2 (hPQ _ hz)))
    have ht : (C.S z).projectedUnitValuation (b' 0 / b' 1 * normalizedLogDerivRatio D b' ^ 8) < 1 := by
      by_cases h0 : b' 0 / b' 1 * normalizedLogDerivRatio D b' ^ 8 = 0
      · rw [h0, map_zero]; exact zero_lt_one
      have hVZero : isScalar_apply_comp ⟨z, d⟩ = (C.S z).w d (b' 0 / b' 1 * normalizedLogDerivRatio D b' ^ 8) := by simp only [isScalar_apply_comp]; rw
          [hc d]
      have := hT ⟨z, d⟩ hz (by rw [hVZero]; simpa using h0)
      rw [hVZero, (C.S z).size] at this
      exact CorrectionChain.lt_one_of_dim_neg4 this
    rw [hWitness] at hNonzero hlg
    have hj : 1 ≤ (C.S z).projectedUnitValuation (b' 0 / b' 1 * normalizedHalfSymbol D ((C.S z).δ d) b' ^ 8) :=
      CorrectionChain.one_le_of_dim_nonneg_order_zero (by simpa using hNonzero) (by rw [← (C.S z).size d]; exact
          hlg) ((C.S z).real2 _)
    have hu' : ∀ i, b' i ≠ 0 := hsb _
    have key := CorrectionChain.directional_correction_eq (C.S z) b' hu' hA ht d hj
    simp only [hWitness, key]
    exact ⟨fun d' => ⟨by simpa using hNonzero, by rw [(C.S z).size, (C.S z).size]⟩,
      fun h => CorrectionChain.order_eq_zero_of_all_nonneg (C.S z) _ h⟩
  have hyAux2 : y ∈ P := Relation.ReflTransGen.refl
  show dirValuation ⟨y, d'⟩ < 1
  by_cases h0 : dirValuation ⟨y, d'⟩ = 0
  · rw [h0]; exact zero_lt_one
  · exact CorrectionChain.lt_one_of_dim_neg4 (hIndexJ ⟨y, d'⟩ hyAux2 h0)

theorem dim_div_sub {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a / b) = size2 a - size2 b := by
  have := dim_mul18 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  linarith

theorem order_div5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a / b) = secondaryOrder a - secondaryOrder b := by
  have := valuationOrder_mul3 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at this
  omega

theorem false_of_correction_size_bounds {a0 a1 a3 T J t Θ Y Z : Γ} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0)
    (hT : T ≠ 0) (hIndexJ : J ≠ 0) (ht : t ≠ 0) (hΘ : Θ ≠ 0) (hOrderNonpos2 : secondaryOrder t = 0) (hThetaOrderZero : secondaryOrder Θ = 0)
    (hY : Y = a0 * a1 * (T * J / t ^ 2) ^ 4 / a3 ^ 2)
    (hDataZ : Z = a0 * a1 * (T ^ 2 / t ^ 3) ^ 4 / a3 ^ 2)
    (hq : a1 / a3 = Θ) (hj : a0 / a1 * J ^ 8 < 1) (hZLePow : Z ≤ (t ^ 3) ^ 4 * Θ ^ 2)
    (hProd : t ^ 4 * Θ ^ 2 ≤ Y) (hYOrderZero : secondaryOrder Y = 0) : False := by
  have nz : ∀ {x : Γ}, x ≠ 0 → ∀ n : ℕ, x ^ n ≠ 0 := fun h n => pow_ne_zero n h
  have hYBound2 : size2 Y = size2 a0 + size2 a1 + 4 * (size2 T + size2 J - 2 * size2 t) - 2 * size2 a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, hIndexJ, ht]) only [dim_div_sub, dim_mul18, dim_pow]
    push_cast; ring
  have hOrderY : secondaryOrder Y = secondaryOrder a0 + secondaryOrder a1 + 4 * (secondaryOrder T + secondaryOrder J - 2 * secondaryOrder t) - 2 * secondaryOrder a3 := by
    rw [hY]
    simp (disch := simp [h0, h1, h3, hT, hIndexJ, ht]) only [order_div5, valuationOrder_mul3, valuationOrder_pow2]
    push_cast; ring
  have hLogAux5 : size2 Z = size2 a0 + size2 a1 + 4 * (2 * size2 T - 3 * size2 t) - 2 * size2 a3 := by
    rw [hDataZ]
    simp (disch := simp [h0, h1, h3, hT, hIndexJ, ht]) only [dim_div_sub, dim_mul18, dim_pow]
    push_cast; ring
  have hOrderZ : secondaryOrder Z = secondaryOrder a0 + secondaryOrder a1 + 4 * (2 * secondaryOrder T - 3 * secondaryOrder t) - 2 * secondaryOrder a3 := by
    rw [hDataZ]
    simp (disch := simp [h0, h1, h3, hT, hIndexJ, ht]) only [order_div5, valuationOrder_mul3, valuationOrder_pow2]
    push_cast; ring
  have hlq : size2 Θ = size2 a1 - size2 a3 := by rw [← hq, dim_div_sub h1 h3]
  have hLogAux4 : secondaryOrder Θ = secondaryOrder a1 - secondaryOrder a3 := by rw [← hq, order_div5 h1 h3]
  have hNonneg : a0 / a1 * J ^ 8 ≠ 0 := mul_ne_zero (div_ne_zero h0 h1) (nz hIndexJ _)
  have hlAux : size2 (a0 / a1 * J ^ 8) = size2 a0 - size2 a1 + 8 * size2 J := by
    simp (disch := simp [h0, h1, h3, hT, hIndexJ, ht]) only [dim_div_sub, dim_mul18, dim_pow]
    push_cast; ring
  have hRatio01Estimate : secondaryOrder (a0 / a1 * J ^ 8) = secondaryOrder a0 - secondaryOrder a1 + 8 * secondaryOrder J := by
    simp (disch := simp [h0, h1, h3, hT, hIndexJ, ht]) only [order_div5, valuationOrder_mul3, valuationOrder_pow2]
    push_cast; ring
  have hCNonneg : (t ^ 3) ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz (nz ht _) _) (nz hΘ _)
  have hB0 : t ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (nz ht _) (nz hΘ _)
  have hYNonneg : Y ≠ 0 := by
    rw [hY]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (mul_ne_zero hT hIndexJ) (nz ht _)) _)) (nz h3 _)
  have hZPos : Z ≠ 0 := by
    rw [hDataZ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h1)
      (nz (div_ne_zero (nz hT _) (nz ht _)) _)) (nz h3 _)
  have hCastNe : size2 ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * size2 t + 2 * size2 Θ := by
    simp (disch := simp [ht, hΘ]) only [dim_mul18, dim_pow]
    push_cast; ring
  have hMem6 : secondaryOrder ((t ^ 3) ^ 4 * Θ ^ 2) = 12 * secondaryOrder t + 2 * secondaryOrder Θ := by
    simp (disch := simp [ht, hΘ]) only [valuationOrder_mul3, valuationOrder_pow2]
    push_cast; ring
  have hMuAux2 : size2 (t ^ 4 * Θ ^ 2) = 4 * size2 t + 2 * size2 Θ := by
    simp (disch := simp [ht, hΘ]) only [dim_mul18, dim_pow]
    push_cast; ring
  have e1 := (le_iff_dim_lt_or_dim_eq_and_order_le hZPos hCNonneg).1 hZLePow
  have e2 := (le_iff_dim_lt_or_dim_eq_and_order_le hB0 hYNonneg).1 hProd
  have e3 := (lt_iff_dim_lt_or_order_gt hNonneg one_ne_zero).1 hj
  rw [dim_one13, valuationOrder_one3] at e3
  rcases e1 with e1 | ⟨e1, f1⟩ <;> rcases e2 with e2 | ⟨e2, -⟩ <;> rcases e3 with e3 | ⟨e3, hCombined3⟩ <;>
    linarith

theorem sortPairs_swapHalves_commute {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    reindex_eq_ordered_or_swapped w (swapPairs3 u) = swapPairs3 (reindex_eq_ordered_or_swapped w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [reindex_eq_ordered_or_swapped, swapPairs3, h1, h2, Equiv.swap_apply_def]

theorem sortPairs_entries_perm {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    (∃ j, reindex_eq_ordered_or_swapped w b i = b j) ∧ ∃ j, reindex_eq_ordered_or_swapped w b j = b i := by
  simp only [reindex_eq_ordered_or_swapped, Function.comp_apply]
  set σ1 : Perm (Fin 4) := if w (b 1) < w (b 0) then swap 0 1 else 1
  set σ2 : Perm (Fin 4) := if w (b 3) < w (b 2) then swap 2 3 else 1
  exact ⟨⟨_, rfl⟩, σ2.symm (σ1.symm i), by simp⟩

theorem sortPairs_ordered {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (reindex_eq_ordered_or_swapped w b 0) ≤ w (reindex_eq_ordered_or_swapped w b 1) ∧ w (reindex_eq_ordered_or_swapped w b 2) ≤ w (reindex_eq_ordered_or_swapped w b 3) ∧
      reindex_eq_ordered_or_swapped w b 0 + reindex_eq_ordered_or_swapped w b 1 = b 0 + b 1 := by
  simp only [reindex_eq_ordered_or_swapped, Function.comp_apply]
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h2 : w (b 3) < w (b 2) <;>
    simp [h1, h2, Equiv.swap_apply_def, le_of_lt, not_lt.1, add_comm]

theorem false_of_large_correction_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : DiophantineExamples.NondegenerateSolution D u) (hu : AtNormalizedPlaces K u fun _ e => e = 0
        ∨ 7 ≤ e)
    {L Θ : Γ} (S : DirectionalValuationSystem 2 K F D) (hN : UniformValuationHypotheses u S L Θ) (hEZ : DirectionalOrderEstimates)
    (b : Fin 4 → F) (hb : b ∈ [u, swapPairs3 u]) (d : S.Dir) (q : F → F) (productConfig : HasCompatibleBoundaryPlace S q (fourthPowerComparisonSet D (S.δ
        d) u) d)
    (hAddOneLeExp2 : OrderEightDirectionBound u S Θ d)
    (hProd : S.w d 2 ^ 4 * Θ ^ 2 ≤ orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b) (exists_period_representation2 : secondaryOrder (orderedDeltaFourthPowerValue D (S.w d) (S.δ d) b) = 0)
    (reduction_main2 : secondaryOrder (S.w d (reindex_eq_ordered_or_swapped (S.w d) b 0 / reindex_eq_ordered_or_swapped (S.w d) b 1)) ≠ 0)
    (hj : S.w d (reindex_eq_ordered_or_swapped (S.w d) b 0 / reindex_eq_ordered_or_swapped (S.w d) b 1 * normalizedHalfSymbol D (S.δ d) (reindex_eq_ordered_or_swapped (S.w d) b) ^ 8) < 1) : False
        := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN' := hN
  obtain ⟨-, -, hThetaPos, hThetaUpper2, -, -, hAux10⟩ := hN'
  obtain ⟨-, hMax01Lt, hH, hHReal⟩ := hAux10 d
  have hE := (hEZ K F D u hs S L Θ hN hu d q productConfig)
  have hInvPow8 : S.projectedUnitValuation 8 = S.w d 8 := by
    have hDenomNeZero : (8 : F) ≠ 0 := by norm_num
    refine eq_of_dim_eq_of_order_eq (by simp [hDenomNeZero]) (by simp [hDenomNeZero]) (S.size d 8).symm ?_
    have := S.const d 8
    rw [map_ofNat] at this
    rw [S.real2, this]
  have hOrderVal : secondaryOrder (S.w d 2) = 0 := by
    have := S.const d 2
    rwa [map_ofNat] at this
  set w := S.w d with hw
  set δ := S.δ d with hδ
  set c := reindex_eq_ordered_or_swapped w b with hc
  have hmem : c ∈ [reindex_eq_ordered_or_swapped w u, swapPairs3 (reindex_eq_ordered_or_swapped w u)] := by
    rcases List.mem_pair.1 hb with h | h
    · rw [hc, h]; exact List.mem_cons_self
    · rw [hc, h, sortPairs_swapHalves_commute]; simp
  have hFiltration4 : LocalRadiusBounds D w δ c Θ := by
    rcases List.mem_pair.1 hmem with h | h <;> rw [h] <;> assumption
  have hRangeSubset6 : ∀ i, ∃ k, c i = u k := fun i => by
    obtain ⟨j, hj⟩ := (sortPairs_entries_perm w b i).1
    rw [show c i = b j from hj]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · exact ⟨j, rfl⟩
    · fin_cases j
      exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hRangeSuperset : ∀ k, ∃ i, c i = u k := fun k => by
    rcases List.mem_pair.1 hb with h | h
    · obtain ⟨i, hi⟩ := (sortPairs_entries_perm w b k).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h])⟩
    · obtain ⟨i, hi⟩ := (sortPairs_entries_perm w b (![2, 3, 0, 1] k)).2
      exact ⟨i, (show c i = _ from hi).trans (by rw [h]; fin_cases k <;> rfl)⟩
  have hNonzero : ∀ i, w (c i) ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hRangeSubset6 i
    rw [hk, Valuation.ne_zero_iff]
    exact hs.ne k
  obtain ⟨hPair2, h23, hsum⟩ := sortPairs_ordered w b
  have hlt : w (c 0) < w (c 1) := by
    refine lt_of_le_of_ne hPair2 fun h => reduction_main2 ?_
    rw [map_div₀, h, div_self (hNonzero 1), valuationOrder_one3]
  have hAdd2 : w (c 0 + c 1) = w (c 1) := Valuation.map_add_eq_of_lt_right _ hlt
  have hsum' : w (c 0 + c 1) = w (u 0 + u 1) := by
    rw [hc, hsum]
    rcases List.mem_pair.1 hb with h | h <;> rw [h]
    · have e := hs.eq
      rw [Fin.sum_univ_four] at e
      have e' : swapPairs3 u 0 + swapPairs3 u 1 = -(u 0 + u 1) := by
        simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination e
      rw [e', Valuation.map_neg]
  have h13 : w (c 1) ≤ w (c 3) := by
    by_contra h
    rw [not_le] at h
    have hmax : n746359 w u ≤ w (c 1) := Finset.sup_le fun k _ => by
      obtain ⟨i, hi⟩ := hRangeSuperset k
      rw [← hi]
      fin_cases i
      exacts [hPair2, le_rfl, h23.trans h.le, h.le]
    rw [← hsum', hAdd2] at hMax01Lt
    exact absurd (hMax01Lt.trans_le hmax) (lt_irrefl _)
  have h3 : w (c 3) = n746359 w c :=
    le_antisymm (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3))
      (Finset.sup_le fun i _ => by fin_cases i; exacts [hPair2.trans h13, h13, h23, le_rfl])
  have hq : w (c 1 / c 3) = Θ := by
    have := (hFiltration4 h3).2.2.2.2
    rwa [if_neg (by rw [hAdd2]; exact lt_irrefl _)] at this
  have h2 : w 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have hYNonneg : hTripleLeQuadruple D w δ c ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hThetaPos))) hProd).ne'
  obtain ⟨-, -, -, hMulLe33⟩ := hE c hmem
  obtain ⟨hYLower4, hYEq7⟩ := hMulLe33 reduction_main2 hYNonneg exists_period_representation2
  have hZProp2 := hAddOneLeExp2 c hmem hYLower4
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hValEight : w 8 = w 2 ^ 3 := by rw [← map_pow]; norm_num
  have hT : w (normalizedLogDerivRatio D c) ≠ 0 := fun h => hYNonneg (by rw [hYEq7]; simp [h])
  have hIndexJ : w (normalizedHalfSymbol D δ c) ≠ 0 := fun h => hYNonneg (by rw [hYEq7]; simp [h])
  refine false_of_correction_size_bounds (Y := hTripleLeQuadruple D w δ c) (Z := w (c 0 * c 1 * (normalizedLogDerivRatio D c ^ 2 / 8) ^ 4 / c 3 ^ 2))
      (hNonzero 0) (hNonzero 1) (hNonzero 3) hT hIndexJ h2 hThetaPos
    hOrderVal hThetaUpper2 ?_ ?_
    (by rw [← map_div₀]; exact hq) ?_ ?_ hProd exists_period_representation2
  · rw [hYEq7]; simp only [map_mul, map_div₀, map_pow, h4]
  · simp only [map_mul, map_div₀, map_pow, hValEight]
  · simpa only [map_mul, map_div₀, map_pow] using hj
  · rwa [hInvPow8, hValEight] at hZProp2


end EdgeStability

theorem stability_implies_edge_contradiction : StabilityImpliesEdgeContradiction := by
  intro hNonneg10 hYCast hValuationAux10 hEZ K F _ _ _ _ _ D u hs hu B hB C L Θ imported_bound_spec
  have hN : ∀ x, UniformValuationHypotheses u (C.S x) L Θ := fun x => (imported_bound_spec x).1
  have hDataZ : ∀ x, UniformFourthPowerBound u (C.S x) Θ := fun x => (imported_bound_spec x).2.1
  obtain ⟨x, hM, hx⟩ := EdgeStability.exists_symmetric_maximizer hs hu hB C hN hDataZ hNonneg10 hYCast hEZ
  have hT := EdgeStability.maximizer_satisfies_bound hs hu hB C hN hDataZ hNonneg10 hEZ x hx
  obtain ⟨b, hb, d, hlt, hya⟩ := hValuationAux10 K F D u hs (C.S x) L Θ (hN x) (hDataZ x) hT hM
  obtain ⟨y, d', productConfig, hNormBound7, hValueEq9, hProd, exists_period_representation2, reduction_main2⟩ :=
    EdgeStability.maximizer_reaches_large_correction hs hu hB C hN hDataZ hNonneg10 hYCast hEZ x hM hx b hb d hlt hya
  exact EdgeStability.false_of_large_correction_bound hs hu (C.S y) (hN y) hEZ b hb d' (C.q y d') productConfig
    (((imported_bound_spec y).2.2 d').resolve_left hNormBound7) hProd exists_period_representation2 reduction_main2
    (EdgeStability.symmetric_maximizer_correction_lt_one hs hu hB C hN hDataZ hNonneg10 hYCast hEZ x hM hx b hb y d' productConfig hValueEq9 reduction_main2)

end ArithmeticCore.QuadrilateralBound
