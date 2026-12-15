/- Reading edition
Shows that base maxima persist in every direction without label symmetry, establishes a
vertex with symmetry, and propagates order divisibility along descending edges.
-/

import P.Arithmetic.V.ValuationComplexMaximumPrinciple

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem DirectionalValuationSystem.base_indicator_le_of_direction_le {p : ℕ} (S : DirectionalValuationSystem p K F D) (d : S.Dir) {g h : F} (H : S.w d g ≤ S.w d h) : S.projectedUnitValuation g ≤ S.projectedUnitValuation h :=
  not_lt.1 fun c => absurd H (not_le.2 (DirectionalValuationSystem.direction_lt_of_base_lt9 S d c))

theorem valuation_eq_max_iff {w : Valuation F Γ} {u : Fin 4 → F} {i : Fin 4} : w (u i) = maxCoordValuation w u ↔ ∀ j, w (u j) ≤ w (u i) :=
  ⟨fun h j => h ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j), fun h =>
    le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)) (Finset.sup_le fun j _ => h j)⟩

theorem exists_coordinate_eq_sup2 (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = maxCoordValuation w u :=
  have ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  ⟨j, hj.symm⟩

theorem direction_max_of_base_max_no_symmetry {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : DirectionalValuationSystem 2 K F D) (hm : ¬ HasNonconstantReduction u S) {i : Fin 4}
    (hi : S.projectedUnitValuation (u i) = maxCoordValuation S.projectedUnitValuation u) (d : S.Dir) : S.w d (u i) = maxCoordValuation (S.w d) u := by
  refine valuation_eq_max_iff.2 fun j => ?_
  obtain ⟨c, hc⟩ : ∃ c : K, S.projectedUnitValuation (u j / u i - algebraMap K F c) < 1 := by
    by_contra h; exact hm ⟨i, j, hi, fun c hc => h ⟨c, hc⟩⟩
  have pos : ∀ w : Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [hu i])
  have h0 : S.projectedUnitValuation (u j / u i) ≤ 1 := by rw [map_div₀, div_le_one₀ (pos _)]; exact valuation_eq_max_iff.1 hi j
  have h1 : S.projectedUnitValuation (algebraMap K F c) ≤ 1 := by
    simpa using S.projectedUnitValuation.map_sub_le h0 hc.le
  have h2 : S.w d (algebraMap K F c) ≤ 1 := by
    rcases eq_or_ne (algebraMap K F c) 0 with z | n
    · simp [z]
    rw [le_iff_dim_lt_or_eq_and_order_ge2 (by simpa using n) one_ne_zero] at h1 ⊢
    rw [S.size, S.const]; rwa [S.real2] at h1
  have h3 : S.w d (u j / u i - algebraMap K F c) < 1 := by
    simpa using DirectionalValuationSystem.direction_lt_of_base_lt9 S d (h := 1) (by simpa using hc)
  have h4 : S.w d (u j / u i) ≤ 1 := by simpa using (S.w d).map_add_le h3.le h2
  rwa [map_div₀, div_le_one₀ (pos _)] at h4

theorem SquareStepGraph.exists_nondegenerate_index {u : Fin 4 → F} {B : Set F} (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (s : NondegenerateSolution D u)
    (hB : base_proof u ⊆ B) : ∃ x, HasNonconstantReduction u (C.S x) := by
  by_contra h
  push_neg at h
  obtain ⟨i, hi⟩ := exists_coordinate_eq_sup2 (C.S C.root).projectedUnitValuation u
  have pos : ∀ w : Valuation F Γ, 0 < w (u i) := fun w => zero_lt_iff.2 (by simp [s.ne i])
  have all := C.forall_of_edge_closed (fun x => (C.S x).projectedUnitValuation (u i) = maxCoordValuation (C.S x).projectedUnitValuation u) (fun e e' he hx => valuation_eq_max_iff.2 fun j => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have := (t _ (div_mem_bounded_products (by norm_num) (List.mem_append_left _ (coord_mem_comparison_list D _ u j))
      (List.mem_append_left _ (coord_mem_comparison_list D _ u i)) (s.ne i))).2.2
    rw [map_div₀, map_div₀, div_le_one₀ (pos _), div_le_one₀ (pos _)] at this
    exact DirectionalValuationSystem.base_indicator_le_of_direction_le _ _ (this.1 (valuation_eq_max_iff.1 (direction_max_of_base_max_no_symmetry s.ne _ (h _) hx e.2) j))) hi
  have z : ∀ j, D (u i / u j) = 0 := fun j => by
    by_contra n
    obtain ⟨x, d, lt⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) n
    exact absurd (valuation_eq_max_iff.1 (direction_max_of_base_max_no_symmetry s.ne _ (h x) (all x) d) j) (not_le.2 lt)
  obtain ⟨a, b, n⟩ := s.exists_nondegenerate_index
  have e : u a / u b = u i / u b / (u i / u a) := by field_simp [s.ne a, s.ne b, s.ne i]
  exact n (by rw [e, D.leibniz_div, z, z]; simp)

theorem SquareStepGraph.dvd_order_of_not_mem_reduction_defect {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T) (g : F) (hg : ∀ δ q, g ∈ T δ q)
    (k : ℤ) (P : (Σ x, (C.S x).Dir) → Prop)
    (keep : ∀ e e', C.Edge e e' → C.height e'.1 < C.height e.1 → P e → ∀ d, P ⟨e'.1, d⟩)
    (local_block_bounds_and_orders : ∀ e, P e → (∃ e', C.Edge e e') ∨ k ∣ secondaryOrder ((C.S e.1).w e.2 g)) (x : C.V) :
    ∀ d, d ∉ C.excludedDirs x → P ⟨x, d⟩ → k ∣ secondaryOrder ((C.S x).w d g) := by
  induction' hn : C.height x using Nat.strong_induction_on with n ih generalizing x
  intro d hd hp
  refine (local_block_bounds_and_orders _ hp).elim (fun ⟨⟨y, d'⟩, he⟩ => ?_) id
  obtain ⟨ex, lt⟩ := (C.side _ _ he).resolve_left hd
  obtain ⟨-, -, l, -, t⟩ := C.edge _ _ he
  have o : secondaryOrder ((C.S y).w d' g) = -secondaryOrder ((C.S x).w d g) := (t g (hg _ _)).1
  have fin : (Function.support fun a => secondaryOrder ((C.S y).w a g)).Finite := (C.S y).fin g
  have sum := (C.S y).sum g
  rw [finsum_eq_sum_of_support_subset _ (s := insert d' (fin.toFinset.erase d')) (fun a ha => by
    by_cases c : a = d' <;> simp_all), Finset.sum_insert (by simp), o, neg_add_eq_zero] at sum
  rw [sum]
  refine Finset.dvd_sum fun a ha => ih _ (hn ▸ lt) y rfl a ?_ (keep _ _ he lt hp a)
  rw [show C.excludedDirs y = {d'} from ex]
  exact (Finset.mem_erase.1 ha).1

end ArithmeticCore.DiophantineExamples
