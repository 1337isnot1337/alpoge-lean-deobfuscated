/- Reading edition
Uses independent column selections to lift fibrewise matrix solutions to the
height-controlled ring and constructs uniform kernel generators, left inverses, and
constant-rank bases.
-/

module
public import P.Arithmetic.L.LinearSystemSolutionHeightBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData Matrix

section Field

variable {K : Type*} [Field K] {m n r : Type*} [Fintype n] [Fintype r]

private lemma mul_vec_eq_sum_smul_col (B : Matrix m r K) (y : r → K) : B *ᵥ y = ∑ i, y i • B.col i := by
  ext k
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma exists_independent_subfamily_span_eq {V : Type*} [AddCommGroup V] [Module K V] (v : n → V) :
    ∃ t : Finset n, LinearIndependent K (fun a : t => v a) ∧
      Submodule.span K (Set.range fun a : t => v a) = Submodule.span K (Set.range v) := by
  obtain ⟨b, -, -, hSpanEq53, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K v) (Set.subset_univ _)
  refine ⟨b.toFinite.toFinset, ?_, ?_⟩
  · show LinearIndepOn K v ↑b.toFinite.toFinset
    rwa [Set.Finite.coe_toFinset]
  · have hr : (Set.range fun a : b.toFinite.toFinset => v a) = v '' b := by
      ext x
      constructor
      · rintro ⟨⟨a, ha⟩, rfl⟩
        exact ⟨a, by simpa using ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, by simpa using ha⟩, rfl⟩
    rw [hr]
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    exact hSpanEq53 ⟨j, trivial, rfl⟩

private lemma exists_independent_spanning_columns (A : Matrix m n K) : ∃ t : Finset n,
    LinearIndependent K (A.submatrix id ((↑) : t → n)).col ∧
      ∀ j, ∃ c : t → K, A.submatrix id ((↑) : t → n) *ᵥ c = A.col j := by
  obtain ⟨t, hli, hSpanEq53⟩ := exists_independent_subfamily_span_eq (K := K) A.col
  refine ⟨t, hli, fun j => ?_⟩
  have hj : A.col j ∈ Submodule.span K (Set.range fun a : t => A.col a) :=
    hSpanEq53 ▸ Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hj
  exact ⟨c, by rw [mul_vec_eq_sum_smul_col]; exact hc⟩

private lemma exists_solution_of_columns_in_range {A : Matrix m n K} {B : Matrix m r K}
    (hB : ∀ j, ∃ c, B *ᵥ c = A.col j) {x : n → K} {b : m → K} (hx : A *ᵥ x = b) :
    ∃ y, B *ᵥ y = b := by
  choose c hc using hB
  refine ⟨∑ j, x j • c j, ?_⟩
  rw [Matrix.mulVec_sum, ← hx, mul_vec_eq_sum_smul_col A]
  simp [Matrix.mulVec_smul, hc]

private def extendByZero9 [DecidableEq n] {R : Type*} [Zero R] (t : Finset n) (y : t → R) : n → R :=
  fun j => if h : j ∈ t then y ⟨j, h⟩ else 0

private lemma mul_vec_extend_zero [DecidableEq n] (A : Matrix m n K) (t : Finset n) (y : t → K) :
    A *ᵥ extendByZero9 t y = A.submatrix id ((↑) : t → n) *ᵥ y := by
  rw [mul_vec_eq_sum_smul_col, mul_vec_eq_sum_smul_col,
    ← Finset.sum_subset (Finset.subset_univ t) fun j _ hj => by simp [extendByZero9, hj],
    ← Finset.sum_coe_sort t]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [extendByZero9]
  rfl

end Field

namespace heightControlledRing

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype n] in
private lemma value_extend_zero [DecidableEq n] (t : Finset n) (x : t → heightControlledRing F H) (o : Ω) :
    (fun j => (extendByZero9 t x j).1 o) = extendByZero9 t fun k => (x k).1 o := by
  funext j
  by_cases h : j ∈ t <;> simp [extendByZero9, h]

omit [Fintype n] in
theorem exists_uniform_independent_solution {r : Type*} [Fintype r] (M : Matrix m n (heightControlledRing F H))
    (b : m → heightControlledRing F H) (J : r → n) :
    ∃ x : r → heightControlledRing F H, ∀ o, LinearIndependent (F o) ((M.map (value2 o)).submatrix id J).col →
      ∀ y : r → F o, (((M.map (value2 o)).submatrix id J).mulVec y = fun i => (b i).1 o) → y = fun j => (x j).1 o := by
  classical
  let B := M.submatrix id J
  let P : Ω → Prop := fun o => LinearIndependent (F o) (B.map (value2 o)).col ∧
    ∃ y : r → F o, B.map (value2 o) *ᵥ y = fun i => (b i).1 o
  let c : r → ∀ o, F o := fun j o => if h : P o then h.2.choose j else 0
  have hc : ∀ o, P o → B.map (value2 o) *ᵥ (fun j => c j o) = fun i => (b i).1 o := fun o h => by
    simp only [c, h, ↓reduceDIte]
    exact h.2.choose_spec
  refine ⟨fun j => ⟨c j, solution_coordinate_mem B b c (fun o => ?_) j⟩, fun o hli y hy => ?_⟩
  · by_cases h : P o
    · exact Or.inr ⟨h.1, hc o h⟩
    · exact Or.inl fun j => by simp only [c, h, ↓reduceDIte]
  · exact mulVec_injective_iff.mpr hli (hy.trans (hc o ⟨hli, y, hy⟩).symm)

theorem exists_mul_vec_eq_of_fibrewise_solvable (M : Matrix m n (heightControlledRing F H)) (b : m → heightControlledRing F H)
    (h : ∀ o, ∃ x : n → F o, (M.map (value2 o)).mulVec x = fun i => (b i).1 o) :
    ∃ x : n → heightControlledRing F H, M.mulVec x = b := by
  classical
  choose s hs using fun o => exists_independent_spanning_columns (M.map (value2 o))
  choose X hX using fun t : Finset n => exists_uniform_independent_solution M b ((↑) : t → n)
  refine ⟨fun j => ⟨fun o => (extendByZero9 (s o) (X (s o)) j).1 o,
    finite_selection_mem (fun t => extendByZero9 t (X t) j) s⟩, ?_⟩
  funext i
  apply Subtype.ext
  funext o
  obtain ⟨x, hx⟩ := h o
  obtain ⟨y, hy⟩ := exists_solution_of_columns_in_range (hs o).2 hx
  change value2 o ((M *ᵥ _) i) = _
  rw [RingHom.map_mulVec]
  have hWitness := value_extend_zero (s o) (X (s o)) o
  change (M.map (value2 o) *ᵥ fun j => (extendByZero9 (s o) (X (s o)) j).1 o) i = _
  rw [hWitness, mul_vec_extend_zero,
    ← hX (s o) o (hs o).1 y hy, hy]

theorem exists_fibrewise_kernel_generators (M : Matrix m n (heightControlledRing F H)) :
    ∃ z : n → n → heightControlledRing F H, ∀ o,
      Submodule.span (F o) (Set.range fun a j => (z a j).1 o) = LinearMap.ker (M.map (value2 o)).mulVecLin := by
  classical
  choose s hs using fun o => exists_independent_spanning_columns (M.map (value2 o))
  choose X hX using fun (t : Finset n) (a : n) => exists_uniform_independent_solution M (fun i => M i a) ((↑) : t → n)
  let Z : Finset n → n → n → heightControlledRing F H := fun t a => Pi.single a 1 - extendByZero9 t (X t a)
  refine ⟨fun a k => ⟨fun o => (Z (s o) a k).1 o, finite_selection_mem (fun t => Z t a k) s⟩, fun o => ?_⟩
  let y : n → s o → F o := fun a k => (X (s o) a k).1 o
  have hy : ∀ a, (M.map (value2 o)).submatrix id (↑) *ᵥ y a = (M.map (value2 o)).col a := fun a => by
    obtain ⟨c, hc⟩ := (hs o).2 a
    rw [show y a = c from (hX (s o) a o (hs o).1 c hc).symm]
    exact hc
  have hz : (fun a k => (Z (s o) a k).1 o) = fun a => Pi.single a 1 - extendByZero9 (s o) (y a) := by
    funext a k
    have hWitness := congr_fun (value_extend_zero (s o) (X (s o) a) o) k
    simp only [Z, y, Pi.sub_apply, ← hWitness]
    by_cases hak : k = a
    · subst hak
      simp
    · simp [hak]
  change Submodule.span (F o) (Set.range fun a k => (Z (s o) a k).1 o) = _
  rw [hz]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [Matrix.mulVec_sub, mul_vec_extend_zero, hy]
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have h0 : ∑ a, x a • y a = 0 := mulVec_injective_iff.mpr (hs o).1 (by
      rw [Matrix.mulVec_sum, Matrix.mulVec_zero, ← hx, mul_vec_eq_sum_smul_col (M.map (value2 o))]
      simp [Matrix.mulVec_smul, hy])
    have he : ∑ a, x a • extendByZero9 (s o) (y a) = 0 := by
      funext k
      by_cases hk : k ∈ s o
      · simpa [extendByZero9, hk, Finset.sum_apply] using congr_fun h0 ⟨k, hk⟩
      · simp [extendByZero9, hk]
    have hx' : x = ∑ a, x a • (Pi.single a 1 - extendByZero9 (s o) (y a)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, he, sub_zero]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx']
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem exists_left_inverse_of_fibrewise_col_li [DecidableEq n] (M : Matrix m n (heightControlledRing F H))
    (h : ∀ o, LinearIndependent (F o) (M.map (value2 o)).col) :
    ∃ N : Matrix n m (heightControlledRing F H), N * M = 1 := by
  have hExistsPreimage : ∀ k : n, ∃ x : m → heightControlledRing F H, Mᵀ *ᵥ x = Pi.single k 1 := fun k =>
    exists_mul_vec_eq_of_fibrewise_solvable Mᵀ _ fun o => by
      classical
      obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (M.map (value2 o)).mulVecLin
        (LinearMap.ker_eq_bot.mpr (mulVec_injective_iff.mpr (h o)))
      have h1 : LinearMap.toMatrix' g * M.map (value2 o) = 1 := by
        rw [← LinearMap.toMatrix'_toLin' (M.map (value2 o)), ← LinearMap.toMatrix'_comp,
          Matrix.toLin'_apply', hg, LinearMap.toMatrix'_id]
      refine ⟨LinearMap.toMatrix' g k, funext fun j => ?_⟩
      have := congr_fun (congr_fun h1 k) j
      by_cases hjk : j = k
      · subst hjk
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
      · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm, hjk, Matrix.one_apply,
          Ne.symm hjk] using this
  choose N hN using hExistsPreimage
  refine ⟨Matrix.of N, Matrix.ext fun k j => ?_⟩
  have := congr_fun (hN k) j
  rw [Matrix.mulVec_transpose] at this
  by_cases hjk : j = k
  · subst hjk
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using this
  · simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, hjk, Ne.symm hjk] using this

omit [Fintype n] in
theorem exists_uniform_basis_of_const_rank (u : m → n → heightControlledRing F H) {r : ℕ}
    (hr : ∀ o, Module.finrank (F o) (Submodule.span (F o) (Set.range fun a j => (u a j).1 o)) = r) :
    ∃ z : Fin r → n → heightControlledRing F H, ∀ o, LinearIndependent (F o) (fun a j => (z a j).1 o) ∧
      Submodule.span (F o) (Set.range fun a j => (z a j).1 o) =
        Submodule.span (F o) (Set.range fun a j => (u a j).1 o) := by
  classical
  choose t ht using fun o => exists_independent_subfamily_span_eq (K := F o) fun a j => (u a j).1 o
  have hcard : ∀ o, Nat.card (t o) = r := fun o => by
    rw [← hr o, ← (ht o).2, finrank_span_eq_card (ht o).1, Nat.card_eq_fintype_card]
  let Z : Finset m → Fin r → n → heightControlledRing F H := fun t' =>
    if h : Nat.card t' = r then fun a => u ((Finite.equivFinOfCardEq h).symm a) else 0
  refine ⟨fun a j => ⟨fun o => (Z (t o) a j).1 o, finite_selection_mem (fun t' => Z t' a j) t⟩, fun o => ?_⟩
  have hz : (fun a j => (Z (t o) a j).1 o) =
      (fun a : t o => fun j => (u a j).1 o) ∘ (Finite.equivFinOfCardEq (hcard o)).symm := by
    funext a j
    simp only [Z, Function.comp_apply]
    rw [dite_eq_left_of_eq_true (eq_true (hcard o))]
  change LinearIndependent (F o) (fun a j => (Z (t o) a j).1 o) ∧
    Submodule.span (F o) (Set.range fun a j => (Z (t o) a j).1 o) = _
  rw [hz, (Equiv.surjective _).range_comp]
  exact ⟨(ht o).1.comp _ (Equiv.injective _), (ht o).2⟩

end heightControlledRing

end ArithmeticCore.FrobeniusProjectiveFiltration
