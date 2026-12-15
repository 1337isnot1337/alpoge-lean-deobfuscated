/- Reading edition
Studies matrices that are integral with unit determinant under a nonarchimedean absolute
value, proves invariance and block rules for maximal minor norms, and shows additivity and
comparison of the global index weight.
-/

import P.Varieties.A.AdelicSlopesAndInvariants

noncomputable section
open Matrix
namespace ProjectiveVarieties2.K
namespace FieldEmbeddings2
variable {E L ι σ τ ρ : Type} [Field E] [Field L] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [Fintype ρ] [DecidableEq ρ] {v : AbsoluteValue L ℝ}

theorem det_mem5 {O : Subring L} {M : Matrix ι ι L} (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)
omit [Fintype ι] [DecidableEq ι] [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
theorem mul_apply_mem2 {O : Subring L} {M : Matrix ι σ L} {M' : Matrix σ τ L} (h : ∀ i j, M i j ∈ O) (h' : ∀ i j, M' i j ∈ O) (i j) : (M * M') i j ∈ O :=
  sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
theorem inv_entry_mem_subfield {F : Subfield L} {M : Matrix ι ι L} (h : ∀ i j, M i j ∈ F) (i j) : M⁻¹ i j ∈ F := by
  rw [inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, adjugate_apply]
  refine mul_mem (inv_mem (det_mem5 (O := F.toSubring) h)) (det_mem5 (O := F.toSubring) fun a b => ?_)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [one_mem _, zero_mem _, h a b]

def int (hNonarch3 : IsNonarchimedean v) : Subring L where
  carrier := {x | v x ≤ 1}
  mul_mem' a b := (v.map_mul _ _).trans_le (mul_le_one₀ a (v.nonneg _) b)
  one_mem' := v.map_one.le
  add_mem' a b := (hNonarch3 _ _).trans (max_le a b)
  zero_mem' := v.map_zero.trans_le zero_le_one
  neg_mem' a := (v.map_neg _).trans_le a

theorem eq_one_of_mul_eq_one_of_le_one7 {x y : L} (a : v x ≤ 1) (b : v y ≤ 1) (h : v (x * y) = 1) : v x = 1 ∧ v y = 1 := by
  rw [v.map_mul] at h
  constructor <;> nlinarith [v.nonneg x, v.nonneg y]

theorem isPrimitive_fromBlocks {k : Matrix ι ι L} {k' : Matrix σ σ L} (h : IsIntegralUnimodular v k) (h' : IsIntegralUnimodular v k') : IsIntegralUnimodular v (fromBlocks k 0 0 k') :=
  ⟨by rintro (i | i) (j | j) <;> simp [h.1, h'.1], by rw [det_fromBlocks_zero₂₁, v.map_mul, h.2, h'.2, one_mul]⟩
theorem isPrimitive_one : IsIntegralUnimodular v (1 : Matrix ι ι L) := ⟨fun i j => by rw [one_apply]; split_ifs <;> simp, by simp⟩
theorem isPrimitive_transpose {k : Matrix ι ι L} (h : IsIntegralUnimodular v k) : IsIntegralUnimodular v kᵀ := ⟨fun i j => h.1 j i, by rw [det_transpose, h.2]⟩

omit [DecidableEq ι] [DecidableEq τ] in
theorem maxMinorNorm_eq_submatrix (X : Matrix ι σ L) (e : τ → ι) (h : ∀ i ∉ Set.range e, X i = 0) : norm2 v X = norm2 v (X.submatrix e id) := by
  have n : ∀ {ι : Type} (X : Matrix ι σ L), 0 ≤ norm2 v X := fun X => Real.iSup_nonneg fun _ => v.nonneg _
  refine le_antisymm (Real.iSup_le (fun I => ?_) (n _)) (Real.iSup_le (fun I => le_ciSup_of_le (Finite.bddAbove_range _) (e ∘ I) le_rfl) (n _))
  by_cases c : ∀ s, I s ∈ Set.range e
  · choose J hIndexJ using c
    obtain rfl : e ∘ J = I := funext hIndexJ
    exact le_ciSup_of_le (Finite.bddAbove_range _) J le_rfl
  · obtain ⟨s, c⟩ := not_forall.1 c
    rw [det_eq_zero_of_row_eq_zero s (congrFun (h _ c)), v.map_zero]
    exact n _

theorem exists_complement_columns {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) : ∃ (q : ℕ) (S' : Matrix ι (Fin q) E) (h' : Matrix (σ ⊕ Fin q) ι E),
    fromCols S S' * h' = 1 ∧ h' * fromCols S S' = 1 ∧ Nonempty (σ ⊕ Fin q ≃ ι) := by
  obtain ⟨N, c⟩ := (Submodule.span E (Set.range Sᵀ)).exists_isCompl
  let B := ((Module.Basis.span h).prod (Module.finBasis E N)).map (Submodule.prodEquivOfIsCompl _ _ c)
  have e : fromCols S (of fun i j => B (.inr j) i) = (Pi.basisFun E ι).toMatrix B := by
    ext i (j | j) <;> simp [Module.Basis.toMatrix_apply, B]
    exact (congrFun (congrArg Subtype.val (Module.Basis.span_apply h j)) i).symm
  exact ⟨_, _, B.toMatrix (Pi.basisFun E ι), e ▸ Module.Basis.toMatrix_mul_toMatrix_flip _ _, e ▸ Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    ⟨B.indexEquiv (Pi.basisFun E ι)⟩⟩

omit [DecidableEq ι] in
theorem linearIndependent_transpose_of_left_inverse {S : Matrix ι σ E} {S' : Matrix σ ι E} (h : S' * S = 1) : LinearIndependent E Sᵀ :=
  mulVec_injective_iff.1 (Function.LeftInverse.injective (g := S'.mulVec) fun x => by rw [mulVec_mulVec, h, one_mulVec])
theorem left {S : Matrix ι σ E} (h : LinearIndependent E Sᵀ) : ∃ S' : Matrix σ ι E, S' * S = 1 := by
  obtain ⟨q, S', h', -, e, -⟩ := exists_complement_columns h
  exact ⟨h'.toRows₁, Matrix.ext fun i j => (congrFun (congrFun e (.inl i)) (.inl j)).trans (by simp [one_apply])⟩

variable (lo : Local2) (hNonarch3 : IsNonarchimedean v)
include lo hNonarch3
theorem minorNorm_primitive_mul {k : Matrix ι ι L} (h : IsIntegralUnimodular v k) (S : Matrix ι σ L) : norm2 v (k * S) = norm2 v S := (((lo L ι σ Unit v hNonarch3).1 k S 1).1 h).1
theorem isPrimitive_inv {k : Matrix ι ι L} (h : IsIntegralUnimodular v k) : IsIntegralUnimodular v k⁻¹ := (((lo L ι ι Unit v hNonarch3).1 k 1 1).1 h).2.1
theorem normFromZero_eq_det_of_zero_outside_range (S : Matrix ι σ L) (f : σ → ι) (h : ∀ i ∉ Set.range f, S i = 0) : norm2 v S = v (S.submatrix f id).det :=
  ((lo L ι σ Unit v hNonarch3).1 1 S 1).2.2.2 f h
theorem normFromZero_square_eq_det (S : Matrix ι ι L) : norm2 v S = v S.det := normFromZero_eq_det_of_zero_outside_range lo hNonarch3 S id fun i n => (n ⟨i, rfl⟩).elim

theorem exists_primitive_triangular_decomp (F : Subfield L) (η : σ ⊕ τ ≃ ι) {g : Matrix ι (σ ⊕ τ) L} (h : ∀ i j, g i j ∈ F) : ∃ (k : Matrix (σ ⊕ τ) (σ ⊕ τ) L) (a : _) (b : _) (c : _),
    g.submatrix η id = k * fromBlocks a b 0 c ∧ IsIntegralUnimodular v k ∧ ∀ i j, k i j ∈ F := by
  obtain ⟨k, b, e, u, -, -, m⟩ := (lo L _ ι Unit v hNonarch3).2 F (fun _ => ()) (Sum.elim 1 0) (g.submatrix η id) (fun _ _ n => (n rfl).elim) fun _ _ => h _ _
  refine ⟨k, b.toBlocks₁₁, b.toBlocks₁₂, b.toBlocks₂₂, ?_, u, fun i j => (m i j).1⟩
  rw [e, ← show b.toBlocks₂₁ = 0 from Matrix.ext fun i j => (m (.inr i) (.inl j)).2.2 one_pos, fromBlocks_toBlocks]

theorem maxMinorNorm_fromBlocks (a : Matrix ρ ρ L) (b : Matrix ρ σ L) (X : Matrix ι σ L) (η : σ ⊕ τ ≃ ι) : norm2 v a * norm2 v X = norm2 v (fromBlocks a b 0 X) := by
  obtain ⟨k, x, y, z, e, u, -⟩ := exists_primitive_triangular_decomp lo hNonarch3 ⊤ η (g := fromCols X 0) fun _ _ => trivial
  have e : X.submatrix η id = k * fromRows x (0 : Matrix τ σ L) := Matrix.ext fun i j => (congrFun (congrFun e i) (.inl j)).trans (by simp [mul_apply])
  have : (fromBlocks a b 0 X).submatrix (Sum.map id η) id = fromBlocks (1 : Matrix ρ ρ L) 0 0 k * fromBlocks a b 0 (fromRows x (0 : Matrix τ σ L)) := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ← e]
    ext (i | i) (j | j) <;> rfl
  rw [maxMinorNorm_eq_submatrix X η fun i n => (n (η.surjective i)).elim, maxMinorNorm_eq_submatrix _ (Sum.map id η) fun i n => (n (Function.surjective_id.sumMap η.surjective i)).elim,
    this, e, minorNorm_primitive_mul lo hNonarch3 u, minorNorm_primitive_mul lo hNonarch3 (isPrimitive_fromBlocks isPrimitive_one u), normFromZero_square_eq_det lo hNonarch3, normFromZero_eq_det_of_zero_outside_range lo hNonarch3 _ .inl (by rintro (i | i) n; exacts [(n ⟨i, rfl⟩).elim, rfl]),
    normFromZero_eq_det_of_zero_outside_range lo hNonarch3 _ (Sum.map id .inl) (by
      rintro (i | i | i) n
      exacts [(n ⟨.inl i, rfl⟩).elim, (n ⟨.inr i, rfl⟩).elim, funext (by rintro (j | j) <;> rfl)]), ← v.map_mul, ← det_fromBlocks_zero₂₁ a b]
  congr 2
  ext (i | i) (j | j) <;> rfl

theorem minorNorm_complement_mul {M M' : Matrix ι (σ ⊕ τ) L} (η : σ ⊕ τ ≃ ι) (h : M'ᵀ * M = 1) : norm2 v M.toCols₁ * norm2 v M' = norm2 v M'.toCols₂ := by
  obtain ⟨k, x, y, z, e, u, -⟩ := exists_primitive_triangular_decomp lo hNonarch3 ⊤ η (g := M) fun _ _ => trivial
  have s : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (X : Matrix ι ρ L), norm2 v X = norm2 v (X.submatrix η id) := fun X =>
    maxMinorNorm_eq_submatrix X η fun i n => (n (η.surjective i)).elim
  have e1 : M.toCols₁.submatrix η id = k * fromRows x (0 : Matrix τ σ L) := Matrix.ext fun i j => (congrFun (congrFun e i) (.inl j)).trans (by simp [mul_apply])
  obtain ⟨b, hb⟩ : ∃ b, b = kᵀ * M'.submatrix η id := ⟨_, rfl⟩
  have p : bᵀ * fromBlocks x y 0 z = 1 := by
    rw [hb, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← e, transpose_submatrix, submatrix_mul_equiv, h, submatrix_id_id]
  rw [← fromBlocks_toBlocks b, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at p
  simp only [Matrix.mul_zero, add_zero] at p
  have q : b.toBlocks₁₂ = 0 := transpose_eq_zero.1 (by
    rw [← Matrix.mul_one b.toBlocks₁₂ᵀ, ← mul_eq_one_comm.1 p.1, ← Matrix.mul_assoc, p.2.2.1, Matrix.zero_mul])
  have d := congrArg det p.1
  rw [s, s M', s M'.toCols₂, e1, minorNorm_primitive_mul lo hNonarch3 u, ← minorNorm_primitive_mul lo hNonarch3 (isPrimitive_transpose u) (M'.submatrix η id), ← minorNorm_primitive_mul lo hNonarch3 (isPrimitive_transpose u) (M'.toCols₂.submatrix η id), ← hb,
    show kᵀ * M'.toCols₂.submatrix η id = b.toCols₂ from hb ▸ rfl, normFromZero_square_eq_det lo hNonarch3 b, normFromZero_eq_det_of_zero_outside_range lo hNonarch3 _ .inl (by rintro (i | i) n; exacts [(n ⟨i, rfl⟩).elim, rfl]),
    normFromZero_eq_det_of_zero_outside_range lo hNonarch3 _ .inr (by rintro (i | i) n; exacts [congrFun q i, (n ⟨i, rfl⟩).elim]), ← v.map_mul]
  rw [det_mul, det_transpose, det_one, mul_comm] at d
  exact congrArg v ((congrArg (x.det * det ·) (fromBlocks_toBlocks b).symm).trans (by
    simp only [q, det_fromBlocks_zero₁₂, ← mul_assoc, d, one_mul]; rfl))

omit hNonarch3
variable [CharZero E] [IsAlgClosed L] {A : ProductFormulaStructure E L}
theorem indexWeight_add_of_minor_mul (dl : SubmodularDegreeExists) {ι' σ' : Type} [Fintype ι'] [DecidableEq ι'] [Fintype σ'] [DecidableEq σ'] {g : A.P → Matrix ι ι L} {g' : A.P → Matrix ι' ι' L}
    {g'' : A.P → Matrix ρ ρ L} (b : IsAdmissibleFamily A g) (b' : IsAdmissibleFamily A g') {S : Matrix ι σ E} {S' : Matrix ι' σ' E} {S'' : Matrix ρ τ E}
    (l : LinearIndependent E Sᵀ) (l' : LinearIndependent E S'ᵀ) (h : ∀ p, norm2 (A.v p) (g p * S.map (A.e p)) * norm2 (A.v p) (g' p * S'.map (A.e p)) =
      norm2 (A.v p) (g'' p * S''.map (A.e p))) : indexWeight A g S + indexWeight A g' S' = indexWeight A g'' S'' := by
  have pos : ∀ {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {g : A.P → Matrix ι ι L} {S : Matrix ι σ E}, IsAdmissibleFamily A g →
      LinearIndependent E Sᵀ → ∀ p, norm2 (A.v p) (g p * S.map (A.e p)) ≠ 0 := fun {ι σ _ _ _ _ g S} b l p => by
    obtain ⟨T, e⟩ := left l
    refine (((lo L ι σ Unit _ (A.hNonarch3 p)).1 1 _ 1).2.2.1 (linearIndependent_transpose_of_left_inverse (S' := T.map (A.e p) * (g p)⁻¹) ?_)).ne'
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (b.1 p).isUnit, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨_, -, -, f⟩ := dl E L ι A g b
  obtain ⟨_, -, -, f'⟩ := dl E L ι' A g' b'
  rw [indexWeight, indexWeight, indexWeight, ← neg_add, ← finsum_add_distrib (f _ S l).2 (f' _ S' l').2]
  exact congrArg _ (finsum_congr fun p => by rw [← h, Real.log_mul (pos b l p) (pos b' l' p)])

omit lo [CharZero E] [IsAlgClosed L] [DecidableEq ι] in
theorem eq_zero_of_empty_columns (g : A.P → Matrix ι ι L) (S : Matrix ι (Fin 0) E) : indexWeight A g S = 0 := by simp [indexWeight, norm2]
omit lo [CharZero E] [IsAlgClosed L] [DecidableEq ι] [DecidableEq ρ] in
theorem indexWeight_congr2 {g : A.P → Matrix ι ι L} {g' : A.P → Matrix ρ ρ L} {S : Matrix ι σ E} {S' : Matrix ρ σ E}
    (h : ∀ p, norm2 (A.v p) (g p * S.map (A.e p)) = norm2 (A.v p) (g' p * S'.map (A.e p))) : indexWeight A g S = indexWeight A g' S' := by simp only [indexWeight, h]
end FieldEmbeddings2
open FieldEmbeddings2

set_option maxHeartbeats 800000 in
theorem splitting_of_destabilizing : Local2 → SubmodularDegreeExists → ExistsMaximalDestabilizing → SlopeSplittingStatement := by
  intro lo dl ex E L ι _ _ _ _ _ _ A g hModelPeriods F hF
  obtain ⟨δ, rowSchedule, scaleChain, hδ⟩ := dl E L ι A g hModelPeriods
  obtain ⟨N, ε, ε0, hN⟩ := ex E _ δ rowSchedule scaleChain
  obtain ⟨s, H, l, rfl⟩ : ∃ (s : ℕ) (H : Matrix ι (Fin s) E), LinearIndependent E Hᵀ ∧ LinearMap.range H.mulVecLin = N :=
    ⟨_, (of (N.subtype ∘ Module.finBasis E N))ᵀ, (Module.finBasis E N).linearIndependent.map' _ N.ker_subtype, (range_mulVecLin _).trans (by
      show Submodule.span E (Set.range (N.subtype ∘ Module.finBasis E N)) = N
      rw [Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_subtype_top])⟩
  replace hδ : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {S : Matrix ι σ E}, LinearIndependent E Sᵀ → indexWeight A g S = δ (LinearMap.range S.mulVecLin) :=
    fun l => (hδ _ _ l).1.trans (congrArg δ (range_mulVecLin _).symm)
  obtain ⟨r, H', h', e1, e2, ⟨η⟩⟩ := exists_complement_columns l
  choose k a b c e u m using fun p => exists_primitive_triangular_decomp lo (A.hNonarch3 p) (F p) η (g := g p * (fromCols H H').map (A.e p))
    (mul_apply_mem2 (O := (F p).toSubring) (hF p).2 fun i j => (hF p).1 _)
  have hDetUnit := fun p => Ne.isUnit fun z : (k p).det = 0 => by simpa [z] using (u p).2
  have dt : ∀ p, (k p).det * ((a p).det * (c p).det) * ((h'.map (A.e p)).submatrix id η).det = (g p).det := fun p => by
    rw [← det_fromBlocks_zero₂₁ _ (b p), ← det_mul, ← e, ← det_mul, ← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_assoc, ← Matrix.map_mul, e1,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, det_submatrix_equiv_self]
  have hNeZero := fun p => mul_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul ((dt p).trans_ne (hModelPeriods.1 p))))
  have hBadFinite : {p | ¬ (IsIntegralUnimodular (A.v p) (a p) ∧ IsIntegralUnimodular (A.v p) (c p))}.Finite := (hModelPeriods.2.union (Set.finite_iUnion fun q : ι × (Fin s ⊕ Fin r) =>
      (A.fin (fromCols H H' q.1 q.2)).union (A.fin (h' q.2 q.1)))).subset fun p n => by_contra fun y => n (by
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists, not_lt, not_not, Prod.forall] at y
    have i := mul_apply_mem2 (O := int (A.hNonarch3 p)) (isPrimitive_inv lo (A.hNonarch3 p) (u p)).1 (M' := (g p * (fromCols H H').map (A.e p)).submatrix η id) fun i j =>
      mul_apply_mem2 (O := int (A.hNonarch3 p)) y.1.1 (fun i j => (y.2 i j).1) _ _
    rw [e, nonsing_inv_mul_cancel_left _ _ (hDetUnit p)] at i
    have ia := fun x y => i (.inl x) (.inl y)
    have hInr := fun x y => i (.inr x) (.inr y)
    have d := mul_mem (det_mem5 (M := a p) ia) (det_mem5 (M := c p) hInr)
    have := eq_one_of_mul_eq_one_of_le_one7 (det_mem5 ia) (det_mem5 hInr) (eq_one_of_mul_eq_one_of_le_one7 (u p).2.le d (eq_one_of_mul_eq_one_of_le_one7 (mul_mem (s := int (A.hNonarch3 p)) (u p).2.le d)
      (det_mem5 (O := int (A.hNonarch3 p)) fun i j => (y.2 _ i).2) ((congrArg _ (dt p)).trans y.1.2)).1).2
    exact ⟨⟨ia, this.1⟩, hInr, this.2⟩)
  have hAAdmissible : IsAdmissibleFamily A a := ⟨fun p => (hNeZero p).1, hBadFinite.subset fun p => mt And.left⟩
  have hCAdmissible : IsAdmissibleFamily A c := ⟨fun p => (hNeZero p).2, hBadFinite.subset fun p => mt And.right⟩
  have bi : IsAdmissibleFamily A fun p => (a p)⁻¹ᵀ := ⟨fun p => by simpa using (hNeZero p).1, hBadFinite.subset fun p => mt fun y => isPrimitive_transpose (isPrimitive_inv lo (A.hNonarch3 p) y.1)⟩
  have tr : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (S : Matrix (Fin s ⊕ Fin r) σ E) p, norm2 (A.v p) (g p * (fromCols H H' * S).map (A.e p)) =
      norm2 (A.v p) (fromBlocks (a p) (b p) 0 (c p) * S.map (A.e p)) := fun S p => by
    rw [← minorNorm_primitive_mul lo (A.hNonarch3 p) (u p) (_ * _), ← Matrix.mul_assoc, ← e, Matrix.map_mul, ← Matrix.mul_assoc, maxMinorNorm_eq_submatrix _ η fun i n => (n (η.surjective i)).elim]
    rfl
  have hIndepAux : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {S : Matrix (Fin s) σ E}, LinearIndependent E Sᵀ →
      indexWeight A a S = δ (LinearMap.range (H * S).mulVecLin) := fun {σ _ _ S} l' => by
    obtain ⟨T, t⟩ := left l
    obtain ⟨T', t'⟩ := left l'
    refine Eq.trans (indexWeight_congr2 fun p => ?_) (hδ (linearIndependent_transpose_of_left_inverse (S' := T' * T) (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, t, Matrix.one_mul, t'])))
    have := tr (fromRows S (0 : Matrix (Fin r) σ E)) p
    simp only [fromCols_mul_fromRows, fromRows_map, Matrix.map_zero _ (map_zero _), fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero] at this
    exact (this.trans (maxMinorNorm_eq_submatrix _ .inl (by rintro (i | i) n; exacts [(n ⟨i, rfl⟩).elim, rfl]))).symm
  have sc : ∀ (n : ℕ) (S : Matrix (Fin r) (Fin n) E), LinearIndependent E Sᵀ → indexWeight A c S ≤ -(ε / (r + 1)) * n := fun n S l' => by
    cases n with
    | zero => simp [eq_zero_of_empty_columns]
    | succ n =>
      obtain ⟨T', t'⟩ := left l'
      obtain ⟨q, -, -, -, -, ⟨θ⟩⟩ := exists_complement_columns l'
      have x := indexWeight_add_of_minor_mul lo dl hAAdmissible hCAdmissible (g'' := g) (S'' := fromCols H H' * fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 S) (linearIndependent_transpose_of_left_inverse (Matrix.one_mul 1)) l' fun p => by
        rw [tr, maxMinorNorm_fromBlocks lo (A.hNonarch3 p) _ (b p * S.map (A.e p)) _ θ]
        simp [fromBlocks_map, fromBlocks_multiply]
      have t : fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 T' * h' * (fromCols H H' * fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 S) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc h', e2]
        simp [fromBlocks_multiply, t']
      rw [hIndepAux (linearIndependent_transpose_of_left_inverse (Matrix.one_mul 1)), Matrix.mul_one, hδ (linearIndependent_transpose_of_left_inverse t)] at x
      have := (hN _).2 fun y : LinearMap.range (fromCols H H' * fromBlocks (1 : Matrix (Fin s) (Fin s) E) 0 0 S).mulVecLin ≤ _ => by
        have := Submodule.finrank_mono y
        rw [LinearMap.finrank_range_of_inj (mulVec_injective_iff.2 (linearIndependent_transpose_of_left_inverse t)), LinearMap.finrank_range_of_inj (mulVec_injective_iff.2 l)] at this
        simp at this
      have z : ((n + 1 : ℕ) : ℝ) ≤ r + 1 := by
        have := Fintype.card_congr θ
        simp only [Fintype.card_sum, Fintype.card_fin] at this
        exact_mod_cast (by omega : n + 1 ≤ r + 1)
      have := (mul_le_mul_of_nonneg_left z (by positivity)).trans_eq (div_mul_cancel₀ ε (by positivity))
      linarith
  have hIndepExtend : ∀ {σ : Type} [Fintype σ] {n : ℕ} {S : Matrix (Fin s ⊕ Fin r) (Fin n) E} (f : σ → _), LinearIndependent E Sᵀ → (∀ i ∉ Set.range f, S i = 0) →
      LinearIndependent E (S.submatrix f id)ᵀ := fun {_ _ _ S} f l z => mulVec_injective_iff.1 fun x y q => mulVec_injective_iff.2 l (funext fun i => by
    by_cases w : i ∈ Set.range f
    · obtain ⟨j, rfl⟩ := w
      exact congrFun q j
    · simp [mulVec, z i w])
  refine ⟨s, r, _, h', fun p => (k p).submatrix η.symm id, fun p => (k p)⁻¹.submatrix id η.symm, a, b, c, ε / (r + 1), e1, e2, by positivity,
    fun p => ⟨?_, ?_, ?_, fun i j => ⟨(u p).1 _ _, (isPrimitive_inv lo (A.hNonarch3 p) (u p)).1 _ _, m p _ _, inv_entry_mem_subfield (m p) _ _⟩⟩, hCAdmissible, fun n S l' _ => sc n S l',
    ⟨fun p => by rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero (bi.1 p) (hCAdmissible.1 p), hBadFinite.subset fun p => mt fun y => isPrimitive_fromBlocks (isPrimitive_transpose (isPrimitive_inv lo (A.hNonarch3 p) y.1)) y.2⟩,
    fun n S l' z => ?_, fun n S l' z => ?_, fun x y => ?_⟩
  · exact Matrix.ext fun i j => Eq.trans (by simp) (congrFun (congrFun (e p) (η.symm i)) j)
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, mul_nonsing_inv _ (hDetUnit p), submatrix_one_equiv]
  · rw [submatrix_mul_equiv, nonsing_inv_mul _ (hDetUnit p), submatrix_id_id]
  · have l1 := hIndepExtend _ l' z
    obtain ⟨q, S', Q, hqSpec, hSSpec, ⟨θ⟩⟩ := exists_complement_columns l1
    have lq : LinearIndependent E Qᵀᵀ := linearIndependent_transpose_of_left_inverse (S' := (fromCols _ S')ᵀ) (by rw [← transpose_mul, hSSpec, transpose_one])
    have x := indexWeight_add_of_minor_mul lo dl bi hAAdmissible (g'' := a) (S'' := Qᵀ.toCols₂) l1 lq fun p => minorNorm_complement_mul lo (A.hNonarch3 p) (M := (a p)⁻¹ᵀ * (fromCols (S.submatrix .inl id) S').map (A.e p)) θ (by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (a p)ᵀ, ← transpose_mul, nonsing_inv_mul _ (hNeZero p).1.isUnit, transpose_one, Matrix.one_mul,
        ← transpose_map, transpose_transpose, ← Matrix.map_mul, hSSpec, Matrix.map_one _ (map_zero _) (map_one _)])
    rw [hIndepAux lq, hIndepAux (S := Qᵀ.toCols₂) (lq.comp _ Sum.inr_injective), mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2
      (mulVec_surjective_iff_exists_right_inverse.2 ⟨(fromCols _ S')ᵀ, by rw [← transpose_mul, hqSpec, transpose_one]⟩))] at x
    refine le_of_eq_of_le (b := indexWeight A (fun p => (a p)⁻¹ᵀ) (S.submatrix .inl id)) (indexWeight_congr2 fun p => ?_)
      (by linarith [(hN (LinearMap.range (H * Qᵀ.toCols₂).mulVecLin)).1])
    have z : ∀ i, S (.inr i) = 0 := fun i => z _ (by simp)
    refine (maxMinorNorm_eq_submatrix _ .inl ?_).trans (congrArg _ (Matrix.ext fun i j => by simp [mul_apply]))
    rintro (i | i) n
    exacts [(n ⟨i, rfl⟩).elim, funext fun j => by simp [mul_apply, z]]
  · refine le_of_eq_of_le (indexWeight_congr2 fun p => ?_) (sc n _ (hIndepExtend _ l' z))
    have z : ∀ i, S (.inl i) = 0 := fun i => z _ (by simp)
    refine (maxMinorNorm_eq_submatrix _ .inr ?_).trans (congrArg _ (Matrix.ext fun i j => by simp [mul_apply]))
    rintro (i | i) n
    exacts [funext fun j => by simp [mul_apply, z], (n ⟨i, rfl⟩).elim]
  · have p : ¬ δ (LinearMap.range H.mulVecLin) ≤ 0 := fun p => y fun n S l' _ => by
      rw [hδ l', zero_mul]; exact (hN _).1.trans p
    refine ⟨Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_⟩ <;> rintro rfl <;> refine p ?_
    · rw [← hδ l, eq_zero_of_empty_columns]
    · rw [hδ (linearIndependent_transpose_of_left_inverse (Matrix.one_mul 1)), mulVecLin_one, LinearMap.range_id] at x
      rwa [LinearMap.range_eq_top.2 (mulVec_surjective_iff_exists_right_inverse.2 ⟨h'.toRows₁, Eq.trans (Matrix.ext fun i j => by simp [mul_apply]) e1⟩)]

end ProjectiveVarieties2.K
