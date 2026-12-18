/- Reading edition
Develops closure properties for field elements expressible as degree-bounded polynomial
values, plus frame independence of products and a determinant criterion derived from
antisymmetric wedge relations among linear combinations.
-/

import Mathlib
set_option autoImplicit false

namespace ValuationHeights3.P.EqualityExpansion
open MvPolynomial Set Matrix
noncomputable section
variable {Ω K L σ ι τ : Type} [Field Ω] [Field K] [Field L] [Algebra K L]

theorem homogeneousEvaluation {A : Type} [CommRing A] [Algebra K A] {P : MvPolynomial σ K} {d : ℕ} (h : P.IsHomogeneous d) (z : σ → A) (t : A) :
    aeval (fun j => z j * t) P = aeval z P * t ^ d := by
  simp only [aeval_def, eval₂_eq, Finset.sum_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
  exact Finset.sum_congr rfl fun u m => by rw [← h (mem_support_iff.1 m)]; simp [Finsupp.weight_apply, Finsupp.sum]
theorem exists_fin_expansion_of_isHomogeneous [Fintype σ] [DecidableEq σ] {P : MvPolynomial σ K} {d : ℕ} (h : P.IsHomogeneous d) : ∃ α : (σ → Fin (d + 1)) → σ →₀ ℕ,
    ∑ μ, P.coeff (α μ) • (if ∑ i, (μ i : ℕ) = d then ∏ i, X i ^ (μ i : ℕ) else 0) = P := by
  let α : (σ → Fin (d + 1)) → σ →₀ ℕ := fun μ => Finsupp.equivFunOnFinite.symm fun i => μ i
  refine ⟨α, Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) ((Finset.sum_of_injOn (f := fun μ => monomial (α μ) (P.coeff (α μ))) (g := fun ν =>
    monomial ν (P.coeff ν)) (t := P.support ∪ Finset.univ.image α) α (fun _ _ _ _ e => funext fun i => Fin.ext (DFunLike.congr_fun e i))
    (by simp) (fun ν _ n => by_contra fun z => ?_) fun _ _ => rfl).trans ((Finset.sum_subset Finset.subset_union_left fun ν _ n => by
      rw [notMem_support_iff.1 n, map_zero]).symm.trans P.as_sum.symm))⟩
  · split_ifs with e
    · rw [monomial_eq, ← smul_eq_C_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
    · rw [h.coeff_eq_zero (mt (α μ).degree_eq_sum.symm.trans e), map_zero, zero_smul]
  have : ν.degree = d := by_contra fun w => z (by rw [h.coeff_eq_zero w, map_zero])
  exact n ⟨fun i => ⟨ν i, Nat.lt_succ_of_le (this ▸ ν.le_degree i)⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩
theorem mem_hom_iff_intertwines {J : Ideal (MvPolynomial σ K)} [J.IsPrime] {κ d : ℕ} (t : Algebra.trdeg K (MvPolynomial σ K ⧸ J) = (κ + 1 : ℕ))
    {z : σ → L} (h : ∀ P ∈ J, aeval (fun j => (C (z j) * X () : MvPolynomial Unit L)) P = 0) {o} (e : z o = 1) {f : Fin κ → σ}
    (a : AlgebraicIndependent K (z ∘ f)) {F} (m : F.IsHomogeneous d) (u : aeval z F = 0) : F ∈ J := by
  let ψ := Ideal.Quotient.liftₐ J _ h
  let b : Unit ⊕ Fin κ → MvPolynomial σ K ⧸ J := fun s => Ideal.Quotient.mk J (X (s.elim (fun _ => o) f))
  have i : AlgebraicIndependent K (ψ ∘ b) := by
    let B := MvPolynomial (Unit ⊕ Fin κ) K
    let θ : Unit ⊕ Fin κ → B := Sum.elim (X ∘ .inl) fun j => X (.inr j) * X (.inl ())
    have n : algebraMap B (FractionRing B) (X (.inl ())) ≠ 0 := by simp [B]
    have := ((algebraicIndependent_X _ K).map' (f := IsScalarTower.toAlgHom K B (FractionRing B)) (IsFractionRing.injective _ _))
    have := ((show AlgebraicIndependent K θ from .of_comp (aeval (Sum.elim (fun _ => algebraMap B (FractionRing B) (X (.inl ())))
      fun j => algebraMap B (FractionRing B) (X (.inr j)) / algebraMap B (FractionRing B) (X (.inl ())))) (by
        convert this using 1
        exact funext (Sum.rec (fun _ => by simp [θ, B]) fun j => by simp [θ, B, n]))).map'
          (f := aeval _) (a.sumElim_comp (algebraicIndependent_X Unit L)))
    convert this using 1
    exact funext (Sum.rec (fun _ => (aeval_X _ _).trans (by simp [θ, e, B])) fun j => (aeval_X _ _).trans (by simp [θ, B]))
  have := ((i.of_comp ψ).isTranscendenceBasis_of_trdeg_le_of_finite (by simp [t, add_comm])).isAlgebraic
  refine Ideal.Quotient.eq_zero_iff_mem.1 (by_contra fun n => ?_)
  obtain ⟨⟨_, r⟩, hRNe, s, w⟩ := (this.isAlgebraic _).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
  obtain ⟨p, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval K b).le r
  refine hRNe (Subtype.ext ((congrArg (aeval b) (i.eq_zero_of_aeval_eq_zero p ?_)).trans (map_zero _)))
  have : ψ (Ideal.Quotient.mk J F) = 0 := (homogeneousEvaluation m _ _).trans (mul_eq_zero_of_left
    ((comp_aeval_apply z (IsScalarTower.toAlgHom K L _) F).symm.trans (by rw [u, map_zero])) _)
  exact (comp_aeval_apply b ψ p).symm.trans (by rw [show aeval b p = _ * s from w, map_mul, this, zero_mul])
variable [Algebra Ω L]
section
variable [Fintype ι]
variable (Ω) in
def Frame2 {m : ℕ} (v : Fin m → ι → L) : Prop := ∀ i, ∃ K : IntermediateField Ω L, (∀ j ≠ i, ∀ l, v j l ∈ K) ∧ LinearIndependent K (v i)
omit [Fintype ι] in
theorem Frame2.sub2 {m r : ℕ} {v : Fin m → ι → L} (h : Frame2 Ω v) {f : Fin r → Fin m} (i : Function.Injective f) : Frame2 Ω (v ∘ f) := fun a =>
  (h (f a)).imp fun _ k => ⟨fun _ n => k.1 _ (i.ne n), k.2⟩
theorem Frame2.toTensor2 {m : ℕ} {v : Fin m → ι → L} (h : Frame2 Ω v) : LinearIndependent Ω fun T : Fin m → ι => ∏ i, v i (T i) := by
  classical
  induction m with
  | zero => exact linearIndependent_unique_iff.2 (by simp)
  | succ m ih =>
    obtain ⟨K, k, l⟩ := h 0
    refine Fintype.linearIndependent_iff.2 fun u z T => ?_
    have := Fintype.linearIndependent_iff.1 l (fun a => ⟨∑ T : Fin m → ι, u (Fin.cons a T) • ∏ i, v i.succ (T i),
      sum_mem fun T _ => K.smul_mem (prod_mem fun i _ => k _ i.succ_ne_zero _)⟩) (by
        rw [← z, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
        simp [IntermediateField.smul_def, Finset.mul_sum, Fin.prod_univ_succ, mul_comm, Fin.consEquiv]) (T 0)
    simpa using Fintype.linearIndependent_iff.1 (ih (h.sub2 (Fin.succ_injective m))) _ (congrArg Subtype.val this) (Fin.tail T)
theorem Frame2.det {r : ℕ} {v : Fin r → Fin r → L} (h : Frame2 Ω v) : (of v).det ≠ 0 := fun z => by
  rw [← det_transpose, det_apply'] at z
  simpa using Fintype.linearIndependent_iff.1 (h.toTensor2.comp (fun s : Equiv.Perm (Fin r) => s) DFunLike.coe_injective)
    (fun s => ((Equiv.Perm.sign s : ℤ) : Ω)) (by simpa [Algebra.smul_def] using z) 1
theorem det_ne_zero_of_symmetric_products [DecidableEq ι] {t : ι → L} (l : LinearIndependent Ω t) {A B : Matrix ι ι Ω} (h : A.det ≠ 0) (n : B ≠ 0)
    (p : ∀ i j, (∑ s, A i s • t s) * ∑ s, B j s • t s = (∑ s, A j s • t s) * ∑ s, B i s • t s) : B.det ≠ 0 := fun z => by
  obtain ⟨u, u0, e⟩ := exists_vecMul_eq_zero_iff.2 z
  obtain ⟨j, b⟩ := Function.ne_iff.1 n
  have k : ∀ M : Matrix ι ι Ω, ∑ s, (u ᵥ* M) s • t s = ∑ i, u i • ∑ s, M i s • t s := fun M => by
    simp only [vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]; exact Finset.sum_comm
  have l := Fintype.linearIndependent_iff.1 l
  refine u0 (eq_zero_of_vecMul_eq_zero h (funext (l _ ((mul_eq_zero_iff_right fun w => b (funext (l _ w))).1 ?_))))
  rw [k, Finset.sum_mul, Finset.sum_congr rfl fun i _ => (smul_mul_assoc _ _ _).trans ((congrArg _ (p i j)).trans (mul_smul_comm _ _ _).symm),
    ← Finset.mul_sum, ← k, e]
  simp
end
theorem kerFixedField {m κ : ℕ} {y : Fin m × Fin κ → L} (a : AlgebraicIndependent Ω y) (i : Fin m) : ∃ K : IntermediateField Ω L,
    (∀ j ≠ i, ∀ c, IsAlgebraic (Algebra.adjoin Ω (range fun p => y (j, p))) c → c ∈ K) ∧ AlgebraicIndependent K fun p => y (i, p) :=
  ⟨(algebraicClosure (IntermediateField.adjoin Ω (y '' {p | p.1 ≠ i})) L).restrictScalars Ω, fun j n _ h => mem_algebraicClosure_iff.2
    (IntermediateField.isAlgebraic_adjoin_iff.2 (h.tower_top_of_subalgebra_le (Algebra.adjoin_mono
      (range_subset_iff.2 fun p => mem_image_of_mem y (x := (j, p)) (a := {p | p.1 ≠ i}) n)))),
    (IntermediateField.algebraicIndependent_adjoin_iff.2 ((a.adjoin_of_disjoint (t := {p | p.1 = i}) disjoint_compl_left).comp
      (fun p => ⟨(i, p), rfl⟩) fun _ _ e => congrArg (·.1.2) e)).algebraicClosure⟩
variable {k : Type} [Field k] [Algebra k L] (v : σ → L) {g g' : ℕ} {a b : L}
variable (k g a) in
def isChartPlace : Prop := ∃ p : MvPolynomial σ k, p.totalDegree ≤ g ∧ aeval v p = a
variable {v}
theorem isChartPlace.up (h : isChartPlace k v g a) (l : g ≤ g') : isChartPlace k v g' a := h.imp fun _ u => ⟨u.1.trans l, u.2⟩
theorem isChartPlace.mul (h : isChartPlace k v g a) (h' : isChartPlace k v g' b) : isChartPlace k v (g + g') (a * b) := let ⟨p, c, d⟩ := h; let ⟨q, e, f⟩ := h'
  ⟨p * q, (totalDegree_mul p q).trans (add_le_add c e), by rw [map_mul, d, f]⟩
theorem isChartPlace.sub2 (h : isChartPlace k v g a) (h' : isChartPlace k v g b) : isChartPlace k v g (a - b) := let ⟨p, c, d⟩ := h; let ⟨q, e, f⟩ := h'
  ⟨p - q, (totalDegree_sub p q).trans (max_le c e), by rw [map_sub, d, f]⟩
theorem isChartPlace_zero : isChartPlace k v g 0 := ⟨0, by simp, map_zero _⟩
theorem isChartPlace.isChartPlace_ite (h : isChartPlace k v g a) (c : Prop) [Decidable c] : isChartPlace k v g (if c then a else 0) := by split_ifs; exacts [h, isChartPlace_zero]
theorem bounded_value_coord_pow (i) (n : ℕ) : isChartPlace k v n (v i ^ n) := ⟨X i ^ n, (totalDegree_X_pow i n).le, by simp⟩
theorem isChartPlace_sum {s : Finset ι} {f : ι → L} (h : ∀ i, isChartPlace k v g (f i)) : isChartPlace k v g (∑ i ∈ s, f i) := by
  choose p c d using h
  exact ⟨∑ i ∈ s, p i, totalDegree_finsetSum_le fun i _ => c i, by simp [d]⟩
theorem isChartPlace_prod {s : Finset ι} {f : ι → L} {n : ι → ℕ} (h : ∀ i, isChartPlace k v (n i) (f i)) : isChartPlace k v (∑ i ∈ s, n i) (∏ i ∈ s, f i) := by
  choose p c d using h
  exact ⟨∏ i ∈ s, p i, (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => c i), by simp [d]⟩
theorem aeval_mem_of_total_degree_le {K : IntermediateField Ω L} (h : ∀ l, v l ∈ K) (P : MvPolynomial σ Ω) : aeval v P ∈ K :=
  Algebra.adjoin_le (S := K.toSubalgebra) (range_subset_iff.2 h) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)
theorem eq_zero_of_zsmul_eq_zero {ρ : Fin 2 → Type} {γ : ∀ a, ρ a → L} (h : ∀ a, ∃ q : MvPolynomial σ k, q.totalDegree ≤ g ∧ aeval v q ≠ 0 ∧ ∀ J,
    ∃ p : MvPolynomial σ k, p.totalDegree ≤ g ∧ aeval v q * γ a J = aeval v p) : ∃ π : Option (Σ a, ρ a) → MvPolynomial σ k,
      (∀ o, (π o).totalDegree ≤ g + g) ∧ aeval v (π none) ≠ 0 ∧ ∀ a J, aeval v (π (some ⟨a, J⟩)) = aeval v (π none) * γ a J := by
  choose q quotOfSize_one hDvd28 p p1 p2 using h
  exact ⟨fun o => o.elim (q 0 * q 1) fun s => q s.1.rev * p s.1 s.2, Option.rec ((totalDegree_mul _ _).trans (add_le_add (quotOfSize_one _) (quotOfSize_one _)))
    fun s => (totalDegree_mul _ _).trans (add_le_add (quotOfSize_one _) (p1 _ _)), (map_mul _ _ _).trans_ne (mul_ne_zero (hDvd28 0) (hDvd28 1)),
    Fin.forall_fin_two.2 ⟨fun J => by simp [← p2, mul_left_comm, mul_assoc], fun J => by simp [← p2, mul_assoc]⟩⟩
section
variable [Algebra k Ω] [IsScalarTower k Ω L] {β : τ → Ω}
theorem isAlgebraic_adjoin_of_base_extension (h : IsAlgebraic (Algebra.adjoin k (range (Sum.elim (algebraMap Ω L ∘ β) v))) a) : IsAlgebraic (Algebra.adjoin Ω (range v)) a :=
  h.tower_top_of_subalgebra_le (B := (Algebra.adjoin Ω (range v)).restrictScalars k) (Algebra.adjoin_le (range_subset_iff.2
    (Sum.rec (fun i => (Algebra.adjoin Ω (range v)).algebraMap_mem (β i)) fun p => Algebra.subset_adjoin (R := Ω) ⟨p, rfl⟩)))
open IntermediateField in
theorem mem_adjoin_base_of_generating (t : adjoin k (range β) = ⊤) (h : a ∈ adjoin Ω (range v)) : a ∈ adjoin k (range (Sum.elim (algebraMap Ω L ∘ β) v)) := by
  generalize e : adjoin k (range (Sum.elim (algebraMap Ω L ∘ β) v)) = E
  have s := range_subset_iff.1 (adjoin_le_iff.1 e.le)
  have u : adjoin k (range β) ≤ E.comap (IsScalarTower.toAlgHom k Ω L) := adjoin_le_iff.2 (range_subset_iff.2 fun l => s (.inl l))
  have w : adjoin Ω (range v) ≤ E.toSubfield.toIntermediateField fun _ => u (t.ge mem_top) :=
    adjoin_le_iff.2 (range_subset_iff.2 fun l => s (.inr l))
  exact w h
end
variable [Fintype ι]
theorem opt (u : Option ι → Ω) (s : ι → L) : ∑ o, u o • o.elim a (fun l => 0 - s l) = 0 ↔ u none • a = ∑ l, u (some l) • s l := by
  simp [Fintype.sum_option, add_neg_eq_zero]
theorem exists_eval_relation_of_mem_span {I : Ideal (MvPolynomial σ Ω)} (h : ∀ P ∈ I, aeval v P = 0) {P : ι → MvPolynomial σ Ω} {Q i}
    (m : Ideal.Quotient.mk I (X i * Q) ∈ Submodule.span Ω (range fun l => Ideal.Quotient.mk I (P l))) :
    ∃ t : ι → Ω, v i ^ 1 * aeval v Q = ∑ l, t l • aeval v (P l) := by
  obtain ⟨t, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
  have := congrArg (Ideal.Quotient.liftₐ I (aeval v) h) e
  rw [map_sum] at this
  exact ⟨t, (show _ = aeval v (X i * Q) by simp).trans (this.symm.trans (Finset.sum_congr rfl fun l _ => map_smul _ _ _))⟩
variable [DecidableEq ι] (π t : ι → L)
def antisymmetricEntry (J l : ι × ι) : L := ((if l.1 = J.2 then π J.1 else 0) - if l.1 = J.1 then π J.2 else 0) * t l.2
variable {π t}
omit [Fintype ι] in
theorem bounded_value_wedge_entry (h : ∀ i, isChartPlace k v g (π i)) (h' : ∀ i, isChartPlace k v g' (t i)) (J l) : isChartPlace k v (g + g') (antisymmetricEntry π t J l) :=
  (((h _).isChartPlace_ite _).sub2 ((h _).isChartPlace_ite _)).mul (h' _)
theorem boundedCoannihilator {W : Type} [Zero W] {Q : W → Prop} (f : W → Ω) (l : LinearIndependent Ω t) {A : Matrix ι ι Ω} (h : A.det ≠ 0) (n : a ≠ 0)
    (e : ∀ i, π i = a * ∑ s, A i s • t s) (r : (∃ u : ι × ι → Ω, u ≠ 0 ∧ ∀ J, ∑ l, u l • antisymmetricEntry π t J l = 0) → ∃ p : ι × ι → W, (∀ l, Q (p l)) ∧
      (fun l => f (p l)) ≠ 0 ∧ ∀ J, ∑ l, f (p l) • antisymmetricEntry π t J l = 0) : ∃ B : ι → ι → W, (∀ i j, Q (B i j)) ∧
    (of fun i j => f (B i j)).det ≠ 0 ∧ ∀ i j, π i * ∑ s, f (B j s) • t s = π j * ∑ s, f (B i s) • t s := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim, by simp, isEmptyElim⟩
  have c : ∀ (u : ι × ι → Ω) J, ∑ l, u l • antisymmetricEntry π t J l = 0 ↔ π J.1 * ∑ s, u (J.2, s) • t s = π J.2 * ∑ s, u (J.1, s) • t s := fun u J => by
    simp [antisymmetricEntry, Fintype.sum_prod_type_right, sub_mul, smul_sub, Finset.mul_sum, sub_eq_zero]
  obtain ⟨B, hBScaled, hBTagCap, hBIndexCard⟩ := r ⟨fun l => A l.1 l.2, fun z => h (det_eq_zero_of_row_eq_zero (Classical.arbitrary _)
    fun s => congrFun z (_, s)), fun J => (c _ J).2 (by simp only [e]; ring)⟩
  replace hBIndexCard := fun i j => (c _ _).1 (hBIndexCard (i, j))
  exact ⟨fun i j => B (i, j), fun _ _ => hBScaled _, det_ne_zero_of_symmetric_products l h (fun z => hBTagCap (funext fun l => congrFun (congrFun z l.1) l.2))
    fun i j => mul_left_cancel₀ n (by simpa only [e, mul_assoc, of_apply] using hBIndexCard i j), hBIndexCard⟩

end
end ValuationHeights3.P.EqualityExpansion
