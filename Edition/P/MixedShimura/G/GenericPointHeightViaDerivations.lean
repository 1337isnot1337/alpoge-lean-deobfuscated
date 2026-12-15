/- Reading edition
Bounds heights of generic points on families cut out by weighted polynomial equations,
comparing derivations, determinant estimates and transcendence degree in an ultraproduct
to bound height by root discriminant and degree.
-/

import P.MixedShimura.D.DerivationsAndAlgebraicIndependence
import P.Siegel.R.RamificationHeightStatements

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open MvPolynomial NumberField
open Filter (atTop eventually_all hyperfilter)
variable {ι Z : Type} [Fintype ι] [Fintype Z] {g : ℕ}

def exists_polynomial_simple_root {F : Type} [CommRing F] (μ : Z → MvPolynomial ι ℤ) (z : Z → F) (x : ι → F) : F := ∑ m, z m * aeval x (μ m)
omit [Fintype ι] in
lemma map_weightedSum {F F' : Type} [CommRing F] [CommRing F'] (φ : F →+* F') (μ : Z → MvPolynomial ι ℤ) (z : Z → F) (x : ι → F) :
    φ (exists_polynomial_simple_root μ z x) = exists_polynomial_simple_root μ (fun m => φ (z m)) fun b => φ (x b) := by
  simp only [exists_polynomial_simple_root, map_sum, map_mul]
  exact Finset.sum_congr rfl fun m _ => congrArg _ (aeval_comp_alg_hom2 φ.toIntAlgHom x _).symm
def HasTangentHeightLowerBound {k : Type} [Field k] [NumberField k] (f : Option (Fin g) → ι) (μ : ι → Z → MvPolynomial ι ℤ) (z : ι → Z → k) (h t : ℝ)
    (x : ι → k) : Prop := x (f none) = 1 ∧
  (∀ b ∉ Set.range f, exists_polynomial_simple_root (μ b) (z b) x = 0 ∧ exists_polynomial_simple_root (fun m => pderiv b (μ b m)) (z b) x ≠ 0) ∧
  Height.logHeight x ≤ h * Module.finrank ℚ k ∧ ∀ W : Option (Fin g) → ι → k, W none = x →
    (∀ l o, W (some l) (f o) = if o = some l then 1 else 0) →
    (∀ l, ∀ b ∉ Set.range f, ∑ b', exists_polynomial_simple_root (fun m => pderiv b' (μ b m)) (z b) x * W (some l) b' = 0) →
      assemble_differential_row_bounds W ≠ 0 ∧ t * Module.finrank ℚ k ≤ Height.logHeight (assemble_differential_row_bounds W)
lemma logHeight_complex_eq (h0 : GlobalSections2) {κ : Type} [Fintype κ] {k : ComplexSubfield} [NumberField k] {x : κ → k} (h : x ≠ 0) :
    projectiveHeight (fun i => (x i : ℂ)) = Height.logHeight x / Module.finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, x, 1, one_ne_zero, h, fun _ => (one_mul _).symm,
    (div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne').symm⟩).1
lemma derivation_weightedSum {k F : Type} [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (μ : Z → MvPolynomial ι ℤ) (z : Z → F)
    (x : ι → F) : D (exists_polynomial_simple_root μ z x) = ∑ b, exists_polynomial_simple_root (fun m => pderiv b (μ m)) z x * D (x b) + ∑ m, aeval x (μ m) * D (z m) := by
  simp only [exists_polynomial_simple_root, map_sum, D.leibniz, smul_eq_mul, derivation_aeval_eq_sum_pderiv43, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
lemma derivation_ratio_mem2 {k F : Type} [Field k] [Field F] [Algebra k F] (𝕂 : IntermediateField k F) (N : Submodule 𝕂 F)
    (D : Derivation k F F) {f : Option (Fin g) → ι} {μ : ι → Z → MvPolynomial ι ℤ}
    (hμ : ∀ b, ∀ b' ∉ Set.range f, b' ≠ b → ∀ m, pderiv b' (μ b m) = 0) (z : ι → Z → 𝕂) (x : ι → 𝕂) (x1 : x (f none) = 1)
    (he : ∀ b ∉ Set.range f, exists_polynomial_simple_root (μ b) (z b) x = 0 ∧ exists_polynomial_simple_root (fun m => pderiv b (μ b m)) (z b) x ≠ 0)
    (hz : ∀ b m, D (z b m) ∈ N) (ht : ∀ l, D (x (f (some l))) ∈ N) (b b' : ι) : D ((x b : F) / x b') ∈ N := by
  classical
  have r : ∀ b ∈ Set.range f, D (x b) ∈ N := by
    rintro _ ⟨_ | l, rfl⟩
    · simp [x1]
    · exact ht l
  have all : ∀ b, D (x b) ∈ N := fun b => by
    by_cases hb : b ∈ Set.range f
    · exact r b hb
    have e := derivation_weightedSum D (μ b) (fun m => algebraMap 𝕂 F (z b m)) fun b => algebraMap 𝕂 F (x b)
    simp only [← map_weightedSum] at e
    rw [(he b hb).1, map_zero, map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), add_assoc] at e
    refine (N.smul_mem_iff (he b hb).2).1 ?_
    rw [Algebra.smul_def]
    refine (eq_neg_of_add_eq_zero_left e.symm).symm ▸ neg_mem (add_mem (N.sum_mem fun b' hb' => ?_) (N.sum_mem fun m _ => ?_))
    · by_cases c : b' ∈ Set.range f
      · exact N.smul_mem _ (r b' c)
      · simp [exists_polynomial_simple_root, hμ b b' c (Finset.ne_of_mem_erase hb')]
    · rw [show aeval (fun b => algebraMap 𝕂 F (x b)) (μ b m) = algebraMap 𝕂 F (aeval x (μ b m)) from
        aeval_comp_alg_hom2 (algebraMap 𝕂 F).toIntAlgHom x _]
      exact N.smul_mem _ (hz b m)
  rw [D.leibniz_div]
  exact N.smul_mem ((x b')⁻¹ ^ 2) (sub_mem (N.smul_mem (x b') (all b)) (N.smul_mem (x b) (all b')))
lemma det_eq_prod_det_of_block_triangular {k κ R I : Type} [Field k] [Fintype κ] [DecidableEq κ] [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    (A : Matrix (κ × R ⊕ I) (κ × R ⊕ I) k) (h1 : ∀ p a, A p (.inr a) = if .inr a = p then 1 else 0)
    (h2 : ∀ l i l' i', i' ≠ i → A (.inl (l, i)) (.inl (l', i')) = 0) :
    A.det = ∏ i, (Matrix.of fun l l' => A (.inl (l, i)) (.inl (l', i))).det := by
  have : A = Matrix.fromBlocks (Matrix.blockDiagonal fun i => Matrix.of fun l l' => A (.inl (l, i)) (.inl (l', i))) 0
      A.toBlocks₂₁ 1 := by
    ext (⟨l, i⟩ | a) (⟨l', i'⟩ | a')
    · by_cases c : i = i'
      · subst c; simp
      · simp [Matrix.blockDiagonal_apply, c, h2 l i l' i' (Ne.symm c)]
    · simp [h1]
    · rfl
    · simp [h1, Matrix.one_apply, eq_comm]
  conv_lhs => rw [this]
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_blockDiagonal, Matrix.det_one, mul_one]

section
variable {R : Type} [Fintype R] [DecidableEq R] [DecidableEq ι] [DecidableEq Z] (f : Option (Fin g) → ι)
  (μ : ι → Z → MvPolynomial ι ℤ)
def residue_partition_sum_mem {k : Type} [Field k] (z : ι → Z → k) (x : R → ι → k) : (R × ι × ι) ⊕ (ι × Z) → k :=
  Sum.elim (fun v => x v.1 v.2.1 / x v.1 v.2.2) fun p => z p.1 p.2
def selectedColumnIndex (I : Finset (ι × Z)) (J : R → Fin g → ι) (b : R → ι) : (Fin g × R) ⊕ I → (R × ι × ι) ⊕ (ι × Z) :=
  Sum.map (fun v => (v.2, J v.2 v.1, b v.2)) Subtype.val
structure Loc {k : Type} [Field k] (z : ι → Z → k) (x : R → ι → k) (I : Finset (ι × Z))
    (d : (Fin g × R) ⊕ I → (R × ι × ι) ⊕ (ι × Z) → k) : Prop where
  e1 : ∀ p q, d p (selectedColumnIndex I (fun _ l => f (some l)) (fun _ => f none) q) = if q = p then 1 else 0
  e2 : ∀ l i i' b b', i' ≠ i → d (.inl (l, i)) (.inl (i', b, b')) = 0
  e3 : ∀ p i b b', x i b' ^ 2 * d p (.inl (i, b, b')) = d p (.inl (i, b, f none)) * x i b' - x i b * d p (.inl (i, b', f none))
  hSumZero12 : ∀ l i, ∀ b ∉ Set.range f, ∑ b', exists_polynomial_simple_root (fun j => pderiv b' (μ b j)) (z b) (x i) * d (.inl (l, i)) (.inl (i, b', f none)) = 0
variable {f μ}
lemma exists_local_derivation_basis {k G : Type} [Field k] [CharZero k] [Field G] [Algebra k G] (𝕂 : IntermediateField k G)
    (hμ : ∀ b, ∀ b' ∉ Set.range f, b' ≠ b → ∀ m, pderiv b' (μ b m) = 0) (z : ι → Z → 𝕂) (x : R → ι → 𝕂)
    (x1 : ∀ i, x i (f none) = 1)
    (he : ∀ i, ∀ b ∉ Set.range f, exists_polynomial_simple_root (μ b) (z b) (x i) = 0 ∧ exists_polynomial_simple_root (fun m => pderiv b (μ b m)) (z b) (x i) ≠ 0)
    (F : Type) [Field F] [Algebra k F] [Algebra F G] [IsScalarTower k F G] (hF : ∀ b m, ∃ y, algebraMap F G y = z b m)
    (hx : AlgebraicIndependent F fun v : Fin g × R => (x v.2 (f (some v.1)) : G)) :
    ∃ (I : Finset (ι × Z)) (δ : (Fin g × R) ⊕ I → Derivation k G G) (d : _ → _ → 𝕂),
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun j => ((residue_partition_sum_mem z x j : 𝕂) : G))) = Fintype.card ((Fin g × R) ⊕ I) ∧
      (∀ p j, δ p (residue_partition_sum_mem z x j : 𝕂) = d p j) ∧ Loc f μ z x I d := by
  obtain ⟨I, hI, hIndep⟩ := exists_basis_controlling_derivations (k := k) fun p : ι × Z => (z p.1 p.2 : G)
  have ind := hI.sumElim_of_tower (by rintro _ ⟨p, rfl⟩; exact hF _ _) hx
  obtain ⟨tt, hTtEq⟩ : ∃ tt, tt = selectedColumnIndex (R := R) I (fun _ l => f (some l)) fun _ => f none := ⟨_, rfl⟩
  have d1 : ∀ i b, residue_partition_sum_mem z x (.inl (i, b, f none)) = x i b := fun i b => by simp [residue_partition_sum_mem, x1]
  have t1 : ∀ l i, residue_partition_sum_mem z x (tt (.inl (l, i))) = x i (f (some l)) := fun l i => hTtEq ▸ d1 _ _
  have t2 : ∀ a, residue_partition_sum_mem z x (tt (.inr a)) = z a.1.1 a.1.2 := fun a => hTtEq ▸ rfl
  have hAlgIndep : AlgebraicIndependent k ((fun j => ((residue_partition_sum_mem z x j : 𝕂) : G)) ∘ tt) := by
    convert ind using 1
    ext (v | p)
    exacts [congrArg Subtype.val (t1 _ _), congrArg Subtype.val (t2 _)]
  have pt : ∀ (N : Submodule 𝕂 G) (D : Derivation k G G), (∀ a, D (residue_partition_sum_mem z x (tt (.inr a)) : 𝕂) ∈ N) → (∀ b m, D (z b m) ∈ N) ∧
      ∀ i, (∀ l, D (residue_partition_sum_mem z x (tt (.inl (l, i))) : 𝕂) ∈ N) → ∀ b b', D (residue_partition_sum_mem z x (.inl (i, b, b')) : 𝕂) ∈ N := fun N D h => by
    simp only [t1, t2] at h ⊢
    have hz := hIndep 𝕂 N D (fun p => Subtype.prop _) fun p hp => h ⟨p, hp⟩
    exact ⟨fun b m => hz (b, m), fun i hi b b' => derivation_ratio_mem2 𝕂 N D hμ z (x i) (x1 i) (he i) (fun b j => hz (b, j)) hi b b'⟩
  have all : ∀ (N : Submodule 𝕂 G) (D : Derivation k G G), (∀ a, D (residue_partition_sum_mem z x (tt a) : 𝕂) ∈ N) → ∀ j, D (residue_partition_sum_mem z x j : 𝕂) ∈ N := by
    rintro N D h (⟨i, b, b'⟩ | p)
    exacts [(pt N D fun _ => h _).2 i (fun _ => h _) b b', (pt N D fun _ => h _).1 p.1 p.2]
  choose δ hδ using fun p => MixedShimura2.K.exists_derivation_of_algebraic_independent _ _ _ _ hAlgIndep fun q => if q = p then 1 else 0
  have hδ : ∀ p q, δ p (residue_partition_sum_mem z x (tt q) : 𝕂) = if q = p then 1 else 0 := hδ
  choose d hd using fun p j => Submodule.mem_one.1 (all 1 (δ p) (fun q => Submodule.mem_one.2
    ⟨if q = p then 1 else 0, by rw [hδ]; split_ifs <;> simp⟩) j)
  have hDeltaBot : ∀ l i a, δ (.inl (l, i)) (residue_partition_sum_mem z x (tt (.inr a)) : 𝕂) ∈ (⊥ : Submodule 𝕂 G) := fun l i a => by rw [hδ]; simp
  have inj := (algebraMap 𝕂 G).injective
  refine ⟨I, δ, d, trdeg_adjoin_eq_card_of_derivations _ tt hAlgIndep fun D h j => (Submodule.mem_bot 𝕂).1 (all ⊥ D (fun a => (Submodule.mem_bot 𝕂).2 (h a)) j),
    fun p j => (hd p j).symm, fun p q => inj ?_, fun l i i' b b' ne => inj ?_, fun p i b b' => inj ?_, fun l i b hb => inj ?_⟩
  · rw [hd, ← hTtEq, hδ]; split_ifs <;> simp
  · rw [hd, map_zero]
    exact (Submodule.mem_bot 𝕂).1 ((pt ⊥ _ (hDeltaBot l i)).2 i' (fun l' => by rw [hδ]; simp [ne]) b b')
  · simp only [map_mul, map_sub, map_pow, hd, d1]
    exact sq_mul_derivation_div (δ p) _ _
  · have e := derivation_weightedSum (δ (.inl (l, i))) (μ b) (fun j => algebraMap 𝕂 G (z b j)) fun b => algebraMap 𝕂 G (x i b)
    have z0 : ∀ j, δ (.inl (l, i)) (algebraMap 𝕂 G (z b j)) = 0 := fun j => (Submodule.mem_bot 𝕂).1 ((pt ⊥ _ (hDeltaBot l i)).1 b j)
    simp only [← map_weightedSum, (he i b hb).1, map_zero, z0, mul_zero, Finset.sum_const_zero, add_zero] at e
    simp only [map_sum, map_mul, map_zero, hd, d1]
    exact e.symm
lemma Loc.ev {𝒰 : Filter ℕ} {k : ℕ → Type} [∀ m, Field (k m)] {G : Type} [Field G] (φ : (∀ m, k m) →+* G)
    (hφ : ∀ a b, φ a = φ b → ∀ᶠ m in 𝒰, a m = b m) {z : ι → Z → ∀ m, k m} {x : R → ι → ∀ m, k m} {I : Finset (ι × Z)}
    {d : (Fin g × R) ⊕ I → (R × ι × ι) ⊕ (ι × Z) → ∀ m, k m}
    (h : Loc f μ (fun b j => φ (z b j)) (fun i b => φ (x i b)) I fun p j => φ (d p j)) :
    ∀ᶠ m in 𝒰, Loc f μ (fun b j => z b j m) (fun i b => x i b m) I fun p j => d p j m := by
  have hEvBasis := eventually_all.2 fun p => eventually_all.2 fun q => hφ _ (if q = p then 1 else 0)
    ((h.e1 p q).trans (by split_ifs <;> simp))
  have E2 : ∀ᶠ m in 𝒰, ∀ l i i' b b', i' ≠ i → d (.inl (l, i)) (.inl (i', b, b')) m = 0 := by
    simp only [eventually_all]
    exact fun l i i' b b' ne => hφ _ 0 ((h.e2 l i i' b b' ne).trans (map_zero φ).symm)
  have hEvPair := eventually_all.2 fun p => eventually_all.2 fun i => eventually_all.2 fun b => eventually_all.2 fun b' =>
    hφ (x i b' ^ 2 * d p (.inl (i, b, b'))) (d p (.inl (i, b, f none)) * x i b' - x i b * d p (.inl (i, b', f none)))
      (by simpa only [map_mul, map_sub, map_pow] using h.e3 p i b b')
  have hEvBound := eventually_all.2 fun l => eventually_all.2 fun i => eventually_all.2 fun b => eventually_all.2 fun hb =>
    hφ (∑ b', exists_polynomial_simple_root (fun j => pderiv b' (μ b j)) (z b) (x i) * d (.inl (l, i)) (.inl (i, b', f none))) 0
      (by simpa only [map_sum, map_mul, map_zero, map_weightedSum] using h.hSumZero12 l i b hb)
  filter_upwards [hEvBasis, E2, hEvPair, hEvBound] with m e1 e2 e3 hSumZero12
  refine ⟨fun p q => (e1 p q).trans (by split_ifs <;> rfl), e2, e3, fun l i b hb => ?_⟩
  have := map_sum (Pi.evalRingHom k m) (fun b' => exists_polynomial_simple_root (fun j => pderiv b' (μ b j)) (z b) (x i) *
    d (.inl (l, i)) (.inl (i, b', f none))) Finset.univ
  simp only [map_mul, map_weightedSum] at this
  exact this.symm.trans (hSumZero12 l i b hb)
lemma eventually_local_trdeg {𝒰 : Filter ℕ} [𝒰.NeBot] (hU : 𝒰 ≤ atTop) {k : ℕ → Type} [∀ m, Field (k m)] [∀ m, CharZero (k m)] {G : Type}
    [Field G] [CharZero G] (φ : (∀ m, k m) →+* G) (hφ : ∀ a b, φ a = φ b ↔ ∀ᶠ m in 𝒰, a m = b m) (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹)
    (hμ : ∀ b, ∀ b' ∉ Set.range f, b' ≠ b → ∀ m, pderiv b' (μ b m) = 0) (z : ι → Z → ∀ m, k m) (P : ∀ m, (ι → k m) → Prop)
    (hP : ∀ m x, P m x → x (f none) = 1 ∧ ∀ b ∉ Set.range f, exists_polynomial_simple_root (μ b) (fun j => z b j m) x = 0 ∧
      exists_polynomial_simple_root (fun m => pderiv b (μ b m)) (fun j => z b j m) x ≠ 0)
    (hd : ∀ m (Q : MvPolynomial (Fin g) (k m)), Q ≠ 0 → Q.totalDegree ≤ m → ∃ x, P m x ∧ eval (fun l => x (f (some l))) Q ≠ 0) :
    ∃ (x : R → ι → ∀ m, k m) (I : Finset (ι × Z)) (δ : (Fin g × R) ⊕ I → Derivation (⊥ : Subfield G) G G) (d : _ → _ → ∀ m, k m),
      (∀ m i, P m fun b => x i b m) ∧ Algebra.trdeg (⊥ : Subfield G) (IntermediateField.adjoin (⊥ : Subfield G) (Set.range
        fun j => φ fun m => residue_partition_sum_mem (fun b j => z b j m) (fun i b => x i b m) j)) = Fintype.card ((Fin g × R) ⊕ I) ∧
      (∀ p j, δ p (φ fun m => residue_partition_sum_mem (fun b j => z b j m) (fun i b => x i b m) j) = φ (d p j)) ∧
      ∀ᶠ m in 𝒰, Loc f μ (fun b j => z b j m) (fun i b => x i b m) I fun p j => d p j m := by
  obtain ⟨K, hK⟩ : ∃ K : Subfield G, ∀ a, a ∈ K ↔ ∃ b, φ b = a :=
    ⟨{ φ.range with inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, hi a⟩ }, fun _ => Iff.rfl⟩
  obtain ⟨F, _, hFLeK, hZMem⟩ : ∃ (F : Subfield G) (_ : Countable F), F ≤ K ∧ ∀ b j, φ (z b j) ∈ F :=
    ⟨Subfield.closure (Set.range fun p : ι × Z => φ (z p.1 p.2)), Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.finite_range _).countable.le_aleph0 le_rfl)),
      Subfield.closure_le.2 (by rintro _ ⟨p, rfl⟩; exact (hK _).2 ⟨_, rfl⟩), fun b j => Subfield.subset_closure ⟨(b, j), rfl⟩⟩
  obtain ⟨x, hx⟩ := exists_algebraic_independent_lift hU φ hφ (Y := fun m => R → {x // P m x}) (fun m x (v : Fin g × R) => (x v.2).1 (f (some v.1)))
    (fun m => exists_eval_ne_zero_on_product_points (fun (x : {x // P m x}) l => x.1 (f (some l))) m fun Q p0 d =>
      (hd m Q p0 d).elim fun x a => ⟨⟨x, a.1⟩, a.2⟩) F fun a h => (hK a).1 (hFLeK h)
  obtain ⟨basisVec4, gp, hx⟩ : ∃ basisVec4 : R → ι → ∀ m, k m, (∀ m i, P m fun b => basisVec4 i b m) ∧
      AlgebraicIndependent F fun v : Fin g × R => φ (basisVec4 v.2 (f (some v.1))) := ⟨fun i b m => (x m i).1 b, fun m i => (x m i).2, hx⟩
  letI : Algebra (⊥ : Subfield G) F := (Subfield.inclusion bot_le).toAlgebra
  have : IsScalarTower (⊥ : Subfield G) F G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨𝕂, ψ, hPsiSpec, hPsiMem⟩ : ∃ (𝕂 : IntermediateField (⊥ : Subfield G) G) (ψ : (∀ m, k m) →+* 𝕂),
      (∀ a, (ψ a : G) = φ a) ∧ Function.Surjective ψ := ⟨Subfield.extendScalars (bot_le (a := K)),
    φ.codRestrict _ fun a => (hK _).2 ⟨a, rfl⟩, fun _ => rfl, fun y => ((hK _).1 y.2).imp fun _ e => Subtype.ext e⟩
  have hψ : ∀ a b, ψ a = ψ b → ∀ᶠ m in 𝒰, a m = b m := fun a b e => (hφ _ _).1 (by rw [← hPsiSpec, ← hPsiSpec, e])
  have ev : ∀ (ν : Z → MvPolynomial ι ℤ) b i m, exists_polynomial_simple_root ν (z b) (basisVec4 i) m = exists_polynomial_simple_root ν (fun j => z b j m) fun b => basisVec4 i b m :=
    fun ν b i m => map_weightedSum (Pi.evalRingHom k m) ν _ _
  obtain ⟨I, δ, d, total_degree_aeval_le_sq, hδ, L⟩ := exists_local_derivation_basis 𝕂 hμ (fun b j => ψ (z b j)) (fun i b => ψ (basisVec4 i b))
    (fun i => by rw [show basisVec4 i (f none) = 1 from _root_.funext fun m => (hP _ _ (gp m i)).1, map_one]) (fun i b hb => ⟨by
      rw [← map_weightedSum ψ, show exists_polynomial_simple_root (μ b) (z b) (basisVec4 i) = 0 from _root_.funext fun m =>
        (ev _ b i m).trans ((hP _ _ (gp m i)).2 b hb).1, map_zero], fun c => by
      rw [← map_weightedSum ψ] at c
      obtain ⟨m, hm⟩ := (hψ _ 0 (c.trans (map_zero ψ).symm)).exists
      exact ((hP _ _ (gp m i)).2 b hb).2 ((ev _ b i m).symm.trans hm)⟩) F (fun b j => ⟨⟨_, hZMem b j⟩, (hPsiSpec _).symm⟩)
    (by simpa only [hPsiSpec] using hx)
  choose hXi3 hbSize using fun p j => hPsiMem (d p j)
  obtain rfl : d = fun p j => ψ (hXi3 p j) := by ext1 p; ext1 j; exact (hbSize p j).symm
  have hResidueEq : ∀ j, ((residue_partition_sum_mem (fun b j => ψ (z b j)) (fun i b => ψ (basisVec4 i b)) j : 𝕂) : G) =
      φ fun m => residue_partition_sum_mem (fun b j => z b j m) (fun i b => basisVec4 i b m) j := by
    rintro (⟨i, b, b'⟩ | p)
    · show (ψ (basisVec4 i b) : G) / ψ (basisVec4 i b') = φ (basisVec4 i b / basisVec4 i b')
      rw [hPsiSpec, hPsiSpec, div_eq_mul_inv, ← hi, ← map_mul, ← div_eq_mul_inv]
    · exact hPsiSpec _
  rw [_root_.funext hResidueEq] at total_degree_aeval_le_sq
  exact ⟨basisVec4, I, δ, hXi3, gp, total_degree_aeval_le_sq, fun p j => by rw [← hResidueEq, hδ, hPsiSpec], L.ev ψ hψ⟩
def transpose_killing_mul (g : ℕ) (ι R I : Type) : R ⊕ R ⊕ I → Type := Sum.elim (fun _ => Option (Fin g) → ι) (Sum.elim (fun _ => ι) fun _ => Fin 2)
instance hFirstEstimate2 {I : Type} : ∀ b, Fintype (transpose_killing_mul g ι R I b) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option (Fin g) → ι)))
  (Sum.rec (fun _ => inferInstanceAs (Fintype ι)) fun _ => inferInstanceAs (Fintype (Fin 2)))
variable {k : Type} [Field k] {z : ι → Z → k} {x : R → ι → k} {I : Finset (ι × Z)}
  {d : (Fin g × R) ⊕ I → (R × ι × ι) ⊕ (ι × Z) → k}
variable (f z x d) in
def augmentedCoordinateFamily : ∀ b, transpose_killing_mul g ι R I b → k := Sum.rec (fun i => assemble_differential_row_bounds fun o b => o.elim (x i b) fun l => d (.inl (l, i)) (.inl (i, b, f none)))
  (Sum.rec x fun p => ![z p.1.1 p.1.2, 1])
def hIdem4 (g : ℕ) {R I : Type} : R ⊕ R ⊕ I → ℤ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => -(g + 1)) fun _ => -2)
lemma Loc.low [NumberField k] (L : Loc f μ z x I d) {h t a : ℝ} (gp : ∀ i, HasTangentHeightLowerBound f μ z h t (x i))
    (hz : ∀ b j, Height.logHeight₁ (z b j) / Module.finrank ℚ k ≤ a) : (∀ b, augmentedCoordinateFamily f z x d b ≠ 0) ∧
      Fintype.card R * t + (Fintype.card R * (-((g : ℝ) + 1) * h) + Fintype.card I * (-2 * a)) ≤
        ∑ b, hIdem4 g b * (Height.logHeight (augmentedCoordinateFamily f z x d b) / Module.finrank ℚ k) := by
  have d0 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have E : ∀ i, augmentedCoordinateFamily f z x d (.inl i) ≠ 0 ∧ t * Module.finrank ℚ k ≤ Height.logHeight (augmentedCoordinateFamily f z x d (.inl i)) := fun i => by
    refine (gp i).2.2.2 (fun o b => o.elim (x i b) fun l => d (.inl (l, i)) (.inl (i, b, f none))) rfl ?_ fun l => L.hSumZero12 l i
    rintro l (_ | l')
    · simpa [(gp i).1] using L.e3 (.inl (l, i)) i (f none) (f none)
    · simpa [selectedColumnIndex] using L.e1 (.inl (l, i)) (.inl (l', i))
  constructor
  · rintro (i | i | p)
    exacts [(E i).1, fun c => one_ne_zero ((gp i).1.symm.trans (congrFun c (f none))), fun c => one_ne_zero (congrFun c (1 : Fin 2))]
  simp only [hIdem4, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  push_cast
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun p _ => ?_))
  · rw [one_mul, le_div_iff₀ d0]; exact (E i).2
  · exact mul_le_mul_of_nonpos_left ((div_le_iff₀ d0).2 (gp i).2.2.1) (neg_nonpos.2 (by positivity))
  · have := hz p.1.1 p.1.2
    rw [Height.logHeight₁_eq_logHeight] at this
    exact mul_le_mul_of_nonpos_left this (by norm_num)
lemma Loc.up (L : Loc f μ z x I d) (hyPos : ∀ b, augmentedCoordinateFamily f z x d b ≠ 0) (v : AbsoluteValue k ℝ) {s : ℝ} (s0 : 0 ≤ s)
    (hWitness : ∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) {ρ : ℕ} (e : Fin ρ ≃ (Fin g × R) ⊕ I) : ∃ I' : Fin ρ → _,
      (Matrix.of fun i j => d (e i) (I' j)).det ≠ 0 ∧ ∑ b, hIdem4 g b * Real.log (⨆ i, v (augmentedCoordinateFamily f z x d b i)) ≤
        Real.log (v (Matrix.of fun i j => d (e i) (I' j)).det) - ∑ j, 2 * Real.posLog (v (residue_partition_sum_mem z x (I' j))) +
          (Fintype.card R * (g + 1) : ℕ) * s := by
  choose b₀ J l1 routing_lower_bound hSumLe50 using fun i => exists_minor_with_log_lower_bound v s0 hWitness (fun o b => o.elim (x i b) fun l => d (.inl (l, i)) (.inl (i, b, f none)))
    (fun l b b' => d (.inl (l, i)) (.inl (i, b, b'))) (fun l => L.e3 _ i) (hyPos (.inr (.inl i))) (hyPos (.inl i))
  have de : (Matrix.of fun i j => d (e i) (selectedColumnIndex I J b₀ (e j))).det =
      ∏ i, (Matrix.of fun l l' => d (.inl (l, i)) (.inl (i, J i l', b₀ i))).det :=
    (Matrix.det_submatrix_equiv_self e (Matrix.of fun p q => d p (selectedColumnIndex I J b₀ q))).trans
      (det_eq_prod_det_of_block_triangular _ (fun p a => L.e1 p (.inr a)) fun l i l' i' ne => L.e2 l i i' _ _ ne)
  refine ⟨fun j => selectedColumnIndex I J b₀ (e j), de ▸ Finset.prod_ne_zero_iff.2 fun i _ => l1 i, ?_⟩
  rw [de, map_prod, Real.log_prod fun i _ => v.ne_zero (l1 i), e.sum_comp fun q => 2 * Real.posLog (v (residue_partition_sum_mem z x (selectedColumnIndex I J b₀ q)))]
  simp only [hIdem4, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hPosLogZero : ∀ q : Fin g × R, Real.posLog (v (residue_partition_sum_mem z x (selectedColumnIndex I J b₀ (.inl q)))) = 0 := fun q =>
    (Real.posLog_eq_zero_iff _).2 ((abs_of_nonneg (v.nonneg _)).trans_le (routing_lower_bound q.2 _))
  have hLogEq : ∀ p : I, Real.log (⨆ i, v (augmentedCoordinateFamily f z x d (.inr (.inr p)) i)) = Real.posLog (v (residue_partition_sum_mem z x (selectedColumnIndex I J b₀ (.inr p)))) := fun p => by
    rw [Real.posLog_eq_log_max_one (v.nonneg _)]
    refine congrArg _ (le_antisymm (ciSup_le (ι := Fin 2) (Fin.forall_fin_two.2 ⟨le_max_right _ _, v.map_one.trans_le
      (le_max_left _ _)⟩)) (max_le (v.map_one.symm.trans_le ?_) ?_))
    exacts [Finite.le_ciSup (fun i => v (augmentedCoordinateFamily f z x d (.inr (.inr p)) i)) (1 : Fin 2),
      Finite.le_ciSup (fun i => v (augmentedCoordinateFamily f z x d (.inr (.inr p)) i)) (0 : Fin 2)]
  have hLogSumLe : ∑ i, (Real.log (⨆ j, v (augmentedCoordinateFamily f z x d (.inl i) j)) - (g + 1) * Real.log (⨆ j, v (augmentedCoordinateFamily f z x d (.inr (.inl i)) j))) ≤ _ :=
    Finset.sum_le_sum fun i _ => hSumLe50 i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at hLogSumLe
  simp only [hPosLogZero, hLogEq, ← Finset.mul_sum, Finset.sum_const_zero]
  push_cast
  linarith
end

lemma false_of_generic_height_growth (h0 : GlobalSections2) (hg : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement) (u1 : hNeg) (hPlace10 : DerivationHeightStatement) (S : UltraHeightData) (hU : (S.𝒰 : Filter ℕ) ≤ atTop)
    {f : Option (Fin g) → ι} {μ : ι → Z → MvPolynomial ι ℤ}
    (hμ : ∀ b, ∀ b' ∉ Set.range f, b' ≠ b → ∀ m, pderiv b' (μ b m) = 0) (z : ι → Z → ∀ m, S.k m) (a : ℝ) (a0 : 0 ≤ a)
    (hz : ∀ b i m, S.ht (z b i) m ≤ a) (t : ℕ → ℝ) (ht : ∀ m, (g + 3 / 2) * S.h m ≤ t m)
    (hd : ∀ m (P : MvPolynomial (Fin g) (S.k m)), P ≠ 0 → P.totalDegree ≤ m →
      ∃ x, @HasTangentHeightLowerBound _ _ _ _ _ _ _ (S.binaryEquiv m) f μ (fun b i => z b i m) (S.h m) (t m) x ∧ eval (fun l => x (f (some l))) P ≠ 0) : False := by
  classical
  have binaryEquiv := S.binaryEquiv
  obtain ⟨r, hr⟩ := exists_nat_gt (4 * a * Fintype.card (ι × Z) + 2)
  obtain ⟨basisVec4, I, δ, hXi3, gp, total_degree_aeval_le_sq, hδ, E⟩ := eventually_local_trdeg (R := Fin r) hU S.φ (fun _ _ => S.germ_eq_iff_eventually_eq) S.phi_inv hμ z
    (fun m => HasTangentHeightLowerBound f μ (fun b i => z b i m) (S.h m) (t m)) (fun _ _ h => ⟨h.1, h.2.1⟩) hd
  have E' := E.mono fun m l => l.low (gp m) fun b j => (div_le_iff₀ (S.pos m)).1 (hz b j m)
  obtain ⟨k₀, -, o, -⟩ := u1 S
  have := hPlace10 S ⊥ _ _ (transpose_killing_mul g ι (Fin r) I) _ 1 (Fintype.card (Fin r) * (g + 1))
    (fun j m => residue_partition_sum_mem (fun b j => z b j m) (fun i b => basisVec4 i b m) j) (fun i => δ ((Fintype.equivFin _).symm i))
    (fun i => hXi3 ((Fintype.equivFin _).symm i)) (fun m => augmentedCoordinateFamily f (fun b j => z b j m) (fun i b => basisVec4 i b m) fun p j => hXi3 p j m)
    (hIdem4 g) (fun _ _ => False) 0 (o ▸ bot_le (a := k₀)) ?_ total_degree_aeval_le_sq (fun i j => hδ _ j) (fun m T hT => by
      rw [Finset.eq_empty_of_forall_notMem fun v hWitness => let ⟨_, c, _⟩ := hT v hWitness; c]; simp) (by simp) ?_ 1 one_pos
  · obtain ⟨m, e1, e2, e3⟩ := (this.and E').exists
    simp only [logHeight_complex_eq h0 (e2 _)] at e1
    have := e3.trans e1
    have c : (Fintype.card I : ℝ) ≤ Fintype.card (ι × Z) := Nat.cast_le.2 (Fintype.card_subtype_le _)
    have hp := S.pos m
    rw [Fintype.card_fin] at this
    nlinarith [mul_le_mul_of_nonneg_left (ht m) (Nat.cast_nonneg (α := ℝ) r), mul_lt_mul_of_pos_right hr hp,
      mul_le_mul_of_nonneg_right c (mul_nonneg a0 hp.le)]
  · rintro (⟨i, b, b'⟩ | p)
    · refine ⟨_, 1, rfl, .of_forall fun m => ?_⟩
      rw [UltraHeightData.ht, div_le_one (S.pos m), div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)]
      exact ((hg _ (S.k m) ι fun b => basisVec4 i b m).2.1 b b').trans (gp m i).2.2.1
    · exact ⟨_, a, rfl, .of_forall (hz p.1 p.2)⟩
  filter_upwards [E, E'] with m l e
  refine ⟨e.1, fun v s s0 hWitness => ?_⟩
  obtain ⟨I', hIUp, hIUpSpec⟩ := l.up e.1 v s0 hWitness (Fintype.equivFin _).symm
  exact ⟨I', fun _ => false, hIUp, fun j c => by simp at c, by rw [Nat.cast_one, one_mul]; exact hIUpSpec⟩

def GenericPointHeightStatement : Prop := ∀ (ι Z : Type) [Fintype ι] [Fintype Z] (g : ℕ) (f : Option (Fin g) → ι) (μ : ι → Z → MvPolynomial ι ℤ) (a : ℝ),
  0 ≤ a → (∀ b, ∀ b' ∉ Set.range f, b' ≠ b → ∀ m, pderiv b' (μ b m) = 0) → ∃ n : ℕ, ∀ (k : ComplexSubfield) [NumberField k] (z : ι → Z → k)
    (h c : ℝ), 0 ≤ c → (∀ b i, Height.logHeight₁ (z b i) ≤ a * (h + 1) * Module.finrank ℚ k) →
    (∀ P : MvPolynomial (Fin g) k, P ≠ 0 → P.totalDegree ≤ n →
      ∃ x, HasTangentHeightLowerBound f μ z h ((g + 2) * h - c) x ∧ eval (fun l => x (f (some l))) P ≠ 0) → h ≤ (n + 2) * (logRootDiscriminant2 k + Module.finrank ℚ k + c)
lemma logRootDiscriminant_nonneg4 (k : ComplexSubfield) [NumberField k] : 0 ≤ logRootDiscriminant2 k :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero k))) (Nat.cast_nonneg _)
theorem generic_point_height_bound (h0 : GlobalSections2) (hg : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement) (u1 : hNeg) (hPlace10 : DerivationHeightStatement) : GenericPointHeightStatement := by
  intro ι Z _ _ g f μ a a0 hμ
  by_contra! H
  choose k binaryEquiv z h c c0 hz hd lt using H
  have d1 : ∀ m, (1 : ℝ) ≤ Module.finrank ℚ (k m) := fun m => Nat.one_le_cast.2 Module.finrank_pos
  have hFieldProp := fun m => logRootDiscriminant_nonneg4 (k m)
  have key : ∀ m : ℕ, 2 + 2 * c m ≤ h m ∧ (m + 1) * (logRootDiscriminant2 (k m) + Module.finrank ℚ (k m)) ≤ h m := fun m => by
    have := lt m
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (c0 m)
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (add_nonneg (hFieldProp m) (zero_le_one.trans (d1 m)))
    constructor <;> nlinarith [d1 m, hFieldProp m, c0 m]
  have pos : ∀ m, 0 < h m := fun m => by linarith [(key m).1, c0 m]
  refine false_of_generic_height_growth h0 hg u1 hPlace10 ⟨hyperfilter ℕ, k, binaryEquiv, h, pos, squeeze_zero (fun m => div_nonneg (by linarith [d1 m, hFieldProp m]) (pos m).le)
    (fun m => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)⟩ Nat.hyperfilter_le_atTop hμ
    (fun b i m => z m b i) (2 * a) (by linarith) (fun b i m => ?_) _ (fun m => ?_) hd
  · rw [div_le_div_iff₀ (pos m) (by positivity)]; linarith [(key m).2]
  · refine (div_le_iff₀ (pos m)).2 ((div_le_iff₀ (by linarith [d1 m])).2 ((hz m b i).trans
      (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))))
    nlinarith [(key m).1, c0 m]
  · show (g + 3 / 2) * h m ≤ _
    linarith [(key m).1]
end MixedShimura2.Special2
