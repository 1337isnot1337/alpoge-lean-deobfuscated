/- Reading edition
Establishes that a product lift of a determinant-one matrix commutes with relevant block
projections and commutants, admits an inverse preserving invariant subspaces, and
transports a diagonal form-preservation identity.
-/

import P.PureShimura.T.TypeAChainEmbedding

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IntVector r} {s : Finset (IntVector r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} (w : WeightStringData A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w c
theorem productLift_intertwining_props {η : Fin r → ℂ} (hEtaNe4 : ∀ i, η i ≠ 0) (m₀ : IntVector r) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (d : x.det = 1) :
    (∀ m ∈ s, selectCoordinateBlock A ϖ g m = {0} → productCoeff A ϖ s g x * mulSpec s g m = mulSpec s g m * x) ∧
    (∀ C, fiberTranslationCentralizer (mul_supported A ϖ s col (univ.image g)) C → C * productCoeff A ϖ s g x = productCoeff A ϖ s g x * C) ∧
    (∀ W : Submodule ℂ (weights5 s), (∀ X ∈ mul_supported A ϖ s col (univ.image g), HasLocalProductExpansion X W) → ∃ G', G' * productCoeff A ϖ s g x = 1 ∧ IsPlaneNorm W (productCoeff A ϖ s g x) G') ∧
    ∀ y, yᵀ * (diagonal fun k => ∏ i, η i ^ (m₀ + prefixIndicator g k) i) * x = (diagonal fun k => ∏ i, η i ^ (m₀ + prefixIndicator g k) i) →
      (productCoeff A ϖ s g y)ᵀ * (diagonal fun p : s => ∏ i, η i ^ p.1 i) * productCoeff A ϖ s g x = diagonal fun p : s => ∏ i, η i ^ p.1 i := by
  have ad : ∀ u v : IntVector r, ∏ i, η i ^ (u + v) i = (∏ i, η i ^ u i) * ∏ i, η i ^ v i := fun u v => by
    simp only [Pi.add_apply, zpow_add₀ (hEtaNe4 _), prod_mul_distrib]
  have nz : ∀ u : IntVector r, ∏ i, η i ^ u i ≠ 0 := fun u => prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hEtaNe4 i)
  revert x
  refine det_one_induction_adjacent ?_ fun a b t x hx ⟨hFirstCondition, hSecondCondition, hThirdCondition, hFourthCondition⟩ => ?_
  · rw [productCoeff_one2 w c]
    refine ⟨by simp, by simp, fun W _ => ⟨1, by simp [IsPlaneNorm]⟩, fun y e => ?_⟩
    rw [transpose_eq_one.1 ((isUnit_diagonal.2 (Pi.isUnit_iff.2 fun k => (nz _).isUnit)).mul_right_cancel
      ((mul_one _).symm.trans (e.trans (one_mul _).symm))), productCoeff_one2 w c]
    simp
  have ne : a ≠ b := by rintro rfl; simp [Adjacent] at hx
  obtain ⟨n1, hIndexSpec⟩ := elementary_mem_span_sq_zero (g := g) w hx
  rw [productCoeff_mul_transvection w c hx]
  refine ⟨fun m u e => ?_, fun C k => Commute.mul_right (hSecondCondition C k) ((Commute.one_right C).add_right (Commute.smul_right (k _ n1) t)),
    fun W k => ?_, fun y e => ?_⟩
  · rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, RepSubgroupConjAndIndex w c u e ne, ← Matrix.mul_assoc, ← hFirstCondition m u e,
      Matrix.mul_assoc, transvection, Matrix.mul_add _ 1, Matrix.mul_one, ← Matrix.mul_smul, smul_single, smul_eq_mul, mul_one]
  · obtain ⟨G', g1, g2⟩ := hThirdCondition W k
    refine ⟨_, ?_, g2.mul (one_add_smul_inverse_pair (k _ n1) hIndexSpec t)⟩
    rw [mul_assoc, ← mul_assoc G', g1, one_mul]
    simp [add_mul, mul_add, hIndexSpec]
  have k := elementary_mul_diagonal (s := s) (g := g) (a := a) (b := b) (d := fun p => ∏ i, η i ^ p.1 i)
    (d' := (∏ i, η i ^ (prefixIndicator g b - prefixIndicator g a) i) • fun p => ∏ i, η i ^ p.1 i) fun p q e => by rw [e, ad, mul_comm]; rfl
  have k' : ∏ i, η i ^ (m₀ + prefixIndicator g b) i = (∏ i, η i ^ (m₀ + prefixIndicator g a) i) * ∏ i, η i ^ (prefixIndicator g b - prefixIndicator g a) i := by
    rw [← ad, add_add_sub_cancel]
  have z := nz (prefixIndicator g b - prefixIndicator g a)
  generalize ∏ i, η i ^ (prefixIndicator g b - prefixIndicator g a) i = κ at k k' z
  have := hFourthCondition (y * transvection b a (t / κ)) (by
    have := congrArg (· * transvection a b (-t)) e
    simp only [mul_assoc, transvection_mul_transvection_same _ _ ne, add_neg_cancel, transvection_zero, mul_one] at this
    rw [transpose_mul, mul_assoc, mul_assoc, this]
    ext i j
    simp only [transvection, transpose_add, transpose_one, transpose_single, mul_add, add_mul, mul_one, one_mul, ← mul_assoc,
      single_mul_mul_single, diagonal_apply_ne _ ne.symm, Matrix.add_apply, mul_diagonal, diagonal_mul, single_apply]
    grind)
  rw [← mul_one y, ← transvection_zero b a, ← add_neg_cancel (t / κ), ← transvection_mul_transvection_same _ _ ne.symm,
    ← mul_assoc y, productCoeff_mul_transvection w c hx.symm, transpose_mul, mul_assoc _ _ᵀ, mul_assoc, ← mul_assoc _ (productCoeff A ϖ s g x), this]
  simp only [transpose_add, transpose_one, transpose_smul, elementary_transpose, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, ← mul_assoc, k, diagonal_smul]
  simp only [mul_assoc, hIndexSpec, mul_zero, smul_zero]
  match_scalars <;> field_simp <;> ring

omit w c
theorem energy : RetractionForLocalCharts := by
  intro r A ϖ s col E η μ w hη _ I' π n g ⟨⟨c, _, hc⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have hEtaNe4 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : selectCoordinateBlock A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (weight_eq_indicator_diff w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, sumOutside I' (m + (prefixIndicator g b - prefixIndicator g a)) = sumOutside I' m := fun m a b => complementSum_add.trans (add_eq_left.2 (sum_eq_zero
    fun j u => chainVec_diff_off_image j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => hc i) j v)))
  have o' : ∀ m k, sumOutside I' (m + prefixIndicator g k) = sumOutside I' m := fun m k => by simpa [chainVec_zero] using o m 0 k
  let U' : Finset s := {p | Even (sumOutside I' p.1 + π) ∧ #(selectCoordinateBlock A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (sumOutside I' p.1 + π) ∧ #(selectCoordinateBlock A ϖ g p) = 1 := by simp [U']
  have hBlockDecomposition : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (sumOutside I' m + π) ∧ selectCoordinateBlock A ϖ g m = {0}) ∧ selectCoordinateBlock A ϖ g p = {k} ∧ p.1 = m + prefixIndicator g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (singleton_block_translate w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (singleton_block_translate w c p.2 e 0).2⟩, e, by simp [chainVec_zero]⟩
  have pB : ∀ m ∈ s, Even (sumOutside I' m + π) → selectCoordinateBlock A ϖ g m = {0} → blockProjectionMatrix U' * mulSpec s g m = mulSpec s g m := fun m a b e => Matrix.ext fun p k => by
    rw [blockProjectionMatrix, diagonal_mul, mulSpec, of_apply]
    by_cases q : p.1 = m + prefixIndicator g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (standardProductBasis w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have hNonzeroSameBlock : ∀ C, fiberTranslationCentralizer (mul_supported A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → selectCoordinateBlock A ϖ g p = selectCoordinateBlock A ϖ g q := fun C k p q z =>
    selectBlock_congr fun i => (w.entries_of_commute_diagWeight (k _ (diagWeight_mem_span (w.isAlgebraicOverCoords_single (mem_image_of_mem g (mem_univ i))).2)) z).1
  have hCentralizer : fiberTranslationCentralizer (mul_supported A ϖ s col (univ.image g)) (blockProjectionMatrix U') := centralizer_of_commute_elementary w fun a b ne => (elementary_mul_diagonal fun p q e => by
    have := (shift_mem_iff2 w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, selectCoordinateBlock_shift w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (standardProductBasis w c h₀ c₀ k).1⟩
  have hSubmatrixEq : ∀ x : weights5 s, x.submatrix u u = (mulSpec s g m₀)ᵀ * x * mulSpec s g m₀ := fun x => Matrix.ext fun a b =>
    ((mul_columnMatrix_apply w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (mul_columnMatrix_apply w c h₀ c₀ _ _ a))).symm
  refine ⟨U', ⟨fun p a => mem_upper_iff2.2 ((mU p).1 a).1, hCentralizer, fun C k => mul_diagonal_eq_diagonal_mul fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    mul_diagonal_eq_diagonal_mul fun p q z => ?_, productCoeff A ϖ s g (of fun a b => .X (u a, u b)), ?_⟩
  · have a := fun j m => (w.entries_of_commute_diagWeight (k _ (diagWeight_mem_span (w.isAlgebraicOverCoords_single (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, selectBlock_congr fun i => a _ (hc i)]
    grind
  · refine (((w.scaleChain cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (blockProjectionMatrix U'))) inf_le_left fun Y a Z b => ⟨w.mulSupported_bracket_closed Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * blockProjectionMatrix U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← hCentralizer Y a, ← mul_assoc Z, show Z * blockProjectionMatrix U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (diagWeight_mem_span (w.isAlgebraicOverCoords_single (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [diagWeight_single2, blockProjectionMatrix, mU, e₀, c₀, s₀ _] at this
  · simp only [blockProjectionMatrix, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨blockIndex, m, a1, a2, a3, hMulLeftLe⟩, l, m', hMemS, hEvenAndZeroBlock, hRightThird, hRightLast⟩ := And.intro (hBlockDecomposition p z.1.1.1) (hBlockDecomposition q z.2.1)
    have st : ∀ m ∈ s, selectCoordinateBlock A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [weight_eq_indicator_diff w c a, e]
    simp only [hMulLeftLe, hRightLast, add_dotProduct, singleton_injective (a3.symm.trans ((hNonzeroSameBlock C k p q z.1.2).trans hRightThird)),
      iso _ ⟨σ, rfl⟩ m a1 m' hMemS a2.1 hEvenAndZeroBlock.1 (st m a1 a2.2) (st m' hMemS hEvenAndZeroBlock.2)]
  intro G
  have hGSubmatrix : ∀ x, G x = productCoeff A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, productCoeff, map_apply, of_apply]
    split_ifs
    · refine (map_combinedGeneratorSystem2 (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [hGSubmatrix]
  refine ⟨by rw [hSubmatrixEq, Matrix.mul_one, firstMomentMatrix w c h₀ c₀, productCoeff_one2 w c], fun x x1 hMatrixInput hProductInput hxLast => ?_⟩
  have hMulScale : ∀ m ∈ s, Even (sumOutside I' m + π) → selectCoordinateBlock A ϖ g m = {0} → x * mulSpec s g m = mulSpec s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, blockProjectionMatrix, diagonal_transpose] at t
    have := congrArg (· * mulSpec s g m₀) (hMatrixInput (mulSpec s g m * (mulSpec s g m₀)ᵀ) (centralizer_of_commute_elementary w fun a' b' ne => by
      rw [← Matrix.mul_assoc, RepSubgroupConjAndIndex w c a e ne, Matrix.mul_assoc, ← elementary_transpose, ← transpose_mul, RepSubgroupConjAndIndex w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (blockProjectionMatrix U'), pB m a b e, Matrix.mul_assoc (mulSpec s g m), blockProjectionMatrix, t] at this
    simpa only [hSubmatrixEq, Matrix.mul_assoc, firstMomentMatrix w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine hxLast _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← firstMomentMatrix w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := mulSpec s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, hMulScale _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (sumOutside I' p.1 + π) ∧ selectCoordinateBlock A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (sumOutside I' p.1 + π) ∧ #(selectCoordinateBlock A ϖ g p) = 1} := fun z => ⟨⟨_, (standardProductBasis w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (standardProductBasis w c z.2.1.2 z.2.2.2 z.1).2⟩
    have hSumEqIff : ∀ (a b : M) k l, a.1.1 + prefixIndicator g k = b.1.1 + prefixIndicator g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((standardProductBasis w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (standardProductBasis w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have hColumnEqOne : ∀ p q : s, ¬ (Even (sumOutside I' q.1 + π) ∧ #(selectCoordinateBlock A ϖ g q) = 1) → x p q = (1 : weights5 s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [blockProjectionMatrix, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (hColumnEqOne p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (sumOutside I' p.1 + π) ∧ #(selectCoordinateBlock A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (hColumnEqOne _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (hSumEqIff _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, hMulLeftLe⟩ := hBlockDecomposition _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext hMulLeftLe.symm)⟩⟩)] at hProductInput
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (hMulScale _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (mul_columnMatrix_apply w c b.2.1.2 b.2.2.2 x _ b.1)))).trans hProductInput
    simp [mul_apply, mulSpec, e, hSumEqIff, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, hpThird, hpLast⟩ := productLift_intertwining_props w c hEtaNe4 m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, hpThird, fun y e => hpLast _ ?_⟩
  · rw [blockProjectionMatrix, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, hMulLeftLe⟩ := hBlockDecomposition q a
      rw [show q = ⟨_, (standardProductBasis w c a1 a2.2 k).1⟩ from Subtype.ext hMulLeftLe, ← mul_columnMatrix_apply w c a1 a2.2 x, ← mul_columnMatrix_apply w c a1 a2.2 (productCoeff A ϖ s g _),
        p1 m a1 a2.2, hMulScale m a1 a2.1 a2.2]
    · simp
  have hB : (mulSpec s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + prefixIndicator g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      mulSpec s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, mulSpec, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, hSubmatrixEq yᵀ, Matrix.mul_assoc _ (mulSpec s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (mulSpec s g m₀),
    ← hMulScale _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    firstMomentMatrix w c h₀ c₀, Matrix.one_mul]

end PureShimura2.LieFrameReduction
