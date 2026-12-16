/- Reading edition
Verifies evaluation of encoded monic polynomials and preservation of coefficient size
under injective renaming, then combines certificate and field estimates to derive bounded
atlases.
-/

module

public import P.Vojta.E.EffectiveAtlasAndHeightStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2

open MvPolynomial ArithmeticCore.V.Vojta

private theorem bounded_mono2 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem alg_of_size_mono3 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, bounded_mono2 hb hg, h0⟩

private theorem quot_of_size_mono2 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : QuotOfSize2 g w x) (hg : g ≤ g') : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := h
  exact ⟨a, b, bounded_mono2 ha hg, bounded_mono2 hb hg, h0, h1⟩

private theorem alg_of_size_one_coord {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    AlgOfSize2 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

private theorem is_algebraic_adjoin_of_alg_of_size4 {τ K : Type} [Field K] [CharZero K] {e : ℕ} {y : τ → K}
    {x : K} (hy : AlgebraicIndependent ℚ y) (h : AlgOfSize2 e y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  by_contra hx
  have hind : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    (hy.option_iff_transcendental x).mpr hx
  have hAlgIndep : AlgebraicIndependent ℤ fun o : Option τ => o.elim x y :=
    hind.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int
  obtain ⟨H, hH, -, h0⟩ := h
  exact hH (hAlgIndep (h0.trans (map_zero _).symm))

private theorem eval₂_mem {σ K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (v : σ → K) (hWitness : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (hWitness i)

private theorem val_cons {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ) (p : SignedPolynomialCode) :
    SignedPolynomialCode.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + SignedPolynomialCode.val x p := by
  simp [SignedPolynomialCode.val]

private theorem val_append {R : Type} [CommRing R] (x : ℕ → R) (p q : SignedPolynomialCode) :
    SignedPolynomialCode.val x (p ++ q) = SignedPolynomialCode.val x p + SignedPolynomialCode.val x q := by
  simp [SignedPolynomialCode.val]

private theorem val_flat_map {R α : Type} [CommRing R] (x : ℕ → R) (l : List α) (f : α → SignedPolynomialCode) :
    SignedPolynomialCode.val x (l.flatMap f) = (l.map fun a => SignedPolynomialCode.val x (f a)).sum := by
  induction l with
  | nil => simp [SignedPolynomialCode.val]
  | cons a l ih => rw [List.flatMap_cons, val_append, ih, List.map_cons, List.sum_cons]

private theorem valShift {R : Type} [CommRing R] (x : ℕ → R) (N k : ℕ) (p : SignedPolynomialCode)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    SignedPolynomialCode.val x (p.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      SignedPolynomialCode.val x p * x N ^ k := by
  induction p with
  | nil => simp [SignedPolynomialCode.val]
  | cons m p ih =>
    rw [List.map_cons, val_cons, val_cons, ih fun m' hm' => hp m' (List.mem_cons_of_mem _ hm'),
      add_mul]
    have hf : m.2.filter (· < N) = m.2 :=
      List.filter_eq_self.2 fun i hi => by simpa using hp m (List.mem_cons_self ..) i hi
    simp only [hf, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    ring

private theorem val_monic_polynomial {R : Type} [CommRing R] (x : ℕ → R) (N : ℕ) (w : List SignedPolynomialCode)
    (hw : ∀ p ∈ w, ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    SignedPolynomialCode.val x (SignedPolynomialCode.monicPolynomial N w) =
      x N ^ w.length + (w.zipIdx.map fun c => SignedPolynomialCode.val x c.1 * x N ^ c.2).sum := by
  rw [SignedPolynomialCode.monicPolynomial, val_cons, val_flat_map]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, List.map_replicate, List.prod_replicate]
  congr 2
  refine List.map_congr_left fun c hc => ?_
  exact valShift x N c.2 c.1 (hw c.1 (List.fst_mem_of_mem_zipIdx hc))

private theorem sum_zip_idx_map_range {M : Type} [AddCommMonoid M] (r : ℕ → SignedPolynomialCode) (F : SignedPolynomialCode → ℕ → M)
    (d : ℕ) : ((((List.range d).map r).zipIdx).map fun c => F c.1 c.2).sum =
      ∑ k ∈ Finset.range d, F (r k) k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

private theorem sum_nat_abs_coeff_rename_injective {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) :
    ∑ m ∈ (rename f p).support, ((rename f p).coeff m).natAbs =
      ∑ m ∈ p.support, (p.coeff m).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem iterate_le_iterate_of_le11 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have hIterGe2 : ∀ m c, c ≤ G^[m] c := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [Function.iterate_succ_apply']
      exact (ih c).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 _) |>.trans' (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hIterGe2 k b)

theorem bounded_atlas_reduction_holds : BoundedAtlasReduction := by
  intro dual hAddLaws h G G' hL hsize hS hmonic hInj hConstruction g K ι _ _ _ a n Y w hcard hY hw htop
  classical
  obtain ⟨hG, hGG'⟩ := hL
  let c : Empty → K := fun k => k.elim
  let e : Fin (a + n) ≃ Fin a ⊕ Fin n := finSumFinEquiv.symm
  let T : Fin (a + n) → K := Y ∘ e
  have hT : AlgebraicIndependent ℚ T := hY.comp e e.injective
  have hTY : Set.range T = Set.range Y := e.surjective.range_comp Y
  let w' : (Fin a ⊕ Fin n) ⊕ ι → K := Sum.elim Y w
  have hmem : ∀ z : K, z ∈ gen w' := fun z => by
    change z ∈ gen (Sum.elim Y w)
    rw [htop]
    exact IntermediateField.mem_top
  have hAlgSize10 : ∀ l, AlgOfSize2 g Y (w' l) := by
    rintro (j | l)
    · exact alg_of_size_mono3 (alg_of_size_one_coord Y j) (by rcases j with j | j <;> (have := j.pos; omega))
    · exact hw l
  have halg : ∀ z : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) z := by
    intro z
    have hz := hmem z
    rw [hTY]
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact is_algebraic_adjoin_of_alg_of_size4 hY (hAlgSize10 l)
    | algebraMap q =>
      exact isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range Y))
        (⟨algebraMap ℚ K q, Subalgebra.algebraMap_mem _ q⟩ : Algebra.adjoin ℚ (Set.range Y))
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact IsAlgebraic.inv_iff.mpr hx
    | mul x y _ _ hx hy => exact hx.mul hy
  have hTransBasis9 : IsTranscendenceBasis ℚ T := by
    rw [hT.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨halg⟩
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 hTransBasis9
  obtain ⟨D, hDualFirst, hDualSecond⟩ := dual K (gen c) (a + n) T hbasis
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w').toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro z _
    have h1 : IntermediateField.adjoin ℚ (Set.range w') ≤
        (IntermediateField.adjoin (gen c) (Set.range w')).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w'))
    exact h1 (hmem z)
  let instData : ArithmeticCore.V.DerivationFrame :=
    { K := K
      κ := gen c
      finiteSet := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := a + n
      T := T
      basis := hbasis
      D := D
      vertical := hDualFirst
      dual := hDualSecond }
  have hValid : Field.Sized2 (3 * g + 1) instData Y c w' := by
    refine ⟨hY, rfl, ?_, ?_, fun k => k.elim, fun l => alg_of_size_mono3 (hAlgSize10 l) (by omega),
      fun i => alg_of_size_mono3 (alg_of_size_one_coord Y (e i)) (by omega)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w')) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact htop
    · change Fintype.card (Fin a ⊕ Fin n) + Fintype.card Empty +
        Fintype.card ((Fin a ⊕ Fin n) ⊕ ι) + (a + n) ≤ 3 * g + 1
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, hComparison, hFrame, hWAux, hRoot, -, -, hrep⟩ := hmonic (3 * g + 1) instData _ _ _ Y c w' hValid
  let x : ℕ → K := fun k => if hk : k < a + n then T ⟨k, hk⟩ else if k = a + n then ϑ else 0
  have hxEqT : ∀ i : Fin (a + n), x i = T i := fun i => by simp [x, i.isLt]
  have hxLast : x (a + n) = ϑ := by simp [x]
  let φ : Empty ⊕ Fin (a + n) → ℕ := Sum.elim (fun k => k.elim) fun i => (i : ℕ)
  have hφ : Function.Injective φ := by
    rintro (k | i) (k' | i') hii
    · exact k.elim
    · exact k.elim
    · exact k'.elim
    · exact congrArg Sum.inr (Fin.ext hii)
  have hxφ : x ∘ φ = Sum.elim c T := by
    funext k
    rcases k with k | i
    · exact k.elim
    · exact hxEqT i
  have hRenameCoeff := fun k => (hAddLaws [] []).2.2.2.2.2.2 (rename φ (W.coeff k))
  choose r hr using hRenameCoeff
  let procList : List SignedPolynomialCode := (List.range W.natDegree).map r
  have hIdxLt : ∀ p ∈ procList, ∀ m ∈ p, ∀ i ∈ m.2, i < a + n := by
    intro p hp m hm i hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    have hsupp := (hr k).2.2 m hm
    have hWitness : i ∈ (rename φ (W.coeff k)).vars := by
      rw [mem_vars_iff_mem_support]
      exact ⟨_, hsupp, by rw [Multiset.toFinsupp_support]; simpa using hi⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename φ _ hWitness)
    rcases v with v | v
    · exact v.elim
    · exact v.isLt
  have hValEq : ∀ k, SignedPolynomialCode.val x (r k) = evaluationHom2 c T (W.coeff k) := by
    intro k
    rw [(hAddLaws (r k) []).2.2.2.2.2.1 K x, (hr k).1, aeval_rename, hxφ]
    rfl
  have hW : (SignedPolynomialCode.monicPolynomial (a + n) procList).val x = 0 := by
    rw [val_monic_polynomial x (a + n) procList hIdxLt, sum_zip_idx_map_range r (fun p k => SignedPolynomialCode.val x p * x (a + n) ^ k)]
    simp only [procList, List.length_map, List.length_range, hValEq, hxLast]
    have h1 : evalCoeffPoly c T ϑ W = 0 := hRoot
    rw [evalCoeffPoly, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hWAux.coeff_natDegree,
      map_one, one_mul] at h1
    rw [← h1, add_comm]
  have hind : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i := by
    have : (fun i : Fin (a + n) => x i) = T := funext hxEqT
    rw [this]
    exact hT
  let L : IntermediateField ℚ K := gen fun i : Fin (a + n + 1) => x i
  have hTMemL : ∀ i, T i ∈ L := fun i => by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.castSucc i, rfl⟩
    simpa [hxEqT] using h1
  have hThetaMemL : ϑ ∈ L := by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.last _, rfl⟩
    simpa [hxLast] using h1
  have hSumElimMem3 : ∀ k, Sum.elim c T k ∈ L := by
    rintro (k | i)
    · exact k.elim
    · exact hTMemL i
  have hEvalMemL : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin (a + n)) ℤ), evalCoeffPoly c T ϑ p ∈ L := by
    intro p
    rw [evalCoeffPoly, Polynomial.eval₂_eq_sum_range]
    exact sum_mem fun k _ => mul_mem (eval₂_mem L _ hSumElimMem3 _) (pow_mem hThetaMemL _)
  have hgen : (gen fun i : Fin (a + n + 1) => x i) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem z)
    rintro _ ⟨j | l, rfl⟩
    · change Y j ∈ L
      have := hTMemL (e.symm j)
      simpa [T] using this
    · obtain ⟨q, p, -, -, hqSpec, hpSpec⟩ := hrep (3 * g + 1) le_rfl (w l)
        (alg_of_size_mono3 (hw l) (by omega))
      have hwl : w l = evalCoeffPoly c T ϑ p / evaluationHom2 c T q :=
        eq_div_of_mul_eq hqSpec (by rw [mul_comm]; exact hpSpec)
      change w l ∈ L
      rw [hwl]
      exact div_mem (hEvalMemL p) (eval₂_mem L _ hSumElimMem3 q)
  have hDegLe : W.natDegree ≤ G (3 * g + 1) := hFrame.1
  have hEncodeBound : Encodable.encode (a, n, procList) ≤ G (g + G (3 * g + 1)) := by
    refine hInj _ a n procList ?_ ?_
    · simp only [procList, List.length_map, List.length_range]
      omega
    · intro p hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
      refine ⟨?_, fun m hm => ⟨?_, fun i hi => ?_⟩⟩
      · rw [(hr k).2.1, sum_nat_abs_coeff_rename_injective φ hφ]
        exact (hFrame.2 k).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · have hsupp := (hr k).2.2 m hm
        have h1 := le_totalDegree hsupp
        have h2 := (totalDegree_rename_le φ (W.coeff k)).trans (hFrame.2 k).1
        have h3 : (Multiset.toFinsupp (m.2 : Multiset ℕ)).sum (fun _ e => e) = m.2.length := by
          exact (Multiset.toFinsupp_sum_eq _).trans (by simp)
        omega
      · have := hIdxLt _ hp m hm i hi
        omega
  set i₀ := Encodable.encode (a, n, procList) with hi₀
  have hFindLe2 : Nat.find (h i₀) ≤ G i₀ := by
    refine le_trans ?_ (hsize i₀)
    exact Finset.single_le_sum (f := fun i => Nat.find (h i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_self i₀))
  have hspec : checkEncodedCertificate i₀ (Nat.find (h i₀)) = true := Nat.find_spec (h i₀)
  generalize Nat.find (h i₀) = cn at hspec hFindLe2
  simp only [checkEncodedCertificate, hi₀, Encodable.encodek, Option.all_some] at hspec
  obtain ⟨cl, hDecodeEq, hAnyTrue⟩ := (Option.any_eq_true _ _).1 hspec
  have hEncodeEq : Encodable.encode cl = cn := Encodable.mem_decode₂.1 (Option.mem_def.2 hDecodeEq)
  have key := hConstruction a n procList cl hAnyTrue K x hind hW hgen
  have hxa : (fun i : Fin a => x i) = Y ∘ Sum.inl := by
    funext i
    have h1 : ((i : ℕ)) < a + n := by omega
    have h2 : (⟨i, h1⟩ : Fin (a + n)) = Fin.castAdd n i := rfl
    simp only [x, h1, dite_true, T, Function.comp_apply, e, h2, finSumFinEquiv_symm_apply_castAdd]
  rw [hxa] at key
  obtain ⟨J, hJProp, A, hcomp, hA⟩ := key
  have hIterGe2 : ∀ m b, b ≤ G^[m] b := fun m b => by
    simpa using iterate_le_iterate_of_le11 hG (Nat.zero_le m) b
  have hGrowthLin : ∀ b, 3 * b + 1 ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    exact (h2.trans h1).trans (hG.2 b)
  set g₂ := g + G (3 * g + 1) with hg₂
  have hGTwoIterate : g₂ ≤ G^[3] g := by
    have h1 : G (3 * g + 1) ≤ G (G g) := hG.1 (hGrowthLin g)
    have h2 : g ≤ G (G g) := hIterGe2 2 g
    have h3 := hGrowthLin (G (G g))
    change g + G (3 * g + 1) ≤ G (G (G g))
    omega
  set B := G (G (G g₂)) with hB
  have hLeGB : ∀ z, z ≤ G B → z ≤ G' g := by
    intro z hz
    have h1 : G B ≤ G^[4] (G^[3] g) := (hG.1.iterate 4) hGTwoIterate
    have h2 : G^[4] (G^[3] g) ≤ G^[99] g := by
      rw [← Function.iterate_add_apply]
      exact iterate_le_iterate_of_le11 hG (by norm_num) g
    exact hz.trans (h1.trans (h2.trans (hGG' g)))
  have hGEncodeLe : G (Encodable.encode cl) ≤ B := by
    rw [hEncodeEq]
    exact hG.1 (hFindLe2.trans (hG.1 hEncodeBound))
  have hLeB : ∀ z, z ≤ B → z ≤ G' g := fun z hz => hLeGB z (hz.trans (hIterGe2 1 B))
  have hGLinearLeB : G (3 * g + 1) ≤ B := by
    have h1 : G (3 * g + 1) ≤ g₂ := by omega
    exact h1.trans (hIterGe2 3 g₂)
  let E : IndependentParameterField := ⟨K, Fin a ⊕ Fin n, Y, hY⟩
  have hxB : ∀ i : Fin (a + n + 1), AlgOfSize2 B Y (x i) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [Fin.val_castSucc, hxEqT]
      exact alg_of_size_mono3 (alg_of_size_one_coord Y (e i)) (by have := hGrowthLin (3 * g + 1); omega)
    · rw [Fin.val_last, hxLast]
      exact alg_of_size_mono3 hComparison hGLinearLeB
  refine ⟨J, hJProp.trans (hLeB _ hGEncodeLe), A, hcomp, fun j => ⟨hLeB _ ((hA j).1.trans hGEncodeLe),
    fun i => ?_, fun i => bounded_mono2 ((hA j).2.2.1 i) (hLeB _ hGEncodeLe),
    bounded_mono2 (hA j).2.2.2 (hLeB _ hGEncodeLe)⟩⟩
  have hq : QuotOfSize2 B (fun i : Fin (a + n + 1) => x i) ((A j).x i) :=
    quot_of_size_mono2 ((hA j).2.1 i) hGEncodeLe
  exact alg_of_size_mono3 ((hS.2.1 E B (Fin (a + n + 1))).1 (fun i => x i) _ hxB hq) (hLeGB _ le_rfl)

end ArithmeticCore.V.SchemeSetting2
