/- Reading edition
Shows that the certificate search always succeeds. Encoded integer polynomials are
factored into monic irreducible pieces, each piece gets a root field with an algebraically
independent base, and factor certificates are assembled.
-/

module

public import P.Vojta.V.ValuationCoverAtlasCertificate

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2

open MvPolynomial Encodable ArithmeticCore.V.Vojta

private abbrev polyVal (p : SignedPolynomialCode) : MvPolynomial ℕ ℤ := p.val X

section Laws

variable (hL : SignedPolynomialCorrectness)
include hL

private lemma polyVal_append (p q : SignedPolynomialCode) : polyVal (p ++ q) = polyVal p + polyVal q :=
  (hL p q).1

private lemma polyVal_sub (p q : SignedPolynomialCode) : polyVal (p.sub2 q) = polyVal p - polyVal q :=
  (hL p q).2.1

private lemma polyVal_mul (p q : SignedPolynomialCode) : polyVal (p.mul q) = polyVal p * polyVal q :=
  (hL p q).2.2.1

private lemma is_zero_iff_polynomial_eq_zero (p : SignedPolynomialCode) : p.isZero2 = true ↔ polyVal p = 0 :=
  (hL p p).2.2.2.2.1

end Laws

section Preliminaries9

private abbrev evalAtNextVariable (N : ℕ) : Polynomial (MvPolynomial (Fin N) ℤ) →+* MvPolynomial ℕ ℤ :=
  Polynomial.eval₂RingHom (rename (Fin.val : Fin N → ℕ)).toRingHom (X N)

private def truncatedCoeffPoly (N : ℕ) (c : SignedPolynomialCode) : MvPolynomial (Fin N) ℤ :=
  (c.map fun m => (if m.1 then -1 else 1) *
    ((m.2.filter (· < N)).map fun i => if h : i < N then X ⟨i, h⟩ else 1).prod).sum

private lemma polyVal_filter_replicate (N k : ℕ) (c : SignedPolynomialCode) :
    polyVal (c.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      rename (Fin.val : Fin N → ℕ) (truncatedCoeffPoly N c) * X N ^ k := by
  simp only [polyVal, SignedPolynomialCode.val, truncatedCoeffPoly, map_list_sum, List.map_map, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  have hProd22 : rename (Fin.val : Fin N → ℕ) (((m.2.filter (· < N)).map
      fun i => if h : i < N then (X ⟨i, h⟩ : MvPolynomial (Fin N) ℤ) else 1).prod) =
      ((m.2.filter (· < N)).map X).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have : i < N := by simpa using (List.mem_filter.1 hi).2
    simp [this]
  simp only [Function.comp_apply, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate, map_mul, hProd22]
  split_ifs <;> simp

private lemma polyVal_flatMap (hL : SignedPolynomialCorrectness) {α : Type} (l : List α) (g : α → SignedPolynomialCode) :
    polyVal (l.flatMap g) = (l.map fun x => polyVal (g x)).sum := by
  induction l with
  | nil => simp [SignedPolynomialCode.val]
  | cons x l ih => rw [List.flatMap_cons, polyVal_append hL, ih, List.map_cons, List.sum_cons]

private lemma degree_list_sum_lt {R : Type} [CommRing R] (l : List (Polynomial R)) (n : ℕ)
    (h : ∀ p ∈ l, p.degree < n) : l.sum.degree < n := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.sum_cons]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq)))

private lemma exists_monic_lift (hL : SignedPolynomialCorrectness) (N : ℕ) (w : List SignedPolynomialCode) :
    ∃ W : Polynomial (MvPolynomial (Fin N) ℤ),
      W.Monic ∧ evalAtNextVariable N W = polyVal (SignedPolynomialCode.monicPolynomial N w) := by
  refine ⟨Polynomial.X ^ w.length + (w.zipIdx.map fun c =>
    Polynomial.C (truncatedCoeffPoly N c.1) * Polynomial.X ^ c.2).sum, ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add (degree_list_sum_lt _ _ fun p hp => ?_)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    have hk : c.2 < w.length := by
      have := List.mem_zipIdx hc
      omega
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast hk)
  · rw [SignedPolynomialCode.monicPolynomial, show ∀ (x : Bool × List ℕ) (l : SignedPolynomialCode), x :: l = [x] ++ l from fun _ _ => rfl,
      polyVal_append hL, polyVal_flatMap hL]
    simp only [evalAtNextVariable, map_add, map_pow, map_list_sum, List.map_map, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
    congr 1
    · simp [SignedPolynomialCode.val, List.prod_replicate]
    · congr 1
      refine List.map_congr_left fun c _ => ?_
      rw [polyVal_filter_replicate]
      simp

private lemma exists_monic_irreducible_factorization (N : ℕ) (W : Polynomial (MvPolynomial (Fin N) ℤ))
    (hW : W.Monic) : ∃ factors4 : List (Polynomial (MvPolynomial (Fin N) ℤ)), factors4.prod = W ∧
      ∀ V ∈ factors4, V.Monic ∧ Irreducible (V.map (algebraMap (MvPolynomial (Fin N) ℤ)
        (FractionRing (MvPolynomial (Fin N) ℤ)))) := by
  classical
  induction h : W.natDegree using Nat.strong_induction_on generalizing W with
  | _ d ih =>
  by_cases hd : W.natDegree = 0
  · exact ⟨[], by simp [hW.natDegree_eq_zero.1 hd], by simp⟩
  set F := FractionRing (MvPolynomial (Fin N) ℤ)
  have hDegMap : (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)).natDegree = W.natDegree :=
    hW.natDegree_map _
  have hNotUnit : ¬ IsUnit (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)) := by
    intro hu
    exact hd (by rw [← hDegMap]; exact Polynomial.natDegree_eq_zero_of_isUnit hu)
  obtain ⟨g, hg, hgDvd⟩ := WfDvdMonoid.exists_irreducible_factor hNotUnit
    ((hW.map _).ne_zero)
  have : Fact (Irreducible g) := ⟨hg⟩
  set ϑ := AdjoinRoot.root g
  have hAevalZero : Polynomial.aeval ϑ W = 0 := by
    obtain ⟨q, hq⟩ := hgDvd
    have : Polynomial.aeval ϑ (W.map (algebraMap (MvPolynomial (Fin N) ℤ) F)) = 0 := by
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rwa [Polynomial.aeval_map_algebraMap] at this
  have hint : IsIntegral (MvPolynomial (Fin N) ℤ) ϑ := ⟨W, hW, hAevalZero⟩
  set m := minpoly (MvPolynomial (Fin N) ℤ) ϑ
  have hm : m.Monic := minpoly.monic hint
  have : Module.IsTorsionFree (MvPolynomial (Fin N) ℤ) (AdjoinRoot g) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,
      IsScalarTower.algebraMap_eq (MvPolynomial (Fin N) ℤ) F (AdjoinRoot g)]
    exact (algebraMap F (AdjoinRoot g)).injective.comp (IsFractionRing.injective _ F)
  obtain ⟨V, hV⟩ := minpoly.isIntegrallyClosed_dvd hint hAevalZero
  have hVMonic : V.Monic := by
    rw [hV] at hW
    exact hm.of_mul_monic_left hW
  have hVDegLt : V.natDegree < d := by
    have h1 : W.natDegree = m.natDegree + V.natDegree := by
      rw [hV]; exact hm.natDegree_mul hVMonic
    have h2 : 0 < m.natDegree := minpoly.natDegree_pos hint
    omega
  obtain ⟨factors4, hWs, hHtBound⟩ := ih _ hVDegLt V hVMonic rfl
  refine ⟨m :: factors4, by rw [List.prod_cons, hWs, hV], ?_⟩
  intro V' hV'
  rcases List.mem_cons.1 hV' with rfl | hV'
  · refine ⟨hm, ?_⟩
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' F hint]
    exact minpoly.irreducible (IsIntegral.tower_top hint)
  · exact hHtBound V' hV'


section RootField

attribute [local instance 2000] Ring.toIntAlgebra

variable {N : ℕ} (W : Polynomial (MvPolynomial (Fin N) ℤ))

private abbrev RootField : Type := AdjoinRoot (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ))))

variable [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ)))))]

private def rootPoint (t : ℕ) : RootField W :=
  if h : t < N then algebraMap (MvPolynomial (Fin N) ℤ) (RootField W) (X ⟨t, h⟩)
  else if t = N then AdjoinRoot.root _ else 0

private lemma rootPoint_of_lt {t : ℕ} (h : t < N) :
    rootPoint W t = algebraMap (MvPolynomial (Fin N) ℤ) (RootField W) (X ⟨t, h⟩) := by
  simp [rootPoint, h]

private lemma algebraMap_rootField_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin N) ℤ) (RootField W)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin N) ℤ)
    (FractionRing (MvPolynomial (Fin N) ℤ)) (RootField W)]
  exact (algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)) (RootField W)).injective.comp
    (IsFractionRing.injective _ _)

private lemma rootField_charZero : CharZero (RootField W) :=
  charZero_of_injective_algebraMap (algebraMap_rootField_injective W)

private lemma aeval_rootPoint_lift (Q : Polynomial (MvPolynomial (Fin N) ℤ)) :
    aeval (rootPoint W) (evalAtNextVariable N Q) = Polynomial.aeval (AdjoinRoot.root _ : RootField W) Q := by
  have hC : (aeval (rootPoint W)).toRingHom.comp (rename (Fin.val : Fin N → ℕ)).toRingHom =
      algebraMap (MvPolynomial (Fin N) ℤ) (RootField W) := by
    refine MvPolynomial.ringHom_ext (fun z => by simp) (fun i => ?_)
    simp [rootPoint, i.2]
  have h := congrArg (fun φ : Polynomial (MvPolynomial (Fin N) ℤ) →+* RootField W => φ Q)
    (Polynomial.ringHom_ext (f := (aeval (rootPoint W)).toRingHom.comp (evalAtNextVariable N))
      (g := (Polynomial.aeval (AdjoinRoot.root _ : RootField W)).toRingHom)
      (fun r => by
        have := congrArg (fun φ => φ r) hC
        simpa [evalAtNextVariable] using this)
      (by simp [evalAtNextVariable, rootPoint]))
  simpa using h

private lemma rename_mem_supported (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

omit [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin N) ℤ)
  (FractionRing (MvPolynomial (Fin N) ℤ)))))] in
private lemma liftPoly_mem_supported (Q : Polynomial (MvPolynomial (Fin N) ℤ)) :
    evalAtNextVariable N Q ∈ supported ℤ (Set.Iio (N + 1)) := by
  have hsub : supported ℤ (Set.Iio N) ≤ supported ℤ (Set.Iio (N + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ N))
  induction Q using Polynomial.induction_on with
  | C b => simpa [evalAtNextVariable] using hsub (rename_mem_supported b)
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | monomial k b _ =>
    simp only [evalAtNextVariable, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    exact Subalgebra.mul_mem _ (hsub (rename_mem_supported b))
      (Subalgebra.pow_mem _ (X_mem_supported.2 (by simp)) _)

private lemma exists_liftPoly_eq (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ (Set.Iio (N + 1))) :
    ∃ Q, evalAtNextVariable N Q = f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    rcases Nat.lt_or_ge t N with hLt33 | hLt33
    · exact ⟨Polynomial.C (X ⟨t, hLt33⟩), by simp [evalAtNextVariable]⟩
    · have : t = N := by simp only [Set.mem_Iio] at ht; omega
      exact ⟨Polynomial.X, by simp [evalAtNextVariable, this]⟩
  | algebraMap z => exact ⟨Polynomial.C (C z), by simp [evalAtNextVariable]⟩
  | add x y _ _ hx hy =>
    obtain ⟨xPre, rfl⟩ := hx
    obtain ⟨yPre, rfl⟩ := hy
    exact ⟨xPre + yPre, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨xPre, rfl⟩ := hx
    obtain ⟨yPre, rfl⟩ := hy
    exact ⟨xPre * yPre, map_mul _ _ _⟩

private lemma liftMonic_dvd_of_aeval_eq_zero (hW : W.Monic) (f : MvPolynomial ℕ ℤ)
    (hf : f ∈ supported ℤ (Set.Iio (N + 1))) (h0 : aeval (rootPoint W) f = 0) :
    evalAtNextVariable N W ∣ f := by
  obtain ⟨Q, rfl⟩ := exists_liftPoly_eq f hf
  rw [aeval_rootPoint_lift,
    ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)),
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h0
  refine map_dvd _ ?_
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hW]
  have hinj : Function.Injective (Polynomial.map (algebraMap (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)))) :=
    Polynomial.map_injective _ (IsFractionRing.injective _ _)
  refine hinj ?_
  rw [Polynomial.map_modByMonic _ hW, Polynomial.map_zero]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd (hW.map _)).2 h0

private lemma exists_supported_fraction_of_root_field (κ : RootField W) :
    ∃ D p : MvPolynomial ℕ ℤ, D ∈ supported ℤ (Set.Iio N) ∧ p ∈ supported ℤ (Set.Iio (N + 1)) ∧
      aeval (rootPoint W) D ≠ 0 ∧ aeval (rootPoint W) D * κ = aeval (rootPoint W) p := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective κ
  obtain ⟨b, hb, hIntNorm⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) P
  refine ⟨rename Fin.val b, evalAtNextVariable N Q, ?_, ?_, ?_, ?_⟩
  · exact rename_mem_supported b
  · exact liftPoly_mem_supported Q
  · have : aeval (rootPoint W) (rename (Fin.val : Fin N → ℕ) b) =
        algebraMap (MvPolynomial (Fin N) ℤ) (RootField W) b := by
      have := aeval_rootPoint_lift W (Polynomial.C b)
      simpa [evalAtNextVariable] using this
    rw [this]
    exact fun h => nonZeroDivisors.ne_zero hb
      ((map_eq_zero_iff _ (algebraMap_rootField_injective W)).1 h)
  · have h1 : aeval (rootPoint W) (rename (Fin.val : Fin N → ℕ) b) =
        algebraMap (MvPolynomial (Fin N) ℤ) (RootField W) b := by
      have := aeval_rootPoint_lift W (Polynomial.C b)
      simpa [evalAtNextVariable] using this
    rw [h1, aeval_rootPoint_lift,
      ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin N) ℤ)), hIntNorm,
      AdjoinRoot.aeval_eq, Algebra.smul_def, map_mul]
    rfl

end RootField

section CycleSection

variable {a n : ℕ} (W : Polynomial (MvPolynomial (Fin (a + n)) ℤ))
  [Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
    (FractionRing (MvPolynomial (Fin (a + n)) ℤ)))))]

attribute [local instance] rootField_charZero
attribute [local instance 2000] Ring.toIntAlgebra

private def splitRootCoordinates : Fin a ⊕ Fin n → RootField W := fun i =>
  rootPoint W (Sum.elim (fun i : Fin a => (i : ℕ)) (fun j : Fin n => a + j) i)

private lemma basePoint_eq_comp : splitRootCoordinates W =
    algebraMap (MvPolynomial (Fin (a + n)) ℤ) (RootField W) ∘ X ∘ finSumFinEquiv := by
  funext i
  rcases i with i | j
  · change rootPoint W i = _
    rw [rootPoint_of_lt W (by omega)]
    rfl
  · change rootPoint W (a + j) = _
    rw [rootPoint_of_lt W (by omega)]
    rfl

private lemma basePoint_algebraicIndependent : AlgebraicIndependent ℚ (splitRootCoordinates W) := by
  have : IsScalarTower ℤ ℚ (RootField W) := IsScalarTower.of_algebraMap_eq fun z => by simp
  have hAlgIndep : AlgebraicIndependent ℤ (splitRootCoordinates W) := by
    rw [basePoint_eq_comp]
    exact ((MvPolynomial.algebraicIndependent_X (R := ℤ) (σ := Fin (a + n))).map'
      (f := IsScalarTower.toAlgHom ℤ (MvPolynomial (Fin (a + n)) ℤ) (RootField W))
      (algebraMap_rootField_injective W)).comp _ finSumFinEquiv.injective
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic (R := ℤ) (S := ℚ) (nonZeroDivisors ℤ)
  exact hAlgIndep.extendScalars ℚ

private lemma aeval_mem_adjoin_root_base (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ (Set.Iio (a + n + 1))) :
    aeval (rootPoint W) f ∈ gen fun o : Option (Fin a ⊕ Fin n) =>
      o.elim (AdjoinRoot.root _ : RootField W) (splitRootCoordinates W) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    refine IntermediateField.subset_adjoin _ _ ?_
    rcases Nat.lt_or_ge t (a + n) with hLt33 | hLt33
    · rcases Nat.lt_or_ge t a with hta | hta
      · exact ⟨some (Sum.inl ⟨t, hta⟩), by simp [splitRootCoordinates]⟩
      · refine ⟨some (Sum.inr ⟨t - a, by omega⟩), ?_⟩
        simp only [Option.elim_some, splitRootCoordinates, Sum.elim_inr, aeval_X]
        congr 1
        omega
    · have : t = a + n := by simp only [Set.mem_Iio] at ht; omega
      exact ⟨none, by simp [this, rootPoint]⟩
  | algebraMap z => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma adjoin_root_base_eq_top : (gen fun o : Option (Fin a ⊕ Fin n) =>
    o.elim (AdjoinRoot.root _ : RootField W) (splitRootCoordinates W)) = ⊤ := by
  refine eq_top_iff.2 fun κ _ => ?_
  obtain ⟨D, p, hD, hp, hD0, hDSpec⟩ := exists_supported_fraction_of_root_field W κ
  have hD' : D ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hD
  have : κ = aeval (rootPoint W) p / aeval (rootPoint W) D := by
    rw [eq_div_iff hD0, mul_comm]
    exact hDSpec
  rw [this]
  exact div_mem (aeval_mem_adjoin_root_base W p hp) (aeval_mem_adjoin_root_base W D hD')

private lemma root_isAlgebraic_over_base (hW : W.Monic) :
    IsAlgebraic (gen (splitRootCoordinates W)) (AdjoinRoot.root _ : RootField W) := by
  have hmem : ∀ r : MvPolynomial (Fin (a + n)) ℤ,
      algebraMap _ (RootField W) r ∈ gen (splitRootCoordinates W) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C z =>
      have : algebraMap (MvPolynomial (Fin (a + n)) ℤ) (RootField W) (C z) = (z : RootField W) := by
        simp
      rw [this]
      exact intCast_mem _ z
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨finSumFinEquiv.symm i, ?_⟩)
      rw [basePoint_eq_comp]
      simp
  let φ := (algebraMap (MvPolynomial (Fin (a + n)) ℤ) (RootField W)).codRestrict
    (gen (splitRootCoordinates W)) hmem
  refine ⟨W.map φ, (hW.map φ).ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap (gen (splitRootCoordinates W)) (RootField W)).comp φ =
      algebraMap (MvPolynomial (Fin (a + n)) ℤ) (RootField W) := RingHom.ext fun r => rfl
  rw [this, ← Polynomial.aeval_def,
    ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin (a + n)) ℤ)),
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

end CycleSection

attribute [local instance 2000] Ring.toIntAlgebra in
private lemma exists_certificate_of_irreducible (hP : AtlasCertificateOfValuationCover) (hA : FiniteAtlasExistence) (a n : ℕ)
    (W : Polynomial (MvPolynomial (Fin (a + n)) ℤ)) (hW : W.Monic)
    (hirr : Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
      (FractionRing (MvPolynomial (Fin (a + n)) ℤ))))) :
    ∃ P : FactorAtlasCertificate, polyVal P.1 = evalAtNextVariable (a + n) W ∧ P.check a (a + n) = true := by
  have : Fact (Irreducible (W.map (algebraMap (MvPolynomial (Fin (a + n)) ℤ)
      (FractionRing (MvPolynomial (Fin (a + n)) ℤ))))) := ⟨hirr⟩
  have : CharZero (RootField W) := rootField_charZero W
  obtain ⟨J, A, hcomp⟩ := hA (RootField W) a n (splitRootCoordinates W) (AdjoinRoot.root _)
    (basePoint_algebraicIndependent W) (root_isAlgebraic_over_base W hW) (adjoin_root_base_eq_top W)
  exact hP (RootField W) a n (rootPoint W) (evalAtNextVariable (a + n) W) (liftPoly_mem_supported W)
    (by
      rw [aeval_rootPoint_lift,
        ← Polynomial.aeval_map_algebraMap (FractionRing (MvPolynomial (Fin (a + n)) ℤ)),
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (liftMonic_dvd_of_aeval_eq_zero W hW) (exists_supported_fraction_of_root_field W) J A hcomp

private lemma polyVal_foldr_mul (hL : SignedPolynomialCorrectness) (c : List FactorAtlasCertificate) :
    polyVal (c.foldr (fun P q => P.1.mul q) [(false, [])]) =
      (c.map fun P => polyVal P.1).prod := by
  induction c with
  | nil => simp [SignedPolynomialCode.val]
  | cons P c ih => simp [polyVal_mul hL, ih]

private lemma exists_valid_certificate_list (hL : SignedPolynomialCorrectness) (hP : AtlasCertificateOfValuationCover) (hA : FiniteAtlasExistence) (a n : ℕ)
    (w : List SignedPolynomialCode) :
    ∃ c, checkFactorizationAndCharts (a, n, w) c = true := by
  obtain ⟨W, hW, hWSpec⟩ := exists_monic_lift hL (a + n) w
  obtain ⟨factors4, hProd22, hWs⟩ := exists_monic_irreducible_factorization (a + n) W hW
  have hP : ∀ V ∈ factors4, ∃ P : FactorAtlasCertificate, polyVal P.1 = evalAtNextVariable (a + n) V ∧
      P.check a (a + n) = true := fun V hV => exists_certificate_of_irreducible hP hA a n V (hWs V hV).1 (hWs V hV).2
  obtain ⟨c, hc1, hCheck⟩ : ∃ c : List FactorAtlasCertificate, c.map (fun P => polyVal P.1) =
      factors4.map (evalAtNextVariable (a + n)) ∧ ∀ P ∈ c, P.check a (a + n) = true := by
    clear hProd22 hWs
    induction factors4 with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons V factors4 ih =>
      obtain ⟨P, h1, h2⟩ := hP V List.mem_cons_self
      obtain ⟨c, hc1, hCheck⟩ := ih fun V' h => hP V' (List.mem_cons_of_mem _ h)
      refine ⟨P :: c, by simp [h1, hc1], ?_⟩
      intro P' hP'
      rcases List.mem_cons.1 hP' with rfl | hP'
      · exact h2
      · exact hCheck P' hP'
  refine ⟨c, ?_⟩
  simp only [checkFactorizationAndCharts, Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, hCheck⟩
  rw [is_zero_iff_polynomial_eq_zero hL, polyVal_sub hL, sub_eq_zero, polyVal_foldr_mul hL, hc1, ← map_list_prod,
    hProd22, hWSpec]

end Preliminaries9

theorem certificate_search_complete : AtlasSearchOfCertificate := by
  intro hP hL hA i
  rcases h : (decode i : Option (ℕ × ℕ × List SignedPolynomialCode)) with _ | ⟨a, n, w⟩
  · exact ⟨0, by simp [checkEncodedCertificate, h]⟩
  · obtain ⟨c, hc⟩ := exists_valid_certificate_list hL hP hA a n w
    exact ⟨encode c, by simp [checkEncodedCertificate, h, hc]⟩

end ArithmeticCore.V.SchemeSetting2
