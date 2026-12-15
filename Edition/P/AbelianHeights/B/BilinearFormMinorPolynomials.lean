/- Reading edition
Factors minors of bilinear pairings through a reference basis and finds points where a
determinant of triple forms is nonzero, yielding homogeneous polynomials that control
minors of symmetric bilinear families.
-/

module
public import P.AbelianHeights.A.ArchimedeanBoundInterfaces
public import P.AbelianHeights.D.DeterminantalTripleFormPolynomials
public import P.AbelianHeights.M.MaximalMinorRowBasis
public import P.AbelianHeights.P.PinnedColumnDeterminantSpan
public import P.AbelianHeights.C.CommutatorDeterminantSpan
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open MvPolynomial Matrix ArithmeticCore.V.Vojta

namespace FormPolynomialLift

theorem exists_sum_eq_of_mem_span : ConeSumRepresentationClaim := by
  intro F V _ _ _ _ U m hm h0 hCond w hw
  classical
  obtain ⟨b, hbSub, hSpanEq, hli⟩ := exists_linearIndependent F U
  have hfin : b.Finite := hli.setFinite
  letI := hfin.fintype
  have hcard : Fintype.card b ≤ m := hli.fintype_card_le_finrank.trans hm
  have hw' : w ∈ Submodule.span F (Set.range ((↑) : b → V)) := by rw [Subtype.range_coe, hSpanEq]; exact hw
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R := F)).mp hw'
  obtain ⟨ι⟩ : Nonempty (b ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  refine ⟨Function.extend ι (fun x => f x • (x : V)) 0, fun j => ?_, ?_⟩
  · by_cases h : ∃ x, ι x = j
    · obtain ⟨x, rfl⟩ := h
      rw [ι.injective.extend_apply]; exact hCond _ _ (hbSub x.2)
    · rw [Function.extend_apply' _ _ _ h]; exact h0
  · rw [← hf, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)) fun j _ hj => ?_, Finset.sum_map]
    · exact Finset.sum_congr rfl fun x _ => ι.injective.extend_apply _ _ _
    · rw [Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hj (by simp [← hx])]; rfl

theorem det_bilinear_minor_factor {R E : Type} [CommRing R] {k : ℕ} (f : E → E → R) (I₀ : Fin k → E) (c : E → Fin k → R)
    (hl : ∀ e e', f e e' = ∑ i, c e i * f (I₀ i) e') (hr : ∀ e e', f e e' = ∑ i, c e' i * f e (I₀ i))
    (I I' : Fin k → E) :
    (Matrix.of fun a b => f (I a) (I' b)).det = (Matrix.of fun a i => c (I a) i).det *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')).det * (Matrix.of fun b i => c (I' b) i).det := by
  have hM : (Matrix.of fun a b => f (I a) (I' b)) = (Matrix.of fun a i => c (I a) i) *
      (Matrix.of fun i i' => f (I₀ i) (I₀ i')) * (Matrix.of fun b i => c (I' b) i)ᵀ := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
    calc f (I a) (I' b) = ∑ i, c (I a) i * f (I₀ i) (I' b) := hl _ _
      _ = ∑ i, c (I a) i * ∑ i', c (I' b) i' * f (I₀ i) (I₀ i') :=
          Finset.sum_congr rfl fun i _ => by rw [← hr]
      _ = ∑ i', ∑ i, c (I a) i * f (I₀ i) (I₀ i') * c (I' b) i' := by
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]

theorem bounded_universal_triple_form {E τ κ : Type} [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
    (t₀ t₁ : τ) (ε : TripleFormIndex g τ → κ) (e e' : E) :
    Bounded2 (2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2)
      (universalTripleForm t₀ t₁ ε e e') := by
  classical
  set σ := (κ × E) ⊕ (τ → E × E)
  have hw : ∀ j b t p, Bounded2 2 (lossWeight t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ))
      j b e e' t p) := by
    intro j b t p
    have h1 : Bounded2 2 (1 : MvPolynomial σ ℤ) := by
      simpa using (polynomial_bound_properties2 σ σ 2 0 0 0).2.2.2.1 (1 : ℤ) (by norm_num)
    have hX : ∀ v, Bounded2 2 (X v : MvPolynomial σ ℤ) := fun v =>
      (polynomial_bound_properties2 σ σ 1 2 (X v) 0).1 (by norm_num) ((polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 v)
    have hXBound9 : ∀ v v', Bounded2 2 (X v * X v' : MvPolynomial σ ℤ) := fun v v' =>
      (polynomial_bound_properties2 σ σ 1 1 (X v) (X v')).2.2.2.2.2.2.1 ((polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 v)
        ((polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 v')
    unfold lossWeight
    split_ifs
    all_goals first | exact h1 | exact (polynomial_bound_properties2 σ σ 2 0 0 0).2.1 | exact hX _ | exact hXBound9 _ _
  unfold universalTripleForm
  have hq : ∀ j b q, Bounded2 (Fintype.card τ * 2 + 1)
      ((∏ t, lossWeight t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) *
        X (Sum.inr q)) := by
    intro j b q
    have hp := ((polynomial_bound_properties2 σ τ 2 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun t => lossWeight t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t))
      fun t _ => hw j b t (q t)).2
    rw [Finset.card_univ] at hp
    exact (polynomial_bound_properties2 σ σ _ 1 _ _).2.2.2.2.2.2.1 hp ((polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 _)
  have hsq : ∀ j b, Bounded2 (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ)
      (∑ q : τ → E × E, (∏ t, lossWeight t₀ t₁ (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t
        (q t)) * X (Sum.inr q)) := by
    intro j b
    have := ((polynomial_bound_properties2 σ (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _
      fun q _ => hq j b q).1
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod] at this; exact this
  have hCardLeTwo2 : (activeBools t₀ t₁).card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  have hCardProp : ∀ j, Bounded2 (Fintype.card τ * 2 + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2)
      (∑ b ∈ activeBools t₀ t₁, ∑ q : τ → E × E, (∏ t, lossWeight t₀ t₁
        (fun a e => (X (Sum.inl (ε a, e)) : MvPolynomial σ ℤ)) j b e e' t (q t)) * X (Sum.inr q)) := by
    intro j
    have := ((polynomial_bound_properties2 σ Bool _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (activeBools t₀ t₁) _ fun b _ => hsq j b).1
    exact (polynomial_bound_properties2 σ σ _ _ _ 0).1 (by omega) this
  have := ((polynomial_bound_properties2 σ (Fin (g ^ 2)) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun j _ => hCardProp j).1
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact (polynomial_bound_properties2 σ σ _ _ _ 0).1 (by omega) this

theorem exists_eval_triple_form_det_ne_zero {F E τ : Type} [Field F] [CharZero F] [Fintype E] [DecidableEq E] [Fintype τ]
    [DecidableEq τ] {g k : ℕ} (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)
    (ht₁ : (∃ t, t ≠ t₀) → t₁ ≠ t₀) (hInv : symmetricPencilNondegenerate) (hsym : ∀ t, (B t).IsSymm)
    (hBilinearSymm : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u) (hli : LinearIndependent F B)
    (hH : Submodule.span F (Set.range H) = ⊤) (col : Fin k → τ × E) (I₀ : Fin k → E) (c : E → Fin k → F)
    (hRowSpan3 : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t)) (A₀ : Matrix (Fin k) (Fin k) F)
    (hA : ∀ i j, A₀ i j = H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2) (hDetNe48 : A₀.det ≠ 0) (hkLe15 : k ≤ g)
    (hk : 0 < k) :
    ∃ p : TripleFormIndex g τ × Fin g → F, eval p (Matrix.of fun i i' => tripleForm H B t₀ t₁ (I₀ i) (I₀ i')).det ≠ 0 := by
  classical
  set gramMat : τ → Matrix (Fin k) (Fin k) F := fun t => Matrix.of fun i i' => H (I₀ i) ⬝ᵥ B t *ᵥ H (I₀ i') with hWittDef
  have hMatSymm : ∀ t, (gramMat t).IsSymm := fun t => by
    show (gramMat t)ᵀ = gramMat t
    exact Matrix.ext fun i i' => by simp [hWittDef, hBilinearSymm t (H (I₀ i'))]
  have hJointKerTriv : ∀ x : Fin k → F, (∀ t, gramMat t *ᵥ x = 0) → x = 0 := by
    intro x hx
    set y : Fin g → F := ∑ i', x i' • H (I₀ i') with hy
    have hy1 : ∀ t i, H (I₀ i) ⬝ᵥ B t *ᵥ y = 0 := by
      intro t i
      have := congrFun (hx t) i
      simp only [hWittDef, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      simp only [hy, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      rw [← this]; exact Finset.sum_congr rfl fun i' _ => by simp only [dotProduct, mulVec]; ring
    have hy2 : ∀ t, B t *ᵥ y = 0 := fun t => eq_zero_of_dot_spanning H hH _ fun e => by
      rw [dotProduct_comm, dotProduct_mulVec, hRowSpan3, sum_dotProduct]
      simp only [smul_dotProduct, ← dotProduct_mulVec, hy1, smul_eq_mul, mul_zero, Finset.sum_const_zero]
    apply Matrix.eq_zero_of_vecMul_eq_zero hDetNe48
    funext j
    have h0 : y ⬝ᵥ B (col j).1 *ᵥ H (col j).2 = 0 := by rw [hBilinearSymm, hy2, dotProduct_zero]
    rw [Pi.zero_apply, ← h0, hy, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    show ∑ i, x i * A₀ i j = ∑ i, x i * (H (I₀ i) ⬝ᵥ B (col j).1 *ᵥ H (col j).2)
    simp only [hA]
  have hSpanRangeEq : Submodule.span F (Set.range fun p : (Fin g → F) × (Fin g → F) => fun s => p.1 ⬝ᵥ B s *ᵥ p.2) =
      ⊤ := by
    by_contra hNonzero
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hNonzero)
    apply hφ
    have hδ : ∀ t, φ (fun j => if t = j then 1 else 0) = 0 := by
      have hLinCombZero : ∑ t, φ (fun j => if t = j then 1 else 0) • B t = 0 := by
        refine Matrix.ext fun a b => ?_
        have hm := hle (Submodule.subset_span ⟨(Pi.single a 1, Pi.single b 1), rfl⟩)
        rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hm
        simpa [Matrix.sum_apply, mul_comm] using hm
      intro t
      exact linearIndependent_iff'.mp hli Finset.univ _ hLinCombZero t (Finset.mem_univ t)
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]; simp [hδ]
  set matMap2 : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det
    with hNondegCoord3
  set matMap : (τ → (Fin g → F) × (Fin g → F)) → Matrix (Fin k) (Fin k) F := fun X => Matrix.of fun i i' =>
    (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (X t).2 else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (X t).2
      else (X t).1 ⬝ᵥ B s *ᵥ (X t).2).det with hABeta
  let pt : (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) → (Fin (g ^ 2) → τ → (Fin g → F) × (Fin g → F)) →
      TripleFormIndex g τ × Fin g → F := fun baseIndex11 auxIndex5 v =>
    (if v.1.2.2.2 then (if v.1.2.1 then auxIndex5 v.1.1 v.1.2.2.1 else baseIndex11 v.1.1 v.1.2.2.1).2
      else (if v.1.2.1 then auxIndex5 v.1.1 v.1.2.2.1 else baseIndex11 v.1.1 v.1.2.2.1).1) v.2
  have hα : ∀ baseIndex11 auxIndex5 j i i', eval (pt baseIndex11 auxIndex5) (Matrix.of fun s t => tripleFormFactor H B t₀ t₁ j false (I₀ i) (I₀ i') t s).det =
      matMap2 (baseIndex11 j) i i' := by
    intro baseIndex11 auxIndex5 j i i'
    rw [RingHom.map_det]; simp only [hNondegCoord3, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [eval_entry, pt]
  have hβ : ∀ baseIndex11 auxIndex5 j i i', eval (pt baseIndex11 auxIndex5) (Matrix.of fun s t => tripleFormFactor H B t₀ t₁ j true (I₀ i) (I₀ i') t s).det =
      matMap (auxIndex5 j) i i' := by
    intro baseIndex11 auxIndex5 j i i'
    rw [RingHom.map_det]; simp only [hABeta, Matrix.of_apply]; congr 1
    exact Matrix.ext fun s t => by simp [eval_entry, pt]
  have hEvalMapMatrix : ∀ baseIndex11 auxIndex5, (eval (pt baseIndex11 auxIndex5)).mapMatrix (Matrix.of fun i i' => tripleForm H B t₀ t₁ (I₀ i) (I₀ i')) =
      ∑ j, (matMap2 (baseIndex11 j) + if t₁ = t₀ then 0 else matMap (auxIndex5 j)) := fun baseIndex11 auxIndex5 => Matrix.ext fun i i' => by
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.sum_apply]
    unfold tripleForm; rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    by_cases h : t₁ = t₀
    · rw [show activeBools t₀ t₁ = {false} from if_pos h, Finset.sum_singleton, hα]
      simp [h]
    · rw [show activeBools t₀ t₁ = Finset.univ from if_neg h, Fintype.sum_bool, hα, hβ]
      rw [if_neg h, Matrix.add_apply, add_comm]
  obtain ⟨invMat, hmem, hTargetSpec2⟩ := hInv F τ k gramMat hMatSymm hJointKerTriv
  by_cases hNonzero : t₁ = t₀
  · have hAllEqTZero : ∀ t, t = t₀ := fun t => by_contra fun h => (ht₁ ⟨t, h⟩) hNonzero
    letI : Unique τ := ⟨⟨t₀⟩, hAllEqTZero⟩
    have hBaseMatrixEq : ∀ X, matMap2 X = gramMat t₀ := fun X => Matrix.ext fun i i' => by
      simp [hNondegCoord3, hWittDef, Matrix.det_unique, hAllEqTZero default]
    have hMemSpanSingle : invMat ∈ Submodule.span F {gramMat t₀} := by
      refine (Submodule.span_le.mpr ?_) hmem
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · rw [hAllEqTZero t]; exact Submodule.subset_span rfl
      · rw [hAllEqTZero t, hAllEqTZero t', sub_self]; exact Submodule.zero_mem _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hMemSpanSingle
    have hb : (gramMat t₀).det ≠ 0 := by intro h0; apply hTargetSpec2; rw [← ha, Matrix.det_smul, h0, mul_zero]
    refine ⟨pt (fun _ _ => 0) (fun _ _ => 0), ?_⟩
    have hm := hEvalMapMatrix (fun _ _ => 0) (fun _ _ => 0)
    rw [RingHom.map_det]
    erw [hm]
    simp only [hNonzero, if_true, add_zero, hBaseMatrixEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul F, Matrix.det_smul]
    have hg : (g : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (pow_ne_zero _ (by simpa using pow_ne_zero 2 hg)) hb
  · have hMapZero : matMap2 (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [hNondegCoord3, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₁ fun s => by simp [hNonzero]
    have hMapZero2 : matMap (fun _ => 0) = 0 := Matrix.ext fun i i' => by
      simp only [hABeta, Matrix.of_apply, Matrix.zero_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero t₀ fun s => by simp
    set U : Set (Matrix (Fin k) (Fin k) F) := {M | ∃ X Y, M = matMap2 X + matMap Y} with hU
    have hle : Submodule.span F (Set.range gramMat ∪ {N | ∃ t t' C, N = gramMat t * C * gramMat t' - gramMat t' * C * gramMat t}) ≤
        Submodule.span F U := by
      rw [Submodule.span_le]
      rintro M (⟨t, rfl⟩ | ⟨t, t', C, rfl⟩)
      · refine Submodule.span_mono ?_ (pinned_column_span_holds F τ g k B (fun i => H (I₀ i)) t₀ hSpanRangeEq t)
        rintro _ ⟨X, rfl⟩; exact ⟨X, fun _ => 0, by rw [hMapZero2, add_zero]⟩
      · refine Submodule.span_mono ?_
          (commutator_span_holds F τ g k B (fun i => H (I₀ i)) t₀ t₁ (Ne.symm hNonzero) hsym hSpanRangeEq t t' C)
        rintro _ ⟨Y, rfl⟩; exact ⟨fun _ => 0, Y, by rw [hMapZero, zero_add]⟩
    have hdim : Module.finrank F (Matrix (Fin k) (Fin k) F) ≤ g ^ 2 := by
      have := Nat.mul_le_mul hkLe15 hkLe15
      simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]; nlinarith [this]
    have hUSmulMem : ∀ (a : F) M, M ∈ U → a • M ∈ U := by
      rintro a _ ⟨X, Y, rfl⟩
      refine ⟨Function.update X t₁ (a • (X t₁).1, (X t₁).2), Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2), ?_⟩
      rw [smul_add]
      congr 1
      · refine Matrix.ext fun i i' => ?_
        simp only [hNondegCoord3, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := det_linear_in_column t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else (X t).1 ⬝ᵥ B s *ᵥ (X t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ H (I₀ i') else
            (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update X t₁ (a • (X t₁).1, (X t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht]) (fun s => by simp [hNonzero, smul_dotProduct])
        simpa using this.symm
      · refine Matrix.ext fun i i' => ?_
        simp only [hABeta, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have := det_linear_in_column t₁ (fun _ : Unit => a)
          (fun _ => Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Y t).2 else if t = t₁ then
            H (I₀ i') ⬝ᵥ B s *ᵥ (Y t).2 else (Y t).1 ⬝ᵥ B s *ᵥ (Y t).2)
          (Matrix.of fun s t => if t = t₀ then H (I₀ i) ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else if t = t₁ then H (I₀ i') ⬝ᵥ B s *ᵥ (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2
            else (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).1 ⬝ᵥ B s *ᵥ
              (Function.update Y t₁ ((Y t₁).1, a • (Y t₁).2) t).2)
          (fun _ s t ht => by simp [Function.update_of_ne ht, ht])
          (fun s => by simp [hNonzero, mulVec_smul, dotProduct_smul])
        simpa using this.symm
    have hUZeroMem : (0 : Matrix (Fin k) (Fin k) F) ∈ U := ⟨fun _ => 0, fun _ => 0, by rw [hMapZero, hMapZero2, add_zero]⟩
    obtain ⟨u, hu, hsum⟩ := exists_sum_eq_of_mem_span F _ U (g ^ 2) hdim hUZeroMem hUSmulMem invMat (hle hmem)
    have hu' : ∀ j, ∃ X Y, u j = matMap2 X + matMap Y := fun j => hu j
    choose baseIndex11 auxIndex5 hSummandEq2 using hu'
    refine ⟨pt baseIndex11 auxIndex5, ?_⟩
    have hm := hEvalMapMatrix baseIndex11 auxIndex5
    rw [RingHom.map_det]
    erw [hm]
    simp only [hNonzero, if_false]
    have hs : ∑ j, (matMap2 (baseIndex11 j) + matMap (auxIndex5 j)) = invMat := by
      rw [← hsum]; exact Finset.sum_congr rfl fun j _ => (hSummandEq2 j).symm
    rw [hs]; exact hTargetSpec2

end FormPolynomialLift

open FormPolynomialLift in
public theorem form_polynomial_lift : FormPolynomialLift := by
  intro hInv G G' hG s g k E τ F _ _ _ _ _ _ H B col hs hsym hli hH N hrank
  classical
  obtain ⟨t₀⟩ := ‹Nonempty τ›
  have hN : ∀ e q, N e q = H e ⬝ᵥ B q.1 *ᵥ H q.2 := fun _ _ => rfl
  have hBilinearSymm : ∀ t (u w : Fin g → F), u ⬝ᵥ B t *ᵥ w = w ⬝ᵥ B t *ᵥ u := fun t u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hsym t).eq, dotProduct_comm]
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso; subst h0
      have hz : ∀ e q, N e q = 0 := fun e q => by
        have := congrFun (hrank.2 ![q]) ![e]
        simpa [minorDet, Matrix.det_fin_one] using this
      apply hli.ne_zero t₀
      have hBMulVecHZero : ∀ e', B t₀ *ᵥ H e' = 0 := fun e' => eq_zero_of_dot_spanning H hH _ fun e => by
        rw [dotProduct_comm]; exact hz e (t₀, e')
      have hBZero : ∀ a, B t₀ a = 0 := fun a => eq_zero_of_dot_spanning H hH _ fun e' => by
        have := congrFun (hBMulVecHZero e') a; simpa [mulVec] using this
      exact Matrix.ext fun a b => by simpa using congrFun (hBZero a) b
    · exact h0
  have hng : Fintype.card τ ≤ g ^ 2 := by
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_matrix, Module.finrank_self, sq] using this
  obtain ⟨I₀, hA, c, hc⟩ := maximal_minor_basis_holds E (τ × E) F k N col hrank
  set A₀ : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => N (I₀ i) (col j) with hA₀
  have hDetNe48 : A₀.det ≠ 0 := hA
  have hkLe15 : k ≤ g := by
    have hmul : A₀ = (Matrix.of fun i a => H (I₀ i) a) *
        (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F) := by
      refine Matrix.ext fun i j => ?_; simp [hA₀, hN, Matrix.mul_apply, dotProduct]
    have h1 := Matrix.rank_of_isUnit A₀ ((Matrix.isUnit_iff_isUnit_det A₀).mpr (isUnit_iff_ne_zero.mpr hDetNe48))
    have h2 := Matrix.rank_mul_le_right (Matrix.of fun i a => H (I₀ i) a)
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    have h3 := Matrix.rank_le_card_height
      (Matrix.of fun a j => (B (col j).1 *ᵥ H (col j).2) a : Matrix (Fin g) (Fin k) F)
    rw [← hmul, h1] at h2; simp at h2 h3; omega
  have hRowSpan3 : ∀ e t, H e ᵥ* B t = ∑ i, c e i • (H (I₀ i) ᵥ* B t) := fun e t => by
    have := eq_zero_of_dot_spanning H hH (H e ᵥ* B t - ∑ i, c e i • (H (I₀ i) ᵥ* B t)) fun a => by
      rw [sub_dotProduct, sum_dotProduct]
      simp only [smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec]
      rw [sub_eq_zero]; exact hc e (t, a)
    exact sub_eq_zero.mp this
  have hleft : ∀ e t a, H e ⬝ᵥ B t *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B t *ᵥ H a) := fun e t a => hc e (t, a)
  have hright : ∀ e t a, H a ⬝ᵥ B t *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B t *ᵥ H (I₀ i)) := fun e t a => by
    rw [hBilinearSymm t (H a), hleft]; exact Finset.sum_congr rfl fun i _ => by rw [hBilinearSymm t (H (I₀ i))]
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : τ, (∃ t, t ≠ t₀) → t₁ ≠ t₀ := by
    by_cases h : ∃ t, t ≠ t₀
    · obtain ⟨t, ht⟩ := h; exact ⟨t, fun _ => ht⟩
    · exact ⟨t₀, fun h' => absurd h' h⟩
  have hCardLe : Fintype.card (TripleFormIndex g τ) ≤ Fintype.card (Fin (4 * g ^ 4)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have := Nat.mul_le_mul_left (g ^ 2) hng
    nlinarith [this]
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le hCardLe
  set M₀ : Matrix (Fin k) (Fin k) (MvPolynomial (TripleFormIndex g τ × Fin g) F) :=
    Matrix.of fun i i' => tripleForm H B t₀ t₁ (I₀ i) (I₀ i') with hM5
  set scaledDet := C ((A₀.det)⁻¹ ^ 2) * M₀.det with hPsiLift
  have hDetMulEq : ∀ I, minorDet N col I = (Matrix.of fun a i => c (I a) i).det * A₀.det := fun I => by
    rw [← Matrix.det_mul]; unfold minorDet; congr 1
    refine Matrix.ext fun a j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, hA₀]; rw [hc]
  have hConstMatDetEq : ∀ I : Fin k → E, (Matrix.of fun a i => (C (c (I a) i) : MvPolynomial (TripleFormIndex g τ × Fin g) F)).det =
      C (Matrix.of fun a i => c (I a) i).det := fun I => by rw [RingHom.map_det]; rfl
  have key : ∀ I I', C (minorDet N col I * minorDet N col I') * scaledDet =
      (Matrix.of fun a b => tripleForm H B t₀ t₁ (I a) (I' b)).det := fun I I' => by
    rw [det_bilinear_minor_factor (tripleForm H B t₀ t₁) I₀ (fun e i => C (c e i))
      (fun e e' => tripleForm_linear_left H B t₀ t₁ I₀ c hleft hRowSpan3 e e')
      (fun e e' => tripleForm_linear_right H B t₀ t₁ I₀ c hright hRowSpan3 e e') I I']
    beta_reduce
    rw [hConstMatDetEq, hConstMatDetEq, hPsiLift, hDetMulEq, hDetMulEq]
    have hs : (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
        (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det := by
      rw [show (Matrix.of fun a i => c (I a) i).det * A₀.det * ((Matrix.of fun a i => c (I' a) i).det * A₀.det) *
          (A₀.det)⁻¹ ^ 2 = (Matrix.of fun a i => c (I a) i).det * (Matrix.of fun a i => c (I' a) i).det *
            (A₀.det * (A₀.det)⁻¹) ^ 2 by ring, mul_inv_cancel₀ hDetNe48, one_pow, mul_one]
    rw [← mul_assoc, ← map_mul, hs, map_mul, hM5]; ring
  refine ⟨hk, rename (Prod.map ε id) scaledDet, ?_, ?_, fun I I' m => ?_⟩
  · intro h0
    have hinj : Function.Injective (Prod.map ε (id : Fin g → Fin g)) := ε.injective.prodMap Function.injective_id
    have hPolyEqZero : scaledDet = 0 := rename_injective _ hinj (h0.trans (map_zero _).symm)
    obtain ⟨p, hp⟩ : ∃ p, eval p M₀.det ≠ 0 :=
      exists_eval_triple_form_det_ne_zero H B t₀ t₁ ht₁ hInv hsym hBilinearSymm hli hH col I₀ c hRowSpan3 A₀ (fun i j => rfl) hDetNe48 hkLe15 hk
    apply hp
    have := congrArg (eval p) hPolyEqZero
    rw [hPsiLift, map_mul, eval_C, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (inv_ne_zero hDetNe48))
  · have h1 : M₀.det.IsHomogeneous (∑ _i : Fin k, (2 * Fintype.card τ - 2)) :=
      is_homogeneous_det_of_columns _ _ fun i i' => tripleForm_isHomogeneous2 H B t₀ t₁ _ _
    have h2 := (isHomogeneous_C (TripleFormIndex g τ × Fin g) ((A₀.det)⁻¹ ^ 2)).mul h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zero_add] at h2
    convert h2.rename_isHomogeneous (f := Prod.map ε id) using 1
    exact Nat.mul_comm _ _
  · refine ⟨(sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)
      (Matrix.of fun a b => universalTripleForm t₀ t₁ ε (I a) (I' b)).det).coeff m, ?_, ?_, ?_⟩
    · have := IsCoeffHomogeneous.det ((sumAlgEquiv ℤ (Fin (4 * g ^ 4) × E) (τ → E × E)).toRingHom.mapMatrix
        (Matrix.of fun a b => universalTripleForm t₀ t₁ ε (I a) (I' b))) fun a b => liftedForm_coeff_homogeneous_one t₀ t₁ ε _ _
      rw [← RingHom.map_det] at this
      simpa using this m
    · have hTargetSpec2 := (polynomial_bound_properties2 ((Fin (4 * g ^ 4) × E) ⊕ (τ → E × E)) (Fin k) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Matrix.of fun a b => universalTripleForm t₀ t₁ ε (I a) (I' b)) fun a b => bounded_universal_triple_form t₀ t₁ ε (I a) (I' b)
      have hStepProp := (polynomial_bound_properties2 (Fin (4 * g ^ 4) × E) (τ → E × E) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hTargetSpec2 m
      refine (polynomial_bound_properties2 (τ → E × E) (τ → E × E) _ _ _ 0).1 ?_ hStepProp
      rw [Fintype.card_fin]
      have hGProp := hG.1
      have hE : Fintype.card E ≤ G^[0] s := by simp; omega
      have hg0 : g ≤ G^[0] s := by simp; omega
      have hEE := hGProp.val_prod_le_add hE hE
      have hgg := hGProp.val_prod_le_add hg0 hg0
      have hn1 : Fintype.card τ ≤ G^[0 + 1] s := hng.trans (by rw [sq]; exact hgg)
      have hLeIterTwo := hGProp.twice_pow_le hEE hn1
      have h3 : ∀ x, x ≤ G^[2] s → x ≤ G^[3] s := fun x hx => hGProp.up hx (by norm_num)
      have hX1 := hGProp.billion_le_growth_iterate_three s
      have hLeIterThree := h3 _ hLeIterTwo
      have hn3 := h3 _ (hGProp.up hn1 (by norm_num))
      have hg3 := h3 _ (hGProp.up (show g ^ 2 ≤ G^[0 + 1] s by rw [sq]; exact hgg) (by norm_num))
      have hkLeIterThree : k ≤ G^[3] s := hkLe15.trans ((show g ≤ s by omega).trans (hGProp.le_growth_iterate 3 s))
      have hSixMulLeSq : 6 * G^[3] s ≤ G^[3] s * G^[3] s := Nat.mul_le_mul_right _ (by omega)
      have hsum : 2 * Fintype.card τ + 1 + (Fintype.card E * Fintype.card E) ^ Fintype.card τ + 2 + g ^ 2 + k ≤
          G^[3] s * G^[3] s := by omega
      have hXBound9 := hGProp.val_prod_le_add (le_refl (G^[3] s)) (le_refl (G^[3] s))
      have hGrowthStep3 := hGProp.val_prod_le_add (hGProp.up (le_refl (G^[3] s)) (by norm_num : 3 ≤ 3 + 1)) hXBound9
      exact hG.le ((Nat.mul_le_mul hkLeIterThree hsum).trans hGrowthStep3) (by norm_num)
    · have hsub : (fun q : Fin (4 * g ^ 4) × Fin g => ∑ e, C (H e q.2) * X (q.1, e)) ∘ Prod.map ε id =
          frameSubstitution (κ := Fin (4 * g ^ 4)) H ε := rfl
      rw [← coeff_C_mul, aeval_rename, hsub]
      have h2 : C (minorDet N col I * minorDet N col I') * aeval (frameSubstitution H ε) scaledDet =
          aeval (frameSubstitution H ε) (C (minorDet N col I * minorDet N col I') * scaledDet) := by
        simp only [map_mul, aeval_C, algebraMap_eq]
      rw [h2, key, AlgHom.map_det]
      have h3 : (aeval (frameSubstitution H ε)).mapMatrix (Matrix.of fun a b => tripleForm H B t₀ t₁ (I a) (I' b)) =
          (volumeSpecialization H B).mapMatrix (Matrix.of fun a b => universalTripleForm t₀ t₁ ε (I a) (I' b)) :=
        Matrix.ext fun a b => by
          rw [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, Matrix.of_apply,
            Matrix.of_apply, aeval_triple_form_eq_specialization]
      rw [h3, ← RingHom.map_det]
      simp only [volumeSpecialization, RingHom.comp_apply, coeff_map]
      rfl

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
