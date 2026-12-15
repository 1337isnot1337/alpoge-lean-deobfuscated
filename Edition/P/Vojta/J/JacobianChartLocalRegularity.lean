/- Reading edition
Expresses dependent coordinate derivatives using the Jacobian adjugate and constructs an
étale presentation to prove regularity of chart localizations under the transcendence
degree hypothesis.
-/

module

public import P.Vojta.E.EffectiveAtlasAndHeightStatements
public import P.Vojta.R.RegularLocalRingsOfEtaleAlgebras
public import P.Arithmetic.L.LocalDomainsForEtaleAndSmoothAlgebras

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2

open MvPolynomial ArithmeticCore.V.Vojta

variable {K : Type} [Field K]

namespace JacobianChart

private theorem derivation_aeval_eq_sum_pderiv7 {R M σ : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] [Fintype σ] (D : Derivation R K M) (z : σ → K)
    (q : MvPolynomial σ ℤ) :
    D (aeval z q) = ∑ l, aeval z (pderiv l q) • D (z l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_smul]
  | mul_X p i hp =>
    have e : ∀ l, aeval z (pderiv l (p * X i)) • D (z l) =
        z i • (aeval z (pderiv l p) • D (z l)) +
          (if l = i then aeval z p • D (z i) else 0) := by
      intro l
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : l = i
      · subst h; simp [add_smul, mul_smul, add_comm]
      · simp [h, mul_smul]
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.smul_sum, ← hp,
      Finset.sum_ite_eq']
    simp [Derivation.leibniz, add_comm]

theorem aeval_mem_subring4 {σ : Type} {B : Subring K} (z : σ → K) (hz : ∀ m, z m ∈ B)
    (p : MvPolynomial σ ℤ) : aeval z p ∈ B := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using B.add_mem hp hq
  | mul_X p m hp => simpa using B.mul_mem hp (hz m)


variable [CharZero K] {n : ℕ} {y : Fin 0 → K}

def jacobianMatrix7 (A : JacobianChart y n) :
    Matrix (Fin A.s) (Fin A.s) (MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ) :=
  Matrix.of fun i j => pderiv (.inr (.inr j)) (A.ρ i)

def implicitDerivativePoly (A : JacobianChart y n) (j : Fin A.s) (l : Fin n) :
    MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ :=
  -(A.inv * ∑ i, (jacobianMatrix7 A).adjugate j i * pderiv (.inr (.inl l)) (A.ρ i))

theorem derivation_dependent_coord {R M : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation R K M) (A : JacobianChart y n) (j : Fin A.s) :
    D (A.x (.inr j)) =
      ∑ l, aeval (Sum.elim y A.x) (implicitDerivativePoly A j l) • D (A.x (.inl l)) := by
  set z := Sum.elim y A.x
  set J : Matrix (Fin A.s) (Fin A.s) K := (aeval z).toRingHom.mapMatrix (jacobianMatrix7 A)
  have hJacobian : ∀ i, ∑ j', J i j' • D (A.x (.inr j')) =
      -∑ l, aeval z (pderiv (.inr (.inl l)) (A.ρ i)) • D (A.x (.inl l)) := by
    intro i
    have h := derivation_aeval_eq_sum_pderiv7 D z (A.ρ i)
    rw [A.root i, map_zero, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa [J, z, jacobianMatrix7] using h.symm
  have hInvDet : aeval z A.inv * J.det = 1 := by
    have h := A.unit
    rw [map_mul] at h
    rw [← h, show J.det = aeval z (jacobianMatrix7 A).det from
      (RingHom.map_det (aeval z).toRingHom (jacobianMatrix7 A)).symm]
    rfl
  have hadj : ∀ j i, aeval z ((jacobianMatrix7 A).adjugate j i) = J.adjugate j i := by
    intro j i
    rw [show J.adjugate = (aeval z).toRingHom.mapMatrix (jacobianMatrix7 A).adjugate from
      (RingHom.map_adjugate _ _).symm]
    rfl
  have hCramer : J.det • D (A.x (.inr j)) = ∑ i, J.adjugate j i •
      -∑ l, aeval z (pderiv (.inr (.inl l)) (A.ρ i)) • D (A.x (.inl l)) := by
    simp_rw [← hJacobian, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    simp
  calc D (A.x (.inr j)) = aeval z A.inv • (J.det • D (A.x (.inr j))) := by
        rw [smul_smul, hInvDet, one_smul]
    _ = _ := by
        rw [hCramer]
        simp only [implicitDerivativePoly, map_neg, map_mul, map_sum, hadj, Finset.smul_sum, smul_neg,
          Finset.sum_neg_distrib, smul_smul, neg_smul, Finset.mul_sum, Finset.sum_smul]
        rw [Finset.sum_comm]

theorem mem_subfield_of_gen_eq_top {ι : Type} {x : ι → K} (h : gen x = ⊤) (F : Subfield K)
    (hF : ∀ i, x i ∈ F) (w : K) : w ∈ F := by
  let F' : IntermediateField ℚ K :=
    { F with algebraMap_mem' := fun q => by simp }
  have hle : gen x ≤ F' := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hF i)
  exact hle (h ▸ IntermediateField.mem_top)

private def derivationPreimageSubfield {R M : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation R K M) (V : Submodule K M) : Subfield K where
  carrier := {w | D w ∈ V}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz] at *
    exact V.add_mem (V.smul_mem _ hb) (V.smul_mem _ ha)
  one_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact V.add_mem ha hb
  zero_mem' := by simp
  neg_mem' ha := by
    simp only [Set.mem_ofPred_eq, map_neg] at *
    exact V.neg_mem ha
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz_inv] at *
    exact V.smul_mem _ ha


section Independent

open scoped IntermediateField.algebraAdjoinAdjoin

variable {k : Type} [Field k] [Algebra k K]

private theorem relative_differential_eq_zero (A : JacobianChart y n) (w : K) :
    KaehlerDifferential.D (IntermediateField.adjoin k (Set.range fun l => A.x (.inl l))) K w =
      0 := by
  set L := IntermediateField.adjoin k (Set.range fun l => A.x (.inl l))
  have hu : ∀ l, KaehlerDifferential.D L K (A.x (.inl l)) = 0 := fun l =>
    (KaehlerDifferential.D L K).map_algebraMap
      (⟨A.x (.inl l), IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩ : L)
  have hmem := mem_subfield_of_gen_eq_top A.top (derivationPreimageSubfield (KaehlerDifferential.D L K) ⊥) ?_ w
  · exact (Submodule.mem_bot K).mp hmem
  rintro (i | m)
  · exact i.elim0
  · change KaehlerDifferential.D L K (A.x m) ∈ (⊥ : Submodule K _)
    rw [Submodule.mem_bot]
    rcases m with l | j
    · exact hu l
    · rw [derivation_dependent_coord _ A j]
      exact Finset.sum_eq_zero fun l _ => by rw [hu l, smul_zero]

private theorem isTranscendenceBasis_inl (A : JacobianChart y n) (hBasis36 : HasTrdeg2 k K n) :
    IsTranscendenceBasis k fun l => A.x (.inl l) := by
  classical
  set u : Fin n → K := fun l => A.x (.inl l)
  set L := IntermediateField.adjoin k (Set.range u)
  have hsub : Subsingleton Ω[K⁄L] := by
    have key : ∀ ω : Ω[K⁄L], ω = 0 := by
      intro ω
      have hω : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D L K)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hω using Submodule.span_induction with
      | mem x hx => obtain ⟨w, rfl⟩ := hx; exact relative_differential_eq_zero A w
      | zero => rfl
      | add _ _ _ _ h1 h2 => rw [h1, h2, add_zero]
      | smul c _ _ h => rw [h, smul_zero]
    exact ⟨fun a b => by rw [key a, key b]⟩
  have : Algebra.FormallyUnramified L K := ⟨hsub⟩
  have hfg : (⊤ : IntermediateField L K).FG := by
    refine ⟨Finset.univ.image A.x, ?_⟩
    rw [eq_top_iff]
    intro w _
    refine mem_subfield_of_gen_eq_top A.top
      (IntermediateField.adjoin L (↑(Finset.univ.image A.x) : Set K)).toSubfield ?_ w
    rintro (i | m)
    · exact i.elim0
    · exact IntermediateField.subset_adjoin L _ (by simp)
  have : Algebra.EssFiniteType L K := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.IsSeparable L K := Algebra.FormallyUnramified.isSeparable L K
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range u)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range u)) L K
  obtain ⟨s, hs⟩ := hBasis36
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k u
    hs.cardinalMk_eq_trdeg.le

end Independent

section Presentation

variable (k : Type) [Field k]

private abbrev ChartPolynomialRing (n s : ℕ) : Type := MvPolynomial (Fin s ⊕ Unit) (MvPolynomial (Fin n) k)

private def chartPolynomialVariables (n s : ℕ) : Fin 0 ⊕ Fin n ⊕ Fin s → ChartPolynomialRing k n s :=
  Sum.elim (fun i => i.elim0) (Sum.elim (fun l => C (X l)) (fun j => X (.inl j)))

private def chartPolynomialMap (n s : ℕ) : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ →ₐ[ℤ] ChartPolynomialRing k n s :=
  aeval (chartPolynomialVariables k n s)

private def augmentedRelations (A : JacobianChart y n) : Fin A.s ⊕ Unit → ChartPolynomialRing k n A.s :=
  Sum.elim (fun i => chartPolynomialMap k n A.s (A.ρ i))
    (fun _ => X (.inr ()) * chartPolynomialMap k n A.s (jacobianMatrix7 A).det - 1)

private abbrev ChartQuotient (A : JacobianChart y n) : Type :=
  ChartPolynomialRing k n A.s ⧸ Ideal.span (Set.range (augmentedRelations k A))

private theorem pderiv_chartPolynomialMap {s : ℕ} (a : Fin s) (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ) :
    pderiv (.inl a) (chartPolynomialMap k n s g) = chartPolynomialMap k n s (pderiv (.inr (.inr a)) g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [chartPolynomialMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show chartPolynomialMap k n s (X m) = chartPolynomialVariables k n s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [chartPolynomialVariables, pderiv_X]
    · simp [chartPolynomialVariables, pderiv_X, Pi.single_apply]

private theorem pderiv_inverse_var_eq_zero {s : ℕ} (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ) :
    pderiv (.inr ()) (chartPolynomialMap k n s g) = 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [chartPolynomialMap]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p m hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show chartPolynomialMap k n s (X m) = chartPolynomialVariables k n s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [chartPolynomialVariables]
    · simp [chartPolynomialVariables, pderiv_X]

variable (A : JacobianChart y n)

private def chartPreSubmersivePresentation : Algebra.PreSubmersivePresentation (MvPolynomial (Fin n) k) (ChartQuotient k A)
    (Fin A.s ⊕ Unit) (Fin A.s ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := augmentedRelations k A) id Function.injective_id

private theorem chart_jacobiMatrix_apply (i j : Fin A.s ⊕ Unit) :
    (chartPreSubmersivePresentation k A).jacobiMatrix i j = pderiv i (augmentedRelations k A j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem chart_jacobiMatrix_det_eq_square : (chartPreSubmersivePresentation k A).jacobiMatrix.det =
    chartPolynomialMap k n A.s (jacobianMatrix7 A).det * chartPolynomialMap k n A.s (jacobianMatrix7 A).det := by
  set M := (chartPreSubmersivePresentation k A).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, chart_jacobiMatrix_apply, augmentedRelations, pderiv_inverse_var_eq_zero]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ = (chartPolynomialMap k n A.s).toRingHom.mapMatrix (jacobianMatrix7 A).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, chart_jacobiMatrix_apply, augmentedRelations, pderiv_chartPolynomialMap, jacobianMatrix7]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, chart_jacobiMatrix_apply, augmentedRelations, pderiv_inverse_var_eq_zero, pderiv_X]

private theorem isUnit_algebraMap_jacobianDet : IsUnit (algebraMap (ChartPolynomialRing k n A.s) (ChartQuotient k A)
    (chartPolynomialMap k n A.s (jacobianMatrix7 A).det)) := by
  refine isUnit_iff_exists_inv.mpr
    ⟨algebraMap _ (ChartQuotient k A) (X (Sum.inr ()) : ChartPolynomialRing k n A.s), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (ChartPolynomialRing k n A.s) (ChartQuotient k A)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨.inr (), rfl⟩

private def chartSubmersivePresentation : Algebra.SubmersivePresentation (MvPolynomial (Fin n) k) (ChartQuotient k A)
    (Fin A.s ⊕ Unit) (Fin A.s ⊕ Unit) where
  __ := chartPreSubmersivePresentation k A
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, chart_jacobiMatrix_det_eq_square, map_mul]
    exact (isUnit_algebraMap_jacobianDet k A).mul (isUnit_algebraMap_jacobianDet k A)

private theorem chartQuotient_etale : Algebra.Etale (MvPolynomial (Fin n) k) (ChartQuotient k A) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin n) k)
      (ChartQuotient k A) :=
    (chartSubmersivePresentation k A).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance

end Presentation

section Quotient

variable (k : Type) [Field k] [Algebra k K] (A : JacobianChart y n)

private def chartPolynomialEval : ChartPolynomialRing k n A.s →+* K :=
  eval₂Hom (aeval fun l => A.x (.inl l) : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom
    (Sum.elim (fun j => A.x (.inr j)) fun _ => aeval (Sum.elim y A.x) A.inv)

private theorem chartPolynomialEval_map (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ) :
    chartPolynomialEval k A (chartPolynomialMap k n A.s g) = aeval (Sum.elim y A.x) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [chartPolynomialMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, map_mul, hp, map_mul]
    congr 1
    rw [show chartPolynomialMap k n A.s (X m) = chartPolynomialVariables k n A.s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [chartPolynomialVariables, chartPolynomialEval]
    · simp [chartPolynomialVariables, chartPolynomialEval]

private theorem relations_le_ker_chartPolynomialEval :
    Ideal.span (Set.range (augmentedRelations k A)) ≤ RingHom.ker (chartPolynomialEval k A) := by
  rw [Ideal.span_le]
  rintro _ ⟨i | _, rfl⟩
  · simp [augmentedRelations, chartPolynomialEval_map, A.root i]
  · have h : aeval (Sum.elim y A.x) A.inv * aeval (Sum.elim y A.x) (jacobianMatrix7 A).det = 1 := by
      rw [← map_mul]; exact A.unit
    simp only [SetLike.mem_coe, RingHom.mem_ker, augmentedRelations, Sum.elim_inr, map_sub, map_mul, map_one,
      chartPolynomialEval_map]
    rw [show chartPolynomialEval k A (X (Sum.inr ())) = aeval (Sum.elim y A.x) A.inv by simp [chartPolynomialEval], h,
      sub_self]

private def chartQuotientEval : ChartQuotient k A →+* K :=
  Ideal.Quotient.lift _ (chartPolynomialEval k A) fun _ ha => RingHom.mem_ker.mp (relations_le_ker_chartPolynomialEval k A ha)

private theorem chartQuotientEval_algebraMap (r : MvPolynomial (Fin n) k) :
    chartQuotientEval k A (algebraMap _ (ChartQuotient k A) r) = aeval (fun l => A.x (.inl l)) r := by
  rw [IsScalarTower.algebraMap_apply _ (ChartPolynomialRing k n A.s) (ChartQuotient k A),
    Ideal.Quotient.algebraMap_eq, chartQuotientEval, Ideal.Quotient.lift_mk]
  simp [chartPolynomialEval]

private theorem chartQuotientEval_mem_adjoin (c : ChartQuotient k A) :
    chartQuotientEval k A c ∈ Algebra.adjoin k (Set.range A.x) := by
  set B := Algebra.adjoin k (Set.range A.x)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [chartQuotientEval, Ideal.Quotient.lift_mk]
  induction g using MvPolynomial.induction_on with
  | C r =>
    have hr : aeval (fun l => A.x (.inl l)) r ∈
        Algebra.adjoin k (Set.range fun l => A.x (.inl l)) := by
      rw [← MvPolynomial.aeval_range]; exact ⟨r, rfl⟩
    have hle : Algebra.adjoin k (Set.range fun l => A.x (.inl l)) ≤ B :=
      Algebra.adjoin_mono (by rintro _ ⟨l, rfl⟩; exact ⟨.inl l, rfl⟩)
    simpa [chartPolynomialEval] using hle hr
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | mul_X p m hp =>
    rw [map_mul]
    refine B.mul_mem hp ?_
    rcases m with j | _
    · have h : A.x (.inr j) ∈ B := Algebra.subset_adjoin ⟨.inr j, rfl⟩
      simpa [chartPolynomialEval] using h
    · simp only [chartPolynomialEval, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      refine aeval_mem_subring4 (B := B.toSubring) _ (fun m => ?_) _
      rcases m with i | m
      · exact i.elim0
      · exact Algebra.subset_adjoin ⟨m, rfl⟩

private def chartQuotientToAdjoin : ChartQuotient k A →+* Algebra.adjoin k (Set.range A.x) :=
  (chartQuotientEval k A).codRestrict _ (chartQuotientEval_mem_adjoin k A)

private theorem chartQuotientToAdjoin_surjective : Function.Surjective (chartQuotientToAdjoin k A) := by
  rintro ⟨b, hb⟩
  suffices ∃ c, chartQuotientEval k A c = b by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, Subtype.ext hc⟩
  induction hb using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨m, rfl⟩ := hw
    rcases m with l | j
    · exact ⟨algebraMap (MvPolynomial (Fin n) k) (ChartQuotient k A) (X l), by
        rw [chartQuotientEval_algebraMap, aeval_X]⟩
    · refine ⟨Ideal.Quotient.mk _ (X (.inl j)), ?_⟩
      simp [chartQuotientEval, chartPolynomialEval]
  | algebraMap r =>
    exact ⟨algebraMap (MvPolynomial (Fin n) k) (ChartQuotient k A) (C r), by
      rw [chartQuotientEval_algebraMap, aeval_C]⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [map_add, hc, hd]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c * d, by rw [map_mul, hc, hd]⟩

private theorem chart_kernel_under_eq_bot (hBasis36 : HasTrdeg2 k K n) :
    (RingHom.ker (chartQuotientToAdjoin k A)).under (MvPolynomial (Fin n) k) = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  rw [Ideal.mem_bot]
  have h1 : chartQuotientToAdjoin k A (algebraMap _ _ r) = 0 := hr
  have h2 : aeval (fun l => A.x (.inl l)) r = 0 := by
    rw [← chartQuotientEval_algebraMap]
    exact congrArg Subtype.val h1
  exact (isTranscendenceBasis_inl A hBasis36).1 (h2.trans (map_zero _).symm)

theorem isRegularLocalRing_chart_atPrime (hBasis36 : HasTrdeg2 k K n)
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range A.x))) :
    IsRegularLocalRing (Localization.AtPrime q.asIdeal) := by
  set R := MvPolynomial (Fin n) k
  set φ := chartQuotientToAdjoin k A
  have := chartQuotient_etale k A
  set q' := q.asIdeal.comap φ
  have : q'.IsPrime := Ideal.comap_isPrime _ _
  set D := Localization.AtPrime q'
  have : IsRegularLocalRing D := isRegularLocalRing_etale_atPrime R _ q'
  have : IsDomain D := ArithmeticCore.HeightUnderFieldExtension.isDomain_localization_of_etale (P := R) q'
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have : (RingHom.ker (algebraMap (ChartQuotient k A) D)).IsPrime := RingHom.ker_isPrime _
  have hle : RingHom.ker (algebraMap (ChartQuotient k A) D) ≤ RingHom.ker φ := by
    intro c hc
    obtain ⟨⟨t, ht⟩, htc⟩ := (IsLocalization.map_eq_zero_iff q'.primeCompl D c).mp hc
    have h1 : φ t * φ c = 0 := by rw [← map_mul, htc, map_zero]
    have hPhiTNe : φ t ≠ 0 := fun h => ht (by
      change φ t ∈ q.asIdeal
      rw [h]
      exact q.asIdeal.zero_mem)
    exact (mul_eq_zero.mp h1).resolve_left hPhiTNe
  have hKerUnder : (RingHom.ker (algebraMap (ChartQuotient k A) D)).under R =
      (RingHom.ker φ).under R := by
    rw [chart_kernel_under_eq_bot k A hBasis36]
    exact le_bot_iff.mp ((Ideal.comap_mono hle).trans (chart_kernel_under_eq_bot k A hBasis36).le)
  have hEqKer := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) _ _ hle hKerUnder
  let e := RingHom.quotientKerEquivOfSurjective (chartQuotientToAdjoin_surjective k A)
  let quotLift : ChartQuotient k A ⧸ RingHom.ker φ →+* D :=
    Ideal.Quotient.lift _ (algebraMap (ChartQuotient k A) D) fun c hc => by
      rw [← hEqKer] at hc
      exact hc
  let g : Algebra.adjoin k (Set.range A.x) →+* D := quotLift.comp e.symm.toRingHom
  have hg : ∀ c, g (φ c) = algebraMap (ChartQuotient k A) D c := by
    intro c
    have : e.symm (φ c) = Ideal.Quotient.mk _ c := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    change quotLift (e.symm (φ c)) = _
    rw [this]
    rfl
  let : Algebra (Algebra.adjoin k (Set.range A.x)) D := g.toAlgebra
  have hloc : IsLocalization q.asIdeal.primeCompl D := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      obtain ⟨c, rfl⟩ := chartQuotientToAdjoin_surjective k A b
      change IsUnit (g (φ c))
      rw [hg]
      exact IsLocalization.map_units D (⟨c, hb⟩ : q'.primeCompl)
    · intro d
      obtain ⟨⟨c, t⟩, hd⟩ := IsLocalization.surj q'.primeCompl d
      refine ⟨⟨φ c, ⟨φ t, t.2⟩⟩, ?_⟩
      change d * g (φ t) = g (φ c)
      rw [hg, hg]
      exact hd
    · intro qElem hElem h
      obtain ⟨c1, rfl⟩ := chartQuotientToAdjoin_surjective k A qElem
      obtain ⟨c2, rfl⟩ := chartQuotientToAdjoin_surjective k A hElem
      change g (φ c1) = g (φ c2) at h
      rw [hg, hg] at h
      obtain ⟨⟨t, ht⟩, htc⟩ := IsLocalization.exists_of_eq (M := q'.primeCompl) h
      exact ⟨⟨φ t, ht⟩, by simpa using congrArg φ htc⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.asIdeal.primeCompl D (Localization.AtPrime q.asIdeal)).toRingEquiv

end Quotient

end JacobianChart

end ArithmeticCore.V.SchemeSetting2
