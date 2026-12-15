/- Reading edition
Supplies reindexing between abstract and Fin variables, a model built from a minimal
polynomial, discriminant expansions of integral elements, denominator divisibility, and
univariate size bounds for sums and root scaling.
-/

module

public import P.AbelianHeights.I.IntegralPresentationIngredients
public import P.Arithmetic.B.BoundedModelFromDifferentialData
public import P.Arithmetic.D.DiscriminantOfPrimitiveElementModel
public import P.Arithmetic.S.SizeBoundsForModelGenerators
public import P.Arithmetic.B.BoundedGeneratorsForModelOrders

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone.IntegralPresentationExists.DiscriminantIntegralBasis

open MvPolynomial ArithmeticCore.V.Vojta Fintype ArithmeticCore.Specialization12 ModelDiscriminant

section Gauss
variable {σ : Type}

theorem minimal_denominator_dvd_coeff (n : ℕ) : ∀ (q b d : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ),
    map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b → map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c →
    0 < n → (∀ k, 0 < k → k < n → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c) → ∀ m, (n : ℤ) ∣ q.coeff m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q b d c hqc hd hn hBelowFind m
  by_cases h1 : n = 1
  · subst h1; simp
  have hp : n.minFac.Prime := Nat.minFac_prime h1
  obtain ⟨n', hn'⟩ : n.minFac ∣ n := Nat.minFac_dvd n
  set p := n.minFac with hPEq9
  have hnPos : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · rw [h, mul_zero] at hn'; omega
    · exact h
  have hnLt : n' < n := by rw [hn']; nlinarith [hp.two_le]
  haveI := Fact.mk hp
  have hinj : Function.Injective (map (algebraMap ℤ ℚ) : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ) :=
    MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
  have hMulEq : q * d = (n : MvPolynomial σ ℤ) * b := hinj (by
    rw [map_mul, map_mul, hd, map_natCast, ← hqc]; ring)
  have hφ : ∀ r' : ℤ, Int.castRingHom (ZMod p) r' = 0 ↔ (p : ℤ) ∣ r' := fun r' => by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd r' p
  have hModPZero : map (Int.castRingHom (ZMod p)) q * map (Int.castRingHom (ZMod p)) d = 0 := by
    have hp0 : ((p : MvPolynomial σ (ZMod p))) = 0 := by
      rw [← map_natCast (C : ZMod p →+* MvPolynomial σ (ZMod p)), ZMod.natCast_self, map_zero]
    rw [← map_mul, hMulEq, map_mul, map_natCast, hn', Nat.cast_mul, hp0, zero_mul, zero_mul]
  have hMapCast : map (algebraMap ℤ ℚ) (C (p : ℤ) : MvPolynomial σ ℤ) = (p : MvPolynomial σ ℚ) := by simp
  rcases mul_eq_zero.mp hModPZero with hqModZero | hdNonneg
  · obtain ⟨q', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ q).mpr hqModZero
    have hc' : map (algebraMap ℤ ℚ) q' * ((p : MvPolynomial σ ℚ) * c) = map (algebraMap ℤ ℚ) b := by
      rw [← hqc, map_mul, hMapCast]; ring
    have hd' : map (algebraMap ℤ ℚ) d = (n' : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      rw [hd, hn', Nat.cast_mul]; ring
    have hSmaller : ∀ k, 0 < k → k < n' → ∀ d' : MvPolynomial σ ℤ,
        map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * ((p : MvPolynomial σ ℚ) * c) := by
      intro k hk hMin8 d' h
      exact hBelowFind (k * p) (Nat.mul_pos hk hp.pos) (by rw [hn']; nlinarith [hp.pos]) d'
        (by rw [h, Nat.cast_mul]; ring)
    have := ih n' hnLt q' b d _ hc' hd' hnPos hSmaller m
    rw [coeff_C_mul, hn', Nat.cast_mul]
    exact mul_dvd_mul_left _ this
  · obtain ⟨d', rfl⟩ := (C_dvd_iff_map_hom_eq_zero _ _ hφ d).mpr hdNonneg
    refine absurd ?_ (hBelowFind n' hnPos hnLt d')
    have hp0 : (p : MvPolynomial σ ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ hp0
    rw [← hMapCast, ← map_mul, hd, hn', Nat.cast_mul, hMapCast]; ring

theorem exists_nat_mul_integral (q b : MvPolynomial σ ℤ) (c : MvPolynomial σ ℚ)
    (h : map (algebraMap ℤ ℚ) q * c = map (algebraMap ℤ ℚ) b) {m : σ →₀ ℕ} (hm : q.coeff m ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ (q.coeff m).natAbs ∧
      ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ d : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) d = (n : MvPolynomial σ ℚ) * c := by
    obtain ⟨N, hN, d, hd⟩ := exists_int_multiple_mvPolynomial c
    exact ⟨N, Nat.pos_of_ne_zero hN, d, hd⟩
  obtain ⟨hn, d, hd⟩ := Nat.find_spec hex
  have hBelowFind : ∀ k, 0 < k → k < Nat.find hex → ∀ d' : MvPolynomial σ ℤ,
      map (algebraMap ℤ ℚ) d' ≠ (k : MvPolynomial σ ℚ) * c :=
    fun k hk hMin8 d' h' => Nat.find_min hex hMin8 ⟨hk, d', h'⟩
  have hdvd := minimal_denominator_dvd_coeff (Nat.find hex) q b d c h hd hn hBelowFind m
  refine ⟨Nat.find hex, hn, Nat.le_of_dvd (Int.natAbs_pos.mpr hm) ?_, d, hd⟩
  simpa using Int.natAbs_dvd_natAbs.mpr hdvd

end Gauss

section TranscendenceBasisAlgSize
variable {σ τ : Type}

theorem bounded_rename48 {g : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 h f

theorem univariateCoefficientBound_map_rename {g : ℕ} (f : σ → τ) {q : Polynomial (MvPolynomial σ ℤ)} (h : UnivariateCoefficientBound g q) :
    UnivariateCoefficientBound g (q.map (rename f).toRingHom) :=
  ⟨(Polynomial.natDegree_map_le).trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact bounded_rename48 f (h.2 k)⟩

end TranscendenceBasisAlgSize

private theorem isIntegral_of_subalgebra_le2 {K : Type} [Field K] {k k' : Type} [CommRing k] [CommRing k']
    [Algebra k K] [Algebra k' K] (A : Subalgebra k K) (B : Subalgebra k' K) (hAB : ∀ z ∈ A, z ∈ B)
    {x : K} (h : IsIntegral A x) : IsIntegral B x := by
  let φ : A →+* B :=
    { toFun := fun z => ⟨z, hAB z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem is_integral_adjoin_range_of_rat {K : Type} [Field K] [CharZero K] {r : ℕ} (u : Fin r → K) {x : K}
    (h : IsIntegral (rationalAdjoin u) x) :
    IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)) x :=
  isIntegral_of_subalgebra_le2 _ _ (fun z hz => by
    have hle : rationalAdjoin u ≤ (Algebra.adjoin (gen (Empty.elim : Empty → K)) (Set.range u)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hz) h

section Model
variable (E : IndependentParameterField)

def finCoords : Fin (card E.τ) → E.K := E.y ∘ (equivFin E.τ).symm

def toFinRename : MvPolynomial E.τ ℤ →+* MvPolynomial (Fin (card E.τ)) ℤ := (rename (equivFin E.τ)).toRingHom

def fromFinRename : MvPolynomial (Fin (card E.τ)) ℤ →+* MvPolynomial E.τ ℤ := (rename (equivFin E.τ).symm).toRingHom

variable {E}

theorem aeval_to_fin_rename (p : MvPolynomial E.τ ℤ) : aeval (finCoords E) (toFinRename E p) = aeval E.y p := by
  have h : finCoords E ∘ equivFin E.τ = E.y := by funext i; simp [finCoords]
  simp only [toFinRename, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, h]

theorem aeval_from_fin_rename (p : MvPolynomial (Fin (card E.τ)) ℤ) : aeval E.y (fromFinRename E p) = aeval (finCoords E) p := by
  simp only [fromFinRename, finCoords, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]

theorem eval_map_from_fin_rename (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) (v : E.K) :
    (q.map (fromFinRename E)).eval₂ (aeval E.y).toRingHom v = q.eval₂ (aeval (finCoords E)).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => aeval_from_fin_rename p

theorem eval_map_to_fin_rename (q : Polynomial (MvPolynomial E.τ ℤ)) (v : E.K) :
    (q.map (toFinRename E)).eval₂ (aeval (finCoords E)).toRingHom v = q.eval₂ (aeval E.y).toRingHom v := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun p => aeval_to_fin_rename p

theorem from_fin_to_fin_rename (p : MvPolynomial E.τ ℤ) : fromFinRename E (toFinRename E p) = p := by
  simp [fromFinRename, toFinRename, rename_rename]

theorem to_fin_from_fin_rename (p : MvPolynomial (Fin (card E.τ)) ℤ) : toFinRename E (fromFinRename E p) = p := by
  simp [fromFinRename, toFinRename, rename_rename]

theorem map_to_fin_map_from_fin (q : Polynomial (MvPolynomial E.τ ℤ)) : (q.map (toFinRename E)).map (fromFinRename E) = q := by
  rw [Polynomial.map_map, show (fromFinRename E).comp (toFinRename E) = RingHom.id _ from RingHom.ext from_fin_to_fin_rename,
    Polynomial.map_id]

theorem map_from_fin_map_to_fin (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    (q.map (fromFinRename E)).map (toFinRename E) = q := by
  rw [Polynomial.map_map, show (toFinRename E).comp (fromFinRename E) = RingHom.id _ from RingHom.ext to_fin_from_fin_rename,
    Polynomial.map_id]

theorem minimal_poly_criterion_fin {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K}
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)
    (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) :
    q.eval₂ (aeval (finCoords E)).toRingHom Y = 0 ↔ F.map (toFinRename E) ∣ q := by
  rw [← eval_map_from_fin_rename, hF]
  constructor
  · intro h
    have := Polynomial.map_dvd (toFinRename E) h
    rwa [map_from_fin_map_to_fin] at this
  · intro h
    have := Polynomial.map_dvd (fromFinRename E) h
    rwa [map_to_fin_map_from_fin] at this

def baseVars (E : IndependentParameterField) : Fin (card E.τ) → MvPolynomial (Option E.τ) ℤ :=
  fun k => X (some ((equivFin E.τ).symm k))

theorem aeval_eval_base_vars (Y : E.K) (q : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ))
    (v : MvPolynomial (Option E.τ) ℤ) :
    aeval (fun o : Option E.τ => o.elim Y E.y) (q.eval₂ (aeval (baseVars E)).toRingHom v) =
      q.eval₂ (aeval (finCoords E)).toRingHom (aeval (fun o : Option E.τ => o.elim Y E.y) v) := by
  have h := Polynomial.hom_eval₂ q (aeval (R := ℤ) (baseVars E)).toRingHom
    (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom v
  have hc : (aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y)).toRingHom.comp
      (aeval (R := ℤ) (baseVars E)).toRingHom = (aeval (R := ℤ) (finCoords E)).toRingHom := by
    have h2 := MvPolynomial.comp_aeval (R := ℤ) (f := baseVars E)
      (φ := aeval (R := ℤ) fun o : Option E.τ => o.elim Y E.y)
    have h3 : (fun i => aeval (R := ℤ) (fun o : Option E.τ => o.elim Y E.y) (baseVars E i)) = finCoords E := by
      funext i; simp [baseVars, finCoords]
    rw [h3] at h2
    exact congrArg AlgHom.toRingHom h2
  rw [hc] at h
  exact h

end Model


section Model
variable {E : IndependentParameterField}

theorem univariateCoefficientBound_X_sub_C (i : Fin (card E.τ)) :
    UnivariateCoefficientBound 1 (Polynomial.X - Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using (polynomial_bound_properties2 (Fin (card E.τ)) (Fin (card E.τ)) 1 1 (X i : MvPolynomial (Fin (card E.τ)) ℤ) 0).2.2.2.2.1 (bounded_X i)
  · simpa using bounded_const4 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using bounded_zero (σ := Fin (card E.τ)) 1

theorem univariate_bound_X : UnivariateCoefficientBound 1 (Polynomial.X : Polynomial (MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨Polynomial.natDegree_X_le, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using bounded_zero (σ := Fin (card E.τ)) 1
  · simpa using bounded_const4 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  · simpa [Polynomial.coeff_X] using bounded_zero (σ := Fin (card E.τ)) 1

theorem univariate_bound_C_var (i : Fin (card E.τ)) :
    UnivariateCoefficientBound 1 (Polynomial.C (X i : MvPolynomial (Fin (card E.τ)) ℤ)) := by
  refine ⟨by simp, fun k => ?_⟩
  rcases k with _ | k
  · simpa using bounded_X i
  · simpa [Polynomial.coeff_C] using bounded_zero (σ := Fin (card E.τ)) 1

def modelOfMinimalPolynomial (s : ℕ) (F : Polynomial (MvPolynomial E.τ ℤ)) (Y : E.K) (hτ : card E.τ ≤ s) (hMonic61 : F.Monic)
    (hCoeffBound48 : UnivariateCoefficientBound s F)
    (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P) :
    ImportedModel (s + 1) (fun o : Option E.τ => o.elim Y E.y) where
  dim := card E.τ
  base := baseVars E
  prim := X none
  lead := 1
  eqn o := o.elim (F.map (toFinRename E)) fun j => Polynomial.X - Polynomial.C (X (equivFin E.τ j))
  minimal := F.map (toFinRename E)
  den := 1
  num o := o.elim Polynomial.X fun j => Polynomial.C (X (equivFin E.τ j))
  size := by
    have hF' : UnivariateCoefficientBound (s + 1) (F.map (toFinRename E)) :=
      univariate_bound_mono (Nat.le_succ s) (univariateCoefficientBound_map_rename _ hCoeffBound48)
    have h1 : 1 ≤ s + 1 := by omega
    refine ⟨by omega, h1, fun k => bounded_mono h1 (bounded_X _),
      bounded_mono h1 (bounded_X _), fun o => ?_, hF', bounded_mono h1 ?_⟩
    · cases o with
      | none => exact ⟨hF', univariate_bound_mono h1 univariate_bound_X⟩
      | some j => exact ⟨univariate_bound_mono h1 (univariateCoefficientBound_X_sub_C _), univariate_bound_mono h1 (univariate_bound_C_var _)⟩
    · simpa using bounded_const4 (σ := Fin (card E.τ)) (g := 1) 1 (by norm_num)
  indep := by
    have h := E.indep.comp _ (equivFin E.τ).symm.injective
    convert h using 1
    funext k; simp [baseVars]
  lead_pos := Nat.one_pos
  monic2 o := by
    cases o with
    | none => exact hMonic61.map _
    | some j => exact Polynomial.monic_X_sub_C _
  eqnEval o := by
    rw [differenceChartEquations, RingHom.mem_ker]
    erw [aeval_eval_base_vars]
    cases o with
    | none =>
      simp only [Option.elim, one_smul, aeval_X]
      rw [eval_map_to_fin_rename]
      exact (hF F).mpr dvd_rfl
    | some j => simp [finCoords]
  minimal_monic := hMonic61.map _
  minimal_dvd q := by
    rw [differenceChartEquations, RingHom.mem_ker]
    erw [aeval_eval_base_vars]
    simp only [aeval_X, Option.elim]
    exact minimal_poly_criterion_fin hF q
  den_ne_zero := one_ne_zero
  den_mul o := by
    cases o <;> simp [baseVars]

end Model


section Model
variable {E : IndependentParameterField} {s : ℕ} {F : Polynomial (MvPolynomial E.τ ℤ)} {Y : E.K} (hτ : card E.τ ≤ s) (hMonic61 : F.Monic)
  (hCoeffBound48 : UnivariateCoefficientBound s F)
  (hF : ∀ P : Polynomial (MvPolynomial E.τ ℤ), P.eval₂ (aeval E.y).toRingHom Y = 0 ↔ F ∣ P)

theorem model_coords_eq : (modelOfMinimalPolynomial s F Y hτ hMonic61 hCoeffBound48 hF).baseValues2 = finCoords E := by
  funext k; simp [ImportedModel.baseValues2, modelOfMinimalPolynomial, baseVars, finCoords] <;> rfl

theorem model_prim_value_eq : (modelOfMinimalPolynomial s F Y hτ hMonic61 hCoeffBound48 hF).primValue = Y := by
  simp [ImportedModel.primValue, modelOfMinimalPolynomial]

theorem model_discriminant_eq :
    (modelOfMinimalPolynomial s F Y hτ hMonic61 hCoeffBound48 hF).minimalResultant = toFinRename E (F.resultant F.derivative F.natDegree (F.natDegree - 1)) := by
  show (F.map (toFinRename E)).resultant (F.map (toFinRename E)).derivative (F.map (toFinRename E)).natDegree
    ((F.map (toFinRename E)).natDegree - 1) = _
  rw [Polynomial.derivative_map, hMonic61.natDegree_map, Polynomial.resultant_map_map]

end Model

section BoundedRelationMatrix
variable {E : IndependentParameterField} {ι : Type} {w : ι → E.K} {g : ℕ} (M : ImportedModel g w)

attribute [local instance] ImportedModel.polyAlgebra5 ImportedModel.fracAlgebra

theorem exists_discriminant_mul_expansion (z : gen w) (hz : IsIntegral (rationalAdjoin M.baseValues2) (z : E.K)) :
    ∃ c : Fin M.minimal.natDegree → MvPolynomial (Fin M.dim) ℚ,
      aeval M.baseValues2 (map (algebraMap ℤ ℚ) M.minimalResultant) * z = ∑ j, aeval M.baseValues2 (c j) * M.primValue ^ (j : ℕ) := by
  have h : map (algebraMap ℤ ℚ) M.minimalResultant • z ∈ Subalgebra.toSubmodule M.order :=
    M.discr_smul_mem_order (M.is_integral_of_coe hz)
  rw [M.order_eq_span_powerBasis] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  have hd := M.powerBasis_dim2
  refine ⟨fun j => c (Fin.cast hd.symm j), ?_⟩
  have hc' := congrArg (fun v : gen w => (v : E.K)) hc
  simp only [IntermediateField.coe_sum, Algebra.smul_def, IntermediateField.coe_mul, M.coe_algebra_map_eq_aeval,
    PowerBasis.coe_basis, M.powerBasis_gen2, IntermediateField.coe_pow, M.prim_elem_coe] at hc'
  rw [← hc']
  exact Fintype.sum_equiv (finCongr hd) _ _ fun j => rfl

end BoundedRelationMatrix

section MvAux
variable {σ : Type}

theorem aeval_mem_gen2 {K : Type} [Field K] [CharZero K] (u : σ → K) (p : MvPolynomial σ ℚ) : aeval u p ∈ gen u :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩)

theorem aeval_eq_nat_mul_of_map_eq {K : Type} [Field K] [CharZero K] (u : σ → K) {d : MvPolynomial σ ℤ}
    {c : MvPolynomial σ ℚ} {N : ℕ} (h : map (algebraMap ℤ ℚ) d = (N : MvPolynomial σ ℚ) * c) :
    aeval u d = N * aeval u c := by
  rw [← aeval_map_algebraMap ℚ, h, map_mul, map_natCast]

theorem univariate_bound_sum_C_mul_X_pow {g m : ℕ} (D : Fin m → MvPolynomial σ ℤ) (hD : ∀ j, Bounded2 g (D j))
    (hm : m ≤ g) : UnivariateCoefficientBound g (∑ j, Polynomial.C (D j) * Polynomial.X ^ (j : ℕ)) := by
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega), fun k => ?_⟩
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < m
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb => if_neg fun h' => hb (Fin.ext h'.symm))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
    exact hD _
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun h' => hk (by rw [h']; exact b.2)]
    exact bounded_zero g

theorem univariate_bound_scale_roots {g g' : ℕ} (W : Polynomial (MvPolynomial σ ℤ)) (n : ℕ) (hW : UnivariateCoefficientBound g W)
    (hn : ∀ k ≤ W.natDegree, n ^ k ≤ 2 ^ g') : UnivariateCoefficientBound (g + g') (W.scaleRoots (C (n : ℤ))) := by
  refine ⟨(Polynomial.natDegree_scaleRoots W _).le.trans (hW.1.trans (Nat.le_add_right g g')), fun k => ?_⟩
  rw [Polynomial.coeff_scaleRoots, ← map_pow]
  exact bounded_mul46 (hW.2 k) (bounded_const4 _ (by rw [← Nat.cast_pow, Int.natAbs_natCast]; exact hn _ (Nat.sub_le _ _)))

end MvAux

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone.IntegralPresentationExists.DiscriminantIntegralBasis
