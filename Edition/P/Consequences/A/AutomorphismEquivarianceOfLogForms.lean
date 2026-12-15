/- Reading edition
Proves surjectivity of derivation conjugation, equivariance of logarithmic derivative
values and invariance of translation stabilizers under automorphisms preserving
specialization sets.
-/

module
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.U.UltraproductGenericPoints
public import P.Consequences.U.UltraproductTwistedPeriodTransfer
public import P.Consequences.C.CommonPeriodsForAlgebraicElements
public import P.Consequences.L.LinearAnnihilatorsAndSolutionDescent
public import P.Consequences.C.CompanionMatrixInvertibility

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ArithmeticPeriodReduction
open MvPolynomial

section
variable (S : ProductCompatibility) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def conj (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) : Derivation S.E L L where
  toFun x := s (D (s.symm x))
  map_add' x y := by simp
  map_smul' c x := by
    have hc : s.symm (algebraMap S.E L c) = algebraMap S.E L (σ.symm c) := by
      apply s.injective
      rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    simp only [Algebra.smul_def, map_mul, hc, RingHom.id_apply]
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, hs, RingEquiv.apply_symm_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      RingEquiv.apply_symm_apply]

theorem conj_apply2 (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) (x : L) : conj S s σ hs D x = s (D (s.symm x)) := rfl

theorem conj_surjective (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) :
    Function.Surjective (conj S s σ hs) := by
  have hs' : ∀ a, s.symm (algebraMap S.E L a) = algebraMap S.E L (σ.symm a) := fun a => by
    apply s.injective
    rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  intro D
  refine ⟨conj S s.symm σ.symm hs' D, ?_⟩
  ext x
  simp [conj_apply2]

theorem logDerivative_eq_sum (D : Derivation S.E L L) (P : S.G.RationalPoint2 L) (a : Fin S.ω.g) :
    S.logDerivative D P a = ∑ l, aeval (P.normalizedRep S.homogeneous) (S.ω.c a (P.chart2 S.homogeneous) l) *
      D (P.normalizedRep S.homogeneous l) := by
  simp only [ProductCompatibility.logDerivative]
  rw [S.G.sum_term_eq_triple_form S.homogeneous a _ (P.normalized_rep_spec S.homogeneous).2 (P.normalized_rep_spec S.homogeneous).1]
  rfl

theorem logDerivative_add_derivation (D D' : Derivation S.E L L) (P : S.G.RationalPoint2 L) :
    S.logDerivative (D + D') P = S.logDerivative D P + S.logDerivative D' P := by
  funext a
  simp only [logDerivative_eq_sum, Pi.add_apply, Derivation.coe_add, mul_add, Finset.sum_add_distrib]

theorem logDerivative_smul_derivation (c : L) (D : Derivation S.E L L) (P : S.G.RationalPoint2 L) :
    S.logDerivative (c • D) P = c • S.logDerivative D P := by
  funext a
  simp only [logDerivative_eq_sum, Pi.smul_apply, Derivation.coe_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

def logDerivativeLinearMap (P : S.G.RationalPoint2 L) : Derivation S.E L L →ₗ[L] (Fin S.ω.g → L) where
  toFun D := S.logDerivative D P
  map_add' D D' := logDerivative_add_derivation S D D' P
  map_smul' c D := logDerivative_smul_derivation S c D P

theorem log_derivative_conj_map (s : L ≃ₐ[S.k] L) (σ : S.E ≃+* S.E)
    (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) (D : Derivation S.E L L) (Q : S.G.RationalPoint2 L)
    (a : Fin S.ω.g) :
    S.logDerivative (conj S s.toRingEquiv σ hs D) (S.G.map S.homogeneous (s : L →ₐ[S.k] L) Q) a =
      s (S.logDerivative D Q a) := by
  simp only [ProductCompatibility.logDerivative]
  exact S.G.invariant_form_map S.homogeneous (s : L →ₐ[S.k] L) a _ _ (fun t => by
    simp [conj_apply2]) Q

end

theorem ring_equiv_pow_apply_eq_iterate {E : Type} [Field E] (σ : E ≃+* E) (j : ℕ) (a : E) : (σ ^ j) a = σ^[j] a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => rw [pow_succ, Function.iterate_succ_apply, ← ih]; rfl

theorem mem_stabilizer_iff_arithmetic_action (S : ProductCompatibility) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (P : S.G.RationalPoint2 K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E))
    (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.specialisations P ↔ S.act2 τ p ∈ S.specialisations P) {σ : S.E ≃ₐ[S.k] S.E} (hσ : σ ∈ Γ)
    (b : S.G.RationalPoint2 S.E) : b ∈ S.specialisationStabilizer P ↔ S.act2 σ b ∈ S.specialisationStabilizer P := by
  have hinv : ∀ τ ∈ Γ, ∀ b, b ∈ S.specialisationStabilizer P → S.act2 τ b ∈ S.specialisationStabilizer P := by
    intro τ hτ b hb
    rw [S.mem_stabilizer_iff2] at hb ⊢
    intro p hp
    have h1 : S.act2 τ (S.act2 τ⁻¹ p) = p := by
      rw [← Module.End.mul_apply, ← S.arithmeticAction_mul_apply, mul_inv_cancel, S.arithmeticAction_one_apply, Module.End.one_apply]
    have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
    rw [← h1, ← map_add]
    exact (hΓ τ hτ _).1 h2
  refine ⟨hinv σ hσ b, fun h => ?_⟩
  have := hinv σ⁻¹ (inv_mem hσ) _ h
  rwa [← Module.End.mul_apply, ← S.arithmeticAction_mul_apply, inv_mul_cancel, S.arithmeticAction_one_apply, Module.End.one_apply] at this

theorem assemble_automorphism_equivariance : ArithmeticPeriodReduction := by
  intro hGen hSub hUsesSteps hGenus hGerm hCurveAux S K _ _ _ _ P hP
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₀, hF₀, hF0Aux, -⟩ := hGen S K P
  obtain ⟨m, p, e, lam, -, hN, hBasisSpec⟩ := S.exists_derivation_value_basis P
  set C : Set S.E := Set.range fun idx : Fin p × Fin S.ω.g => lam idx.1 idx.2 with hC
  haveI : Finite C := Set.finite_range _ |>.to_subtype
  haveI : FiniteDimensional S.k (IntermediateField.adjoin S.k C) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨F₀ ⊔ IntermediateField.adjoin S.k C, inferInstance, ?_⟩
  intro σ hσ Φ hΦ A hA hSigmaFix
  have hSigmaFixes : ∀ x ∈ F₀ ⊔ IntermediateField.adjoin S.k C, σ x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ
  have hSigmaMemFix : σ ∈ F₀.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hSigmaFixes x (le_sup_left (a := F₀) hx)
  have hLamFixed : ∀ b a, σ (lam b a) = lam b a := fun b a =>
    hSigmaFixes _ (le_sup_right (a := F₀) (IntermediateField.subset_adjoin S.k C ⟨(b, a), rfl⟩))
  have hstab := mem_stabilizer_iff_arithmetic_action S P _ hF0Aux hSigmaMemFix
  obtain ⟨Ψ, hn, h0, hΨ⟩ := exists_poly_constCoeff_ne_zero_preserving_mem (S.act2 σ) (S.specialisationStabilizer P) hstab hΦ
  obtain ⟨𝒰, hFamilySpec13, hFamilyAux20⟩ := exists_ultrafilter_of_dominated S P hA.2
  obtain ⟨L, _, _, _, _, g, γ, hgs, hg, hγ, hloc, hLocEq⟩ := hGerm S (S.G.RationalPoint2 S.E) 𝒰
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  obtain ⟨s, hsg, hsAlg⟩ := hLocEq σ
  have hStepEq : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a) := by
    intro a
    have := hsg (algebraMap S.E _ a)
    rw [AlgHom.commutes] at this
    have h2 : (fun i => σ ((algebraMap S.E (S.G.RationalPoint2 S.E → S.E)) a i)) = algebraMap S.E _ (σ a) := by
      funext i
      simp
    rw [this, h2, AlgHom.commutes]
  have hz := fun t {q} {e} (hq : MvPolynomial.IsHomogeneous q e) => aeval_ultraproduct_eq_zero_iff S 𝒰 g hg γ hγ t hq
  set ξ := γ id with hξ
  have hSpecPXi : P.Specialises2 S.E ξ := by
    intro q e hq h0
    rw [hz id hq]
    filter_upwards [hFamilySpec13] with t ht
    exact hA.1 ht q e hq h0
  have hSpecXiP : ξ.Specialises2 S.E P := by
    intro q e hq h0
    by_contra hNonzero
    rw [hz id hq] at h0
    obtain ⟨t, h1, h2⟩ := (h0.and (hFamilyAux20 q e hq hNonzero)).exists
    exact h2 h1
  have hDominated : ∀ B ∈ 𝒰, S.zariskiDominated (A ∩ B) P := by
    intro B hB q e hq h0
    refine hSpecXiP q e hq ((hz id hq).2 ?_)
    filter_upwards [Filter.inter_mem hFamilySpec13 hB] with t ht
    exact h0 t ht
  have hUltraMap : ∀ (u : S.G.RationalPoint2 S.E → S.G.RationalPoint2 S.E) (X : Set (S.G.RationalPoint2 S.E)), (∀ᶠ t in (𝒰 : Filter _), u t ∈ X) →
      S.zariskiDominated X (γ u) := by
    intro u X hu q e hq h0
    rw [hz u hq]
    filter_upwards [hu] with t ht using h0 _ ht
  obtain ⟨f, hfSpec⟩ := ProductCompatibility.Generates2.exists_algHom_of_mutual_specialisation S hP hSpecPXi hSpecXiP
  let orbitPoint3 : ℕ → S.G.RationalPoint2 L := fun i => γ fun t => (S.act2 σ ^ i) t
  have hOrbitZero : orbitPoint3 0 = ξ := by
    simp only [orbitPoint3, pow_zero, Module.End.one_apply]
    rfl
  have hOrbitSucc : ∀ i, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (orbitPoint3 i) = orbitPoint3 (i + 1) := by
    intro i
    simp only [orbitPoint3]
    rw [hsAlg]
    congr 1
    funext t
    rw [pow_succ', Module.End.mul_apply]
  have hLogDerivAux : ∀ b (v : Fin S.ω.g → S.E), (∃ D, S.logDerivative D P = fun a => algebraMap S.E K (v a)) →
      ∑ a, lam b a * v a = 0 := by
    intro b v hWitness
    have h1 := (hN v).1 hWitness
    have := (hBasisSpec S.E v).2 (by simpa using h1) b
    simpa [smul_eq_mul] using this
  have hrel : ∀ (D : Derivation S.E L L) b, ∑ i ∈ Finset.range (Ψ.natDegree + 1),
      (Ψ.coeff i : L) * ∑ a, lam b a • S.logDerivative D (orbitPoint3 i) a = 0 := by
    intro D b
    have hDomGamma : S.zariskiDominated (S.specialisationStabilizer P : Set _) (γ fun t => Polynomial.aeval (S.act2 σ) Ψ t) :=
      hUltraMap _ _ (by filter_upwards [hFamilySpec13] with t ht using hΨ t (hSigmaFix t ht))
    have hStepAux := hUsesSteps S K L P _ hP hDomGamma (lam b) (hLogDerivAux b) D
    have hsum : (γ fun t => Polynomial.aeval (S.act2 σ) Ψ t) =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • orbitPoint3 i := by
      have : (fun t => Polynomial.aeval (S.act2 σ) Ψ t) =
          ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • fun t => (S.act2 σ ^ i) t := by
        funext t
        simp [Polynomial.aeval_eq_sum_range, Finset.sum_apply, LinearMap.sum_apply]
      rw [this, map_sum]
      simp only [map_zsmul, orbitPoint3]
    rw [hsum] at hStepAux
    have hWitness : ∀ a, S.logDerivative D (∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • orbitPoint3 i) a =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), (Ψ.coeff i : L) * S.logDerivative D (orbitPoint3 i) a := by
      intro a
      simp only [ProductCompatibility.logDerivative, map_sum, map_zsmul, zsmul_eq_mul]
    simp only [hWitness, Finset.smul_sum, Finset.mul_sum] at hStepAux ⊢
    rw [Finset.sum_comm] at hStepAux
    rw [← hStepAux]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Algebra.smul_def]
    ring
  let W : Derivation S.E L L →ₗ[L] (Fin Ψ.natDegree × Fin p → L) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.logDerivative D (orbitPoint3 ib.1) a
      map_add' := fun D D' => by
        funext ib
        simp only [logDerivative_add_derivation, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [logDerivative_smul_derivation, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  set sRing : L ≃+* L := s.toRingEquiv with hsAux2
  set σR : S.E ≃+* S.E := σ.toRingEquiv with hSigmaMemR
  have hSRingComm : ∀ a, sRing (algebraMap S.E L a) = algebraMap S.E L (σR a) := hStepEq
  have hSLinear : ∀ b a (x : L), s (lam b a • x) = lam b a • s x := by
    intro b a x
    rw [Algebra.smul_def, map_mul, hStepEq, hLamFixed, ← Algebra.smul_def]
  have hvs : ∀ D i a, s (S.logDerivative D (orbitPoint3 i) a) = S.logDerivative (conj S sRing σR hSRingComm D) (orbitPoint3 (i + 1)) a := by
    intro D i a
    rw [← hOrbitSucc, log_derivative_conj_map S s σR hStepEq]
  have hSW : ∀ D, (fun ib => s (W D ib)) =
      ((companionBlockMatrix Ψ p).map (algebraMap ℚ L)).mulVec (W (conj S sRing σR hSRingComm D)) := by
    intro D
    funext ib
    rw [companionMatrix_mulVec_apply]
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, map_sum, hSLinear, hvs]
    split_ifs with h
    · rfl
    · have hi : (ib.1 : ℕ) + 1 = Ψ.natDegree := by omega
      have hr := hrel (conj S sRing σR hSRingComm D) ib.2
      rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun i => (Ψ.coeff i : L) *
        ∑ a, lam ib.2 a • S.logDerivative (conj S sRing σR hSRingComm D) (orbitPoint3 i) a), Polynomial.coeff_natDegree] at hr
      have hlead : (Ψ.leadingCoeff : L) ≠ 0 := by
        have : Ψ ≠ 0 := by
          rintro rfl
          simp at hn
        exact_mod_cast Polynomial.leadingCoeff_ne_zero.2 this
      rw [hi, eq_div_iff hlead]
      linear_combination hr
  have hT : ∀ v ∈ LinearMap.range W, ∃ u ∈ LinearMap.range W,
      (fun i => sRing (v i)) = ((companionBlockMatrix Ψ p).map (algebraMap ℚ L)).mulVec u := by
    rintro v ⟨D, rfl⟩
    exact ⟨W (conj S sRing σR hSRingComm D), ⟨_, rfl⟩, hSW D⟩
  have hPeriodic : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ σR^[j] a = a := fun a => periodic_of_algebraic_extension σ a
  have hE := hCurveAux S.E σR (fun a => by
    obtain ⟨j, hj, h⟩ := hPeriodic a
    exact ⟨j, hj, by rw [ring_equiv_pow_apply_eq_iterate]; exact h⟩) (Fin Ψ.natDegree × Fin p) (companionBlockMatrix Ψ p)
    (isUnit_companionMatrix p h0)
  obtain ⟨j, hj, hIterEq⟩ := periodic_invariance_of_ultraproduct σR (companionBlockMatrix Ψ p) hE 𝒰 g hgs hg sRing hsg
  obtain ⟨Y, hYAux2, hYSpec⟩ := hGenus S L Ψ.natDegree p (fun i => orbitPoint3 i) lam
  have hIterFixesY : ∀ y ∈ Y, sRing^[j] y = y := by
    intro y hy
    rw [← ring_equiv_pow_apply_eq_iterate]
    refine hYAux2 (sRing ^ j) (fun D => ?_) y hy
    obtain ⟨D', hD'⟩ := hIterEq _ hT (W D) ⟨D, rfl⟩
    refine ⟨D', ?_⟩
    funext i
    rw [ring_equiv_pow_apply_eq_iterate]
    exact (congrFun hD' i).symm
  have hDerivAux : ∀ (D : Derivation S.E L L) (v : Fin p → S.E),
      (∀ b, ∑ a, lam b a • S.logDerivative D ξ a = algebraMap S.E L (v b)) → ∀ b, v b = 0 := by
    intro D v hWitness b
    obtain ⟨u', hu'⟩ := exists_solution_of_extension_solution lam v (S.logDerivative D ξ) hWitness
    have hk : ∀ b, ∑ a, lam b a • (fun a => S.logDerivative D ξ a - algebraMap S.E L (u' a)) a = 0 := by
      intro b
      have h1 : ∑ a, lam b a • algebraMap S.E L (u' a) = algebraMap S.E L (v b) := by
        rw [← hu' b, map_sum]
        simp only [Algebra.smul_def, map_mul]
      simp only [smul_sub, Finset.sum_sub_distrib, hWitness b, h1, sub_self]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 ((hBasisSpec L _).1 hk)
    have hExistsDeriv : ∀ i, ∃ deriv7 : Derivation S.E L L, S.logDerivative deriv7 ξ = fun a => algebraMap S.E L (e i a) := by
      intro i
      rw [← hfSpec]
      exact (S.exists_derivation_map_iff f P (e i)).2 ((hN (e i)).2 (Submodule.subset_span ⟨i, rfl⟩))
    choose deriv7 hNondeg4 using hExistsDeriv
    have hconst : S.logDerivative (D - ∑ i, c i • deriv7 i) (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
        fun a => algebraMap S.E L (u' a) := by
      rw [hfSpec]
      change logDerivativeLinearMap S ξ (D - ∑ i, c i • deriv7 i) = _
      rw [map_sub, map_sum]
      simp only [map_smul]
      change S.logDerivative D ξ - ∑ i, c i • S.logDerivative (deriv7 i) ξ = _
      simp only [hNondeg4]
      rw [hc]
      funext a
      simp
    have hConst := (hN u').1 ((S.exists_derivation_map_iff f P u').1 ⟨_, hconst⟩)
    have := (hBasisSpec S.E u').2 (by simpa using hConst) b
    rw [← hu' b]
    simpa [smul_eq_mul] using this
  have hpos : 0 < Ψ.natDegree := hn
  let i0 : Fin Ψ.natDegree := ⟨0, hpos⟩
  have hμ : ∀ b, ∀ v : Fin Ψ.natDegree × Fin p → S.E, (∃ D, W D = fun i => algebraMap S.E L (v i)) →
      ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i * v i = 0 := by
    rintro b v ⟨D, hD⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine hDerivAux D (fun b' => v (i0, b')) (fun b' => ?_) b
    have := congrFun hD (i0, b')
    change ∑ a, lam b' a • S.logDerivative D (orbitPoint3 0) a = _ at this
    rwa [hOrbitZero] at this
  choose weightBound9 tb yb halg hrep using fun b => hYSpec _ (hμ b)
  have hw0 : ∀ b D, ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i • W D i =
      ∑ a, lam b a • S.logDerivative D ξ a := by
    intro b D
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change ∑ a, lam b a • S.logDerivative D (orbitPoint3 0) a = _
    rw [hOrbitZero]
  have hr : ∀ b D, ∑ a, lam b a • S.logDerivative D ξ a = ∑ k, tb b k * D (yb b k) :=
    fun b D => (hw0 b D).symm.trans (hrep b D)
  let Z : Finset L := Finset.univ.biUnion fun b => Finset.univ.image (tb b) ∪ Finset.univ.image (yb b)
  obtain ⟨J, hJAux, hJSpec⟩ := exists_common_period_of_algebraic σR hPeriodic sRing hSRingComm Y hj hIterFixesY Z (by
    intro z hz
    simp only [Z, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨b, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ := hz
    · exact (halg b k).1
    · exact (halg b k).2)
  have ht : ∀ b k, sRing^[J] (tb b k) = tb b k := fun b k => hJSpec _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have hy : ∀ b k, sRing^[J] (yb b k) = yb b k := fun b k => hJSpec _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have hLogDerivIter : ∀ (J : ℕ) (D : Derivation S.E L L) a,
      S.logDerivative ((conj S sRing σR hSRingComm)^[J] D) (orbitPoint3 J) a = sRing^[J] (S.logDerivative D ξ a) := by
    intro J
    induction J with
    | zero => intro D a; simp [hOrbitZero]
    | succ J ih =>
      intro D a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← hvs]
      rfl
  have hIterDeriv : ∀ (J : ℕ) (D : Derivation S.E L L) x,
      ((conj S sRing σR hSRingComm)^[J] D) (sRing^[J] x) = sRing^[J] (D x) := by
    intro J
    induction J with
    | zero => intro D x; rfl
    | succ J ih =>
      intro D x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', conj_apply2,
        RingEquiv.symm_apply_apply, ih]
  have hIterSmul : ∀ (J : ℕ) b a (x : L), sRing^[J] (lam b a • x) = lam b a • sRing^[J] x := by
    intro J b a
    induction J with
    | zero => intro x; rfl
    | succ J ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hSLinear b a _
  have hfin : ∀ b (D' : Derivation S.E L L),
      ∑ a, lam b a • S.logDerivative D' (orbitPoint3 J) a = ∑ a, lam b a • S.logDerivative D' ξ a := by
    intro b D'
    obtain ⟨D, rfl⟩ := (conj_surjective S sRing σR hSRingComm).iterate J D'
    have e1 : ∑ a, lam b a • S.logDerivative ((conj S sRing σR hSRingComm)^[J] D) (orbitPoint3 J) a =
        (sRing ^ J) (∑ a, lam b a • S.logDerivative D ξ a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hLogDerivIter, ring_equiv_pow_apply_eq_iterate, hIterSmul]
    rw [e1, hr b D, hr b, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ring_equiv_pow_apply_eq_iterate, ring_equiv_pow_apply_eq_iterate, ht, ← hIterDeriv, hy]
  set δ := γ fun t => (S.act2 σ ^ J) t - t with hδ
  have hDeltaEq : δ = orbitPoint3 J - ξ := by
    rw [hδ, ← map_sub]
    rfl
  have hDeltaProp : S.UsesStepsOf P δ := by
    intro alpha hLamEq D
    obtain ⟨c, hc⟩ := mem_row_span_of_annihilates_kernel2 lam alpha (fun v hWitness => hLamEq v ((hN v).2 (by
      have := (hBasisSpec S.E v).1 (fun b => by simpa [smul_eq_mul] using hWitness b)
      simpa using this)))
    have hsub : ∀ a, S.logDerivative D (orbitPoint3 J - ξ) a = S.logDerivative D (orbitPoint3 J) a - S.logDerivative D ξ a := fun a => by
      simp only [ProductCompatibility.logDerivative, map_sub]
    have key : ∀ Z : Fin S.ω.g → L, ∑ a, (∑ b, c b • lam b) a • Z a = ∑ b, c b • ∑ a, lam b a • Z a := by
      intro Z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    rw [hDeltaEq, hc, key]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [hsub, smul_sub, Finset.sum_sub_distrib, hfin b D, sub_self, smul_zero]
  have hSubDelta := hSub S K L P δ hP hDeltaProp
  obtain ⟨t₀, ht₀⟩ := (hloc fun t => (S.act2 σ ^ J) t - t).exists
  refine ⟨J, (S.act2 σ ^ J) t₀ - t₀, hJAux, fun t ht => hA.1 ht.1, ?_⟩
  intro q e hq h0
  exact hDominated _ (hloc fun t => (S.act2 σ ^ J) t - t) q e hq fun x hx => h0 x ⟨hx.1, hSubDelta _ hx.2 _ ht₀⟩

end ArithmeticResults.LogCotangent2.ArithmeticPeriodReduction
