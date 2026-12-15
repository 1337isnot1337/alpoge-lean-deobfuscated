/- Reading edition
Develops linear matrix substitution in multihomogeneous polynomials, proving identity,
composition, scaling, preservation of multidegree, a weighted-homogeneity criterion, and
Leibniz-type formulas for partial derivatives and coefficient derivations.
-/

import P.Varieties.A.AlternatingMultiformsAndReduction

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.ActionLemmas2
open MvPolynomial
variable {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (g h Y : Matrix (Fin N) (Fin N) A) (F : MultiForm s N A)
theorem one2 : linearSubst4 1 F = F := by
  have : (fun q => ∑ j, C ((1 : Matrix (Fin N) (Fin N) A) q.2 j) * X (q.1, j) : CoordIndex s N → MultiForm s N A) = X := funext fun i => by
    simp [Matrix.one_apply, apply_ite C]
  rw [linearSubst4, this, aeval_X_left_apply]
theorem mul : linearSubst4 h (linearSubst4 g F) = linearSubst4 (g * h) F := by
  rw [linearSubst4, linearSubst4, linearSubst4, comp_aeval_apply]
  refine congrArg (aeval · F) (funext fun i => ?_)
  simp only [map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm
theorem subst_C_mul (a : A) : linearSubst4 g (C a * F) = C a * linearSubst4 g F := by rw [linearSubst4, linearSubst4, map_mul, algHom_C, algebraMap_eq]
theorem mem_multiDegreeSupport_iff {α : CoordIndex s N →₀ ℕ} : α ∈ multiDegreeSupport s N d ↔ ∀ l, ∑ i, α (l, i) = d := by
  rw [multiDegreeSupport, Finset.mem_filter, Finset.mem_finsuppAntidiag]
  refine and_iff_right_of_imp fun e => ⟨?_, Finset.subset_univ _⟩
  rw [Fintype.sum_prod_type]
  simp [e]
def wt (l : Fin (s + 1)) (q : CoordIndex s N) : ℕ := if q.1 = l then 1 else 0
theorem weight_blockDegree_eq_sum (l : Fin (s + 1)) (α : CoordIndex s N →₀ ℕ) : Finsupp.weight (wt l) α = ∑ i, α (l, i) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype α (fun i c => c • wt l i) fun _ => zero_smul _ _, Fintype.sum_prod_type, Finset.sum_comm]
  simp [wt]
variable {F} in
theorem isMultihomogeneous_iff_weighted : IsMultihomogeneous d F ↔ ∀ l, F.IsWeightedHomogeneous (wt l) d :=
  ⟨fun H l α n => (weight_blockDegree_eq_sum l α).trans (mem_multiDegreeSupport_iff.1 (H (mem_support_iff.2 n)) l), fun H α n => mem_multiDegreeSupport_iff.2 fun l => (weight_blockDegree_eq_sum l α).symm.trans (H l (mem_support_iff.1 n))⟩
variable {F} in
theorem isHomogeneous_of_multihomogeneous (H : IsMultihomogeneous d F) : F.IsHomogeneous ((s + 1) * d) := fun α n => by
  have := (Finset.mem_finsuppAntidiag.1 (Finset.mem_filter.1 (H (mem_support_iff.2 n))).1).1
  exact (DFunLike.congr_fun Finsupp.degree_eq_weight_one α).symm.trans ((Finsupp.degree_eq_sum α).trans this)
theorem hom (H : IsMultihomogeneous d F) : IsMultihomogeneous d (linearSubst4 g F) := isMultihomogeneous_iff_weighted.2 fun l => by
  rw [linearSubst4, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun α n => ?_
  rw [← isMultihomogeneous_iff_weighted.1 H l (mem_support_iff.1 n), Finsupp.weight_apply]
  exact IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun q _ => IsWeightedHomogeneous.pow
    (IsWeightedHomogeneous.sum _ _ (wt l q) fun j _ => IsWeightedHomogeneous.C_mul (isWeightedHomogeneous_X A (wt l) (q.1, j)) _) _) _
theorem linearSubst_smul_of_isHomogeneous (a : A) (H : F.IsHomogeneous d) : linearSubst4 (a • g) F = C (a ^ d) * linearSubst4 g F := by
  have e : ∀ q : CoordIndex s N, ∑ j, C ((a • g) q.2 j) * X (q.1, j) = C a * ∑ j, C (g q.2 j) * (X (q.1, j) : MultiForm s N A) := fun i => by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  rw [linearSubst4, linearSubst4, aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  simp only [e, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← H.degree_eq_sum_deg_support q, map_pow]
  ring
theorem eulerOperator_one_of_isHomogeneous (H : F.IsHomogeneous d) : matrixAction2 1 F = C (d : A) * F := by
  have := H.sum_X_mul_pderiv
  rw [Fintype.sum_prod_type, nsmul_eq_mul] at this
  rw [map_natCast, ← this, matrixAction2]
  simp [Matrix.one_apply, apply_ite C]
theorem coeff_eq4 (x : multiDegreeSupport s N d → A) (α : multiDegreeSupport s N d) : (ofCoeffs2 x).coeff α.1 = x α := by
  rw [ofCoeffs2, coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, ite_eq_right fun e => o (Subtype.ext e)]) (by simp), coeff_monomial, ite_eq_left rfl]
theorem isMultihomogeneous_ofCoeffs (x : multiDegreeSupport s N d → A) : IsMultihomogeneous d (ofCoeffs2 x) := fun α n => by_contra fun o => mem_support_iff.1 n (by
  rw [ofCoeffs2, coeff_sum]
  exact Finset.sum_eq_zero fun β _ => by rw [coeff_monomial, ite_eq_right fun e : β.1 = α => o (e ▸ β.2)])
theorem ofCoeffs_coeff_of_isMultihomogeneous (H : IsMultihomogeneous d F) : ofCoeffs2 (fun α : multiDegreeSupport s N d => F.coeff α.1) = F := MvPolynomial.ext _ _ fun α => by
  by_cases o : α ∈ multiDegreeSupport s N d
  · exact coeff_eq4 _ ⟨α, o⟩
  · have p : α ∉ (ofCoeffs2 fun α : multiDegreeSupport s N d => F.coeff α.1).support := Finset.notMem_mono (isMultihomogeneous_ofCoeffs fun α : multiDegreeSupport s N d => F.coeff α.1) o
    have q : α ∉ F.support := Finset.notMem_mono H o
    rw [notMem_support_iff.1 p, notMem_support_iff.1 q]
theorem derivation_aeval_chain2 {δ δ₀ : MultiForm s N A → MultiForm s N A} (y : CoordIndex s N → MultiForm s N A) (a : ∀ p q, δ (p + q) = δ p + δ q)
    (m : ∀ p q, δ (p * q) = δ p * q + p * δ q) (a₀ : ∀ p q, δ₀ (p + q) = δ₀ p + δ₀ q) (m₀ : ∀ p i, δ₀ (p * X i) = δ₀ p * X i) (c : ∀ r, δ (C r) = aeval y (δ₀ (C r))) :
    δ (aeval y F) = aeval y (δ₀ F) + ∑ i, δ (y i) * aeval y (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [c]
  | add p q u v =>
    simp only [map_add, a, a₀, u, v, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i u =>
    have e : ∑ l, δ (y l) * (aeval y p * aeval y (pderiv l (X i : MultiForm s N A))) = δ (y i) * aeval y p := by
      rw [Finset.sum_eq_single i (fun l _ o => by rw [pderiv_X_of_ne o.symm, map_zero, mul_zero, mul_zero]) (by simp), pderiv_X_self, map_one, mul_one]
    simp only [map_mul, map_add, aeval_X, m, m₀, u, pderiv_mul, mul_add, Finset.sum_add_distrib, e, add_mul, Finset.sum_mul, mul_assoc]
    ring
theorem pderiv_linearSubst (l : Fin (s + 1)) (j : Fin N) : pderiv (l, j) (linearSubst4 g F) = ∑ i, C (g i j) * linearSubst4 g (pderiv (l, i) F) := by
  refine (derivation_aeval_chain2 F (δ := pderiv (l, j)) (δ₀ := fun _ => 0) _ (map_add _) (fun _ _ => pderiv_mul) (by simp) (by simp) (by simp)).trans ?_
  rw [map_zero, zero_add, Fintype.sum_prod_type, Finset.sum_eq_single l (fun l' _ o => Finset.sum_eq_zero fun i _ => ?_) (by simp)]
  · refine Finset.sum_congr rfl fun i _ => congrArg (· * linearSubst4 g (pderiv (l, i) F)) (show pderiv (l, j) (∑ b, C (g i b) * X (l, b) : MultiForm s N A) = C (g i j) from ?_)
    rw [map_sum, Finset.sum_eq_single j (fun l _ o => by rw [pderiv_C_mul, pderiv_X_of_ne fun e => o (congrArg Prod.snd e), mul_zero]) (by simp), pderiv_C_mul, pderiv_X_self, mul_one]
  · rw [map_sum, Finset.sum_eq_zero fun b _ => by rw [pderiv_C_mul, pderiv_X_of_ne fun e => o (congrArg Prod.fst e), mul_zero], zero_mul]
theorem map_compat (f : A →+* B) : map f (linearSubst4 g F) = linearSubst4 (g.map f) (map f F) := by
  rw [linearSubst4, linearSubst4, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]
  exact congrArg (bind₁ · (map f F)) (funext fun i => by simp)
theorem map_eulerOperator (f : A →+* B) : map f (matrixAction2 Y F) = matrixAction2 (Y.map f) (map f F) := by
  simp only [matrixAction2, map_sum, map_mul, map_C, map_X, pderiv_map, Matrix.map_apply]
theorem coeffMatrix_map3 (f : A →+* B) (I : Fin N × Fin N → CoordIndex s N →₀ ℕ) : jacobianCoeffMatrix I (map f F) = (jacobianCoeffMatrix I F).map f := Matrix.ext fun q r => by
  simp only [jacobianCoeffMatrix, Matrix.map_apply, Matrix.of_apply, ← coeff_map, map_sum, map_mul, map_X, pderiv_map]
theorem coeffEval_map2 (f : A →+* B) (φ : MvPolynomial (CoordIndex s N →₀ ℕ) ℤ) : coeffEval (map f F) φ = f (coeffEval F φ) := by
  rw [coeffEval, coeffEval, map_eval₂Hom, RingHom.ext_int (f.comp _) (Int.castRingHom B)]
  simp only [coeff_map]
theorem co (I : Fin N × Fin N → CoordIndex s N →₀ ℕ) (q : Fin N × Fin N) : (matrixAction2 Y F).coeff (I q) = ∑ r, jacobianCoeffMatrix I F q r * Y r.1 r.2 := by
  simp only [matrixAction2, jacobianCoeffMatrix, Matrix.of_apply, Fintype.sum_prod_type, coeff_sum, coeff_C_mul, mul_comm (Y _ _), Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
theorem sub2 (S : Subring A) (a : ∀ α, F.coeff α ∈ S) (b : ∀ i j, g i j ∈ S) (α : CoordIndex s N →₀ ℕ) : (linearSubst4 g F).coeff α ∈ S := by
  obtain ⟨F₀, rfl⟩ : F ∈ Set.range (map S.subtype) := mem_range_map_iff_coeffs_subset.2 fun x m => by
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 m
    exact ⟨⟨_, a β⟩, rfl⟩
  have := map_compat (Matrix.of fun i j => (⟨g i j, b i j⟩ : S)) F₀ S.subtype
  rw [show linearSubst4 g (map S.subtype F₀) = _ from this.symm, coeff_map]
  exact Subtype.property _
theorem ac : matrixAction2 Y (linearSubst4 g F) = ∑ l, ∑ i, ∑ b, C ((g * Y) i b) * (X (l, b) * linearSubst4 g (pderiv (l, i) F)) := Finset.sum_congr rfl fun l _ => by
  simp only [pderiv_linearSubst, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i b => ∑ a, C (g i a) * C (Y a b) * (X (l, b) * linearSubst4 g (pderiv (l, i) F)))]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_)
  ring
theorem subst_arithmeticAction : linearSubst4 g (matrixAction2 Y F) = ∑ l, ∑ i, ∑ b, C ((Y * g) i b) * (X (l, b) * linearSubst4 g (pderiv (l, i) F)) := by
  simp only [linearSubst4, matrixAction2, map_sum, map_mul, aeval_X, algHom_C, algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
variable {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A)
theorem coeff_derivCoeffs2 (α : CoordIndex s N →₀ ℕ) : (derivCoeffs2 D F).coeff α = D (F.coeff α) := by
  rw [derivCoeffs2, coeff_sum, Finset.sum_eq_single α (fun β _ o => by rw [coeff_monomial, ite_eq_right o]) fun o => by rw [notMem_support_iff.1 o, map_zero, map_zero]; rfl,
    coeff_monomial, ite_eq_left rfl]
theorem coeff_add9 (p q : MultiForm s N A) (α : CoordIndex s N →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α := by simp
theorem shiftDerivation {Δ : MultiForm s N A → MultiForm s N A} (H : ∀ p α, (Δ p).coeff α = D (p.coeff α)) :
    Δ (linearSubst4 g F) = linearSubst4 g (Δ F) + ∑ l, ∑ i, ∑ j, C (D (g i j)) * (X (l, j) * linearSubst4 g (pderiv (l, i) F)) := by
  have a : ∀ p q, Δ (p + q) = Δ p + Δ q := fun p q => MvPolynomial.ext _ _ fun α => by rw [coeff_add9, H, H, H, coeff_add9, map_add]
  have m : ∀ p q, Δ (p * q) = Δ p * q + p * Δ q := fun p q => MvPolynomial.ext _ _ fun α => by
    simp only [coeff_add9, H, coeff_mul, map_sum, D.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hMonomial : ∀ β r, Δ (monomial β r) = monomial β (D r) := fun β r => MvPolynomial.ext _ _ fun α => by
    rw [H, coeff_monomial, coeff_monomial, apply_ite D, map_zero]
  have x : ∀ i, Δ (X i) = 0 := fun i => (hMonomial _ 1).trans (by rw [D.map_one_eq_zero, map_zero])
  have c : ∀ r, Δ (C r) = C (D r) := hMonomial 0
  refine (derivation_aeval_chain2 F _ a m a (fun p i => by rw [m, x, mul_zero, add_zero]) fun r => by rw [c, algHom_C, algebraMap_eq]).trans (congrArg _ ((Fintype.sum_prod_type _).trans
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_)))
  rw [show Δ (∑ j, C (g i j) * X (l, j)) = _ from map_sum (AddMonoidHom.mk' Δ a) _ _, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [AddMonoidHom.mk'_apply, m, x, c, mul_zero, add_zero, mul_assoc]
    rfl
theorem all : ActionLaws := fun _ _ _ _ F =>
  ⟨one2 F, fun g h => mul g h F, fun a g => subst_C_mul g F a, fun _ H => ⟨fun g => hom g F H, fun a g => linearSubst_smul_of_isHomogeneous g F a (isHomogeneous_of_multihomogeneous H), eulerOperator_one_of_isHomogeneous F (isHomogeneous_of_multihomogeneous H), ofCoeffs_coeff_of_isMultihomogeneous F H⟩, fun _ x => ⟨isMultihomogeneous_ofCoeffs x, coeff_eq4 x⟩,
    fun _ _ f => ⟨fun g => map_compat g F f, fun Y => map_eulerOperator Y F f, coeffMatrix_map3 F f, coeffEval_map2 F f, fun _ H => (support_map_subset f F).trans H⟩, fun Y => co Y F,
    fun g Y => by rw [ac, subst_arithmeticAction, Units.inv_mul_cancel_right], fun S g => sub2 g F S, fun _ _ _ D => ⟨coeff_derivCoeffs2 F D, fun _ H α n => H (mem_support_iff.2 fun e => mem_support_iff.1 n (by rw [coeff_derivCoeffs2, e, map_zero])),
      fun g => shiftDerivation g F D fun p => coeff_derivCoeffs2 p D, fun g => by rw [shiftDerivation g.val F D fun p => coeff_derivCoeffs2 p D, ac, Units.mul_inv_cancel_left]; rfl⟩⟩
end ProjectiveVarieties2.ActionLemmas2
