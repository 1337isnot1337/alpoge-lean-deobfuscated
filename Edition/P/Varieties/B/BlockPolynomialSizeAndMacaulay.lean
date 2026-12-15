/- Reading edition
Defines integrality and norm blocks for coefficients and polynomials and proves closure
under arithmetic, then expresses homogeneous ideal membership via a Macaulay-type
coefficient matrix and its right inverse.
-/

import P.Varieties.M.MultihomogeneousLinearSubstitution
import P.Varieties.N.NonsingularMinorsAndIntegralMatrixLifts
import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
set_option autoImplicit false

noncomputable section
open MvPolynomial SmoothHypersurfaces2
open Fintype (card)
namespace ProjectiveVarieties2.E.KernelTestPolynomials
section
variable {K V V' J : Type} [Field K] {b k k' m : ℕ} {T : ℝ} {x y : K} {f g : MvPolynomial V K}
def BoundedAlgebraicNumber (b : ℕ) (T : ℝ) (k : ℕ) (x : K) : Prop := IsIntegral ℤ ((b : K) ^ k * x) ∧ ∀ ι : K →+* ℂ, ‖ι x‖ ≤ T ^ k
def BoundedPoly (b : ℕ) (T : ℝ) (k : ℕ) (f : MvPolynomial V K) : Prop := ∃ (I : Type) (_ : Fintype I) (α : I → V →₀ ℕ) (a : I → K),
  card I ≤ 2 ^ k ∧ (∀ i, (∀ v, α i v ≤ k) ∧ BoundedAlgebraicNumber b T k (a i)) ∧ f = ∑ i, monomial (α i) (a i)
theorem BoundedAlgebraicNumber.mul (h : BoundedAlgebraicNumber b T k x) (h' : BoundedAlgebraicNumber b T k' y) : BoundedAlgebraicNumber b T (k + k') (x * y) :=
  ⟨by rw [pow_add, mul_mul_mul_comm]; exact h.1.mul h'.1, fun ι => by
    rw [map_mul, norm_mul, pow_add]; exact mul_le_mul (h.2 ι) (h'.2 ι) (norm_nonneg _) ((norm_nonneg _).trans (h.2 ι))⟩
theorem BoundedAlgebraicNumber.size (h : BoundedAlgebraicNumber b T k x) (hbPos6 : 0 < b) (hbLe6 : b ≤ T) : Size2 (T ^ k) x :=
  ⟨⟨b ^ k, pow_pos hbPos6 k, by push_cast; gcongr, by push_cast; exact h.1⟩, h.2⟩
theorem BoundedPoly.boundedPoly_monomial {α : V →₀ ℕ} (h : ∀ v, α v ≤ k) (h' : BoundedAlgebraicNumber b T k x) : BoundedPoly b T k (monomial α x) :=
  ⟨Unit, inferInstance, fun _ => α, fun _ => x, Nat.one_le_two_pow, fun _ => ⟨h, h'⟩, by simp⟩
theorem BoundedPoly.mul (h : BoundedPoly b T k f) (h' : BoundedPoly b T k' g) : BoundedPoly b T (k + k') (f * g) := by
  obtain ⟨I, _, α, a, c, s, rfl⟩ := h
  obtain ⟨I', _, α', a', c', s', rfl⟩ := h'
  exact ⟨I × I', inferInstance, fun i => α i.1 + α' i.2, fun i => a i.1 * a' i.2, by rw [Fintype.card_prod, pow_add]; exact Nat.mul_le_mul c c',
    fun i => ⟨fun v => add_le_add ((s _).1 v) ((s' _).1 v), (s _).2.mul (s' _).2⟩, by simp only [Fintype.sum_prod_type, Finset.sum_mul_sum, monomial_mul]⟩
variable (t : 2 ≤ T)
include t
theorem BoundedAlgebraicNumber.int (n : ℤ) (h : n.natAbs ≤ 2 ^ k) : BoundedAlgebraicNumber b T k (n : K) := by
  refine ⟨((isIntegral_natCast b).pow k).mul (isIntegral_intCast n), fun ι => ?_⟩
  rw [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (Nat.cast_le.2 h).trans (by push_cast; gcongr)
theorem BoundedAlgebraicNumber.natCast_bounded {n : ℕ} (h : n ≤ k) : BoundedAlgebraicNumber b T k (n : K) := Int.cast_natCast (R := K) n ▸ BoundedAlgebraicNumber.int t n (h.trans Nat.lt_two_pow_self.le)
theorem BoundedAlgebraicNumber.one2 : BoundedAlgebraicNumber b T k (1 : K) := Int.cast_one (R := K) ▸ BoundedAlgebraicNumber.int t 1 Nat.one_le_two_pow
theorem BoundedAlgebraicNumber.up (h : BoundedAlgebraicNumber b T k x) (e : k ≤ k') : BoundedAlgebraicNumber b T k' x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le e
  exact mul_one x ▸ h.mul (BoundedAlgebraicNumber.one2 t)
theorem BoundedPoly.up (h : BoundedPoly b T k f) (e : k ≤ k') : BoundedPoly b T k' f :=
  let ⟨I, i, α, a, c, s, q⟩ := h
  ⟨I, i, α, a, c.trans (Nat.pow_le_pow_right two_pos e), fun i => ⟨fun v => ((s i).1 v).trans e, (s i).2.up t e⟩, q⟩
theorem BoundedPoly.X (v : V) (e : 1 ≤ k) : BoundedPoly b T k (X v : MvPolynomial V K) := by
  classical
  exact BoundedPoly.boundedPoly_monomial (fun w => by rw [Finsupp.single_apply]; split_ifs <;> omega) (BoundedAlgebraicNumber.one2 t)
theorem BoundedPoly.sum2 [Fintype J] {F : J → MvPolynomial V K} (c : card J ≤ 2 ^ m) (h : ∀ j, BoundedPoly b T k (F j)) : BoundedPoly b T (m + k) (∑ j, F j) := by
  choose I i α a d s q using h
  refine ⟨Σ j, I j, inferInstance, fun p => α p.1 p.2, fun p => a p.1 p.2, ?_, fun p => ⟨fun v => ((s _ _).1 v).trans le_add_self, (s _ _).2.up t le_add_self⟩,
    by rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun j _ => q j⟩
  rw [Fintype.card_sigma, pow_add]
  exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => d j).trans (Nat.mul_le_mul_right _ c)
theorem BoundedPoly.boundedPoly_prod2 (S : Finset J) {F : J → MvPolynomial V K} (h : ∀ j, BoundedPoly b T k (F j)) : BoundedPoly b T (S.card * k) (∏ j ∈ S, F j) := by
  induction S using Finset.cons_induction with
  | empty => exact BoundedPoly.boundedPoly_monomial (α := 0) (fun _ => Nat.zero_le _) (BoundedAlgebraicNumber.one2 t)
  | cons j S n ih => rw [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm]; exact (h j).mul ih
theorem BoundedPoly.shiftDerivation (h : BoundedPoly b T k f) (v : V) : BoundedPoly b T (k + k) (pderiv v f) := by
  obtain ⟨I, i, α, a, c, s, rfl⟩ := h
  exact ⟨I, i, fun i => α i - Finsupp.single v 1, fun i => a i * α i v, c.trans (Nat.pow_le_pow_right two_pos le_add_self), fun i =>
    ⟨fun w => (Nat.sub_le _ _).trans (((s i).1 w).trans le_add_self), (s i).2.mul (BoundedAlgebraicNumber.natCast_bounded t ((s i).1 v))⟩, by simp only [map_sum, pderiv_monomial]⟩
theorem BoundedPoly.sub2 [Fintype V] (h : BoundedPoly b T k f) {G : V → MvPolynomial V' K} (h' : ∀ v, BoundedPoly b T m (G v)) : BoundedPoly b T (k + (k + card V * (k * m))) (aeval G f) := by
  obtain ⟨I, i, α, a, c, s, rfl⟩ := h
  simp only [map_sum, aeval_monomial, Finsupp.prod_fintype _ _ fun v => pow_zero (G v)]
  refine BoundedPoly.sum2 t c fun i => BoundedPoly.mul (BoundedPoly.boundedPoly_monomial (α := 0) (fun _ => Nat.zero_le _) (s i).2) (BoundedPoly.boundedPoly_prod2 t _ fun v => ?_)
  simpa using (BoundedPoly.boundedPoly_prod2 t (Finset.range (α i v)) fun _ => h' v).up t (Nat.mul_le_mul_right _ ((Finset.card_range _).trans_le ((s i).1 v)))
theorem BoundedPoly.det {c : ℕ} {A : Matrix (Fin c) (Fin c) (MvPolynomial V K)} (h : ∀ i j, BoundedPoly b T k (A i j)) : BoundedPoly b T (c.factorial + (0 + c * k)) A.det := by
  rw [Matrix.det_apply']
  refine BoundedPoly.sum2 t (by rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.lt_two_pow_self.le) fun σ => BoundedPoly.mul ?_ (by simpa using BoundedPoly.boundedPoly_prod2 t Finset.univ fun i => h (σ i) i)
  rw [← map_intCast (C : K →+* MvPolynomial V K)]
  exact BoundedPoly.boundedPoly_monomial (α := 0) (fun _ => le_rfl) (BoundedAlgebraicNumber.int t _ (Int.units_natAbs _).le)
theorem BoundedPoly.coeff_eq4 (h : BoundedPoly b T k f) (β : V →₀ ℕ) : BoundedAlgebraicNumber b T (k + k) (f.coeff β) := by
  classical
  obtain ⟨I, i, α, a, c, s, rfl⟩ := h
  have z : ∀ i, BoundedAlgebraicNumber b T k ((monomial (α i) (a i)).coeff β) := fun i => by
    rw [coeff_monomial]
    split_ifs
    exacts [(s i).2, Nat.cast_zero (R := K) ▸ BoundedAlgebraicNumber.natCast_bounded t (Nat.zero_le _)]
  rw [coeff_sum]
  refine ⟨by rw [Finset.mul_sum]; exact IsIntegral.sum _ fun i _ => ((z i).up t le_add_self).1, fun ι => ?_⟩
  rw [map_sum, pow_add]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (z i).2 ι)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 c).trans (by push_cast; gcongr)) (by positivity)
theorem BoundedPoly.ev [Fintype V] (h : BoundedPoly b T k f) {z : V → K} (h' : ∀ v, BoundedAlgebraicNumber b T m (z v)) : BoundedAlgebraicNumber b T (2 * (k + (k + card V * (k * m)))) (eval z f) := by
  have q := (h.sub2 t (V' := Unit) (G := algebraMap K _ ∘ z) fun v => BoundedPoly.boundedPoly_monomial (α := 0) (fun _ => Nat.zero_le _) (h' v)).coeff_eq4 t 0
  rwa [aeval_algebraMap_apply, algebraMap_eq, coeff_zero_C, ← two_mul] at q
end

theorem card_le_of_bounded_exponents {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (S : Finset (V →₀ ℕ)) (h : ∀ α ∈ S, ∀ v, α v ≤ k) : card S ≤ (k + 1) ^ card V := by
  simpa using Fintype.card_le_of_injective (fun (α : S) (v : V) => (⟨α.1 v, Nat.lt_succ_of_le (h _ α.2 v)⟩ : Fin (k + 1)))
    fun α β e => Subtype.ext (Finsupp.ext fun v => congrArg Fin.val (congrFun e v))
theorem base_proof {K V : Type} [Field K] {u : ℕ} {H : ℝ} {F : MvPolynomial V K} (H1 : 1 ≤ H) (u1 : 1 ≤ u) (c : card F.support ≤ u) (d : ∀ α ∈ F.support, ∀ v, α v ≤ u)
    (h : ∀ α, Size2 H (F.coeff α)) : 2 ≤ (2 * H) ^ u ∧ ∃ b : ℕ, 0 < b ∧ b ≤ (2 * H) ^ u ∧ BoundedPoly b ((2 * H) ^ u) u F := by
  classical
  choose b hbPos6 hMulLe66 hLe39 using fun α => (h α).1
  have a : 2 * H ≤ (2 * H) ^ u := le_self_pow₀ (by linarith) (by omega)
  have t : 2 ≤ (2 * H) ^ u := by linarith
  refine ⟨t, ∏ α : F.support, b α, Finset.prod_pos fun α _ => hbPos6 α, ?_, F.support, inferInstance, Subtype.val, fun α => F.coeff α, c.trans Nat.lt_two_pow_self.le,
    fun α => ⟨d _ α.2, BoundedAlgebraicNumber.up t ⟨?_, fun ι => ((h α).2 ι).trans (by rw [pow_one]; linarith)⟩ u1⟩, F.as_sum.trans (Finset.sum_coe_sort _ _).symm⟩
  · rw [Nat.cast_prod]
    exact ((Finset.prod_le_prod₀ (g := fun _ => 2 * H) (fun (α : F.support) _ => Nat.cast_nonneg (b α)) fun α _ => (hMulLe66 α.1).trans (by linarith)).trans_eq (Finset.prod_const _)).trans
      (pow_le_pow_right₀ (by linarith) (Finset.card_univ.trans_le c))
  · rw [pow_one, ← Finset.prod_erase_mul _ _ (Finset.mem_univ α), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul (hLe39 α)
theorem exists_fin_enumeration {K Y : Type} [Zero K] [Fintype Y] {c : ℕ} (v : Y → K) (h : card Y ≤ c) : ∃ y : Fin c → K, (∀ i, v i ∈ Set.range y) ∧ ∀ i, y i ∈ insert 0 (Set.range v) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (h.trans_eq (Fintype.card_fin c).symm)
  refine ⟨Function.extend e v 0, fun i => ⟨e i, e.injective.extend_apply _ _ i⟩, fun i => ?_⟩
  by_cases q : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := q
    exact .inr ⟨a, (e.injective.extend_apply _ _ a).symm⟩
  · exact .inl (Function.extend_apply' _ _ _ q)
theorem isMultihomogeneous_action {s N d : ℕ} {A : Type} [CommRing A] {F : MultiForm s N A} (h : IsMultihomogeneous d F) (Y : Matrix (Fin N) (Fin N) A) : IsMultihomogeneous d (matrixAction2 Y F) := ActionLemmas2.isMultihomogeneous_iff_weighted.2 fun l =>
  IsWeightedHomogeneous.sum _ _ _ fun l' _ => IsWeightedHomogeneous.sum _ _ _ fun i _ => IsWeightedHomogeneous.sum _ _ _ fun j _ =>
    IsWeightedHomogeneous.C_mul (fun α n => by
      rw [← mem_support_iff, support_X_mul, Finset.mem_map] at n
      obtain ⟨γ, n, rfl⟩ := n
      rw [mem_support_iff, coeff_pderiv] at n
      rw [← ActionLemmas2.isMultihomogeneous_iff_weighted.1 h l (left_ne_zero_of_mul n), addLeftEmbedding_apply, map_add, map_add, add_comm, Finsupp.weight_single, Finsupp.weight_single]
      rfl) _
theorem polynomial_bound_arith {u v c f : ℕ} (u1 : 1 ≤ u) (hWitness : v ≤ u) (hc : c ≤ u) (hf : f ≤ u) : u ≤ u ^ 4 ∧ u + (u + v * (u * u)) ≤ 11 * u ^ 4 ∧
    f + (0 + c * (u + (u + v * (u * u)) + (u + (u + v * (u * u))))) ≤ 11 * u ^ 4 ∧
    2 * (u + (u + (u + u)) + (u + (u + (u + u)) + v * ((u + (u + (u + u))) * u))) ≤ 24 * u ^ 4 := by
  have a1 : u ^ 1 ≤ u ^ 4 := Nat.pow_le_pow_right u1 (by omega)
  have a2 : u ^ 2 ≤ u ^ 4 := Nat.pow_le_pow_right u1 (by omega)
  have a3 : u ^ 3 ≤ u ^ 4 := Nat.pow_le_pow_right u1 (by omega)
  have hMulLe66 := Nat.mul_le_mul_right (u * u) hWitness
  have hLe39 : c * (u + (u + v * (u * u)) + (u + (u + v * (u * u)))) ≤ u * (u + (u + u * (u * u)) + (u + (u + u * (u * u)))) := by gcongr
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
abbrev DegreeMonomial (N k : ℕ) : Type := ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin N)) k)
section
variable {N k : ℕ} {A : Type} [CommRing A]
theorem mem_finsuppAntidiag_iff_degree3 {α : Fin N →₀ ℕ} : α ∈ Finset.finsuppAntidiag Finset.univ k ↔ α.degree = k := by
  rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum, and_iff_left (Finset.subset_univ _)]
theorem antidiag_coeff_le_degree (α : DegreeMonomial N k) (v : Fin N) : α.1 v ≤ k := (Finsupp.le_degree v α.1).trans_eq (mem_finsuppAntidiag_iff_degree3.1 α.2)
theorem eq_sum_monomial_of_isHomogeneous {f : Poly2 N A} (h : f.IsHomogeneous k) : f = ∑ β : DegreeMonomial N k, monomial β.1 (f.coeff β.1) :=
  f.as_sum.trans ((Finset.sum_subset (fun α n => mem_finsuppAntidiag_iff_degree3.2 (by_contra fun q => mem_support_iff.1 n (h.coeff_eq_zero q))) fun α _ n => by
    rw [notMem_support_iff.1 n, map_zero]).trans (Finset.sum_coe_sort _ _).symm)
theorem isHomogeneous_sum_monomial (v : DegreeMonomial N k → A) : (∑ β : DegreeMonomial N k, monomial β.1 (v β) : Poly2 N A).IsHomogeneous k := IsHomogeneous.sum _ _ _ fun β _ => isHomogeneous_monomial _ (mem_finsuppAntidiag_iff_degree3.1 β.2)
theorem coeff_sum_monomial_mem (v : DegreeMonomial N k → A) (γ : Fin N →₀ ℕ) : (∑ β : DegreeMonomial N k, monomial β.1 (v β) : Poly2 N A).coeff γ ∈ insert 0 (Set.range v) := by
  by_cases h : γ.degree = k
  · exact .inr ⟨⟨γ, mem_finsuppAntidiag_iff_degree3.2 h⟩, by simp [coeff_sum, coeff_monomial, ← Subtype.ext_iff (a2 := ⟨γ, mem_finsuppAntidiag_iff_degree3.2 h⟩)]⟩
  · exact .inl ((isHomogeneous_sum_monomial v).coeff_eq_zero h)
variable {J : Type} [Fintype J] (G : J → Poly2 N A) (n : J → ℕ)
def macaulayMatrix (k : ℕ) : Matrix (DegreeMonomial N k) (Σ j, DegreeMonomial N (n j)) A := .of fun α p => (monomial p.2.1 1 * G p.1).coeff α.1
theorem coeff_combination_eq_matrix_mul (v : (Σ j, DegreeMonomial N (n j)) → A) (α : DegreeMonomial N k) : (∑ j, (∑ β : DegreeMonomial N (n j), monomial β.1 (v ⟨j, β⟩)) * G j).coeff α.1 = ∑ p, macaulayMatrix G n k α p * v p := by
  simp only [Finset.sum_mul, coeff_sum, Fintype.sum_sigma, macaulayMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  rw [mul_comm _ (v _), ← coeff_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
theorem eq_zero_of_monomials_generated (h : ∀ α : DegreeMonomial N k, ∃ q : J → Poly2 N A, (∀ j, (q j).IsHomogeneous (n j)) ∧ monomial α.1 1 = ∑ j, q j * G j) (y : DegreeMonomial N k → A)
    (z : ∀ p, ∑ α, macaulayMatrix G n k α p * y α = 0) : y = 0 := funext fun α => by
  obtain ⟨q, a, e⟩ := h α
  have := fun β : DegreeMonomial N k => coeff_combination_eq_matrix_mul G n (fun p => (q p.1).coeff p.2.1) β
  simp only [← eq_sum_monomial_of_isHomogeneous (a _), ← e, coeff_monomial, ← Subtype.ext_iff] at this
  calc y α = ∑ β, (if α = β then 1 else 0) * y β := by simp
    _ = 0 := by
      simp only [this, Finset.sum_mul, mul_right_comm]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, z, zero_mul, Finset.sum_const_zero]
theorem monomial_eq_sum_of_right_inverse {m : J → ℕ} (h : ∀ j, (G j).IsHomogeneous (m j) ∧ n j + m j = k) {B : Matrix (Σ j, DegreeMonomial N (n j)) (DegreeMonomial N k) A} (e : macaulayMatrix G n k * B = 1) (α : DegreeMonomial N k) :
    monomial α.1 1 = ∑ j, (∑ β : DegreeMonomial N (n j), monomial β.1 (B ⟨j, β⟩ α)) * G j := by
  rw [eq_sum_monomial_of_isHomogeneous (IsHomogeneous.sum _ _ _ fun j _ => (h j).2 ▸ (isHomogeneous_sum_monomial fun β => B ⟨j, β⟩ α).mul (h j).1)]
  simp only [coeff_combination_eq_matrix_mul G n (B · α), ← Matrix.mul_apply, e, Matrix.one_apply, apply_ite (monomial _), map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
end
theorem exists_unit_minor_of_residue_injective {K μ ν : Type} [Field K] [Fintype μ] [DecidableEq μ] (O : ValuationSubring K) (A : Matrix μ ν O)
    (h : ∀ y : μ → IsLocalRing.ResidueField O, (∀ t, ∑ r, A.map (IsLocalRing.residue O) r t * y r = 0) → y = 0) :
    (∀ i j, A.map O.subtype i j ∈ O) ∧ ∃ I : μ → ν, O.valuation ((A.map O.subtype).submatrix id I).det = 1 := by
  obtain ⟨I, n⟩ := ResidueLift.exists_eval_det_ne_zero_of_indep _ h
  have u : IsUnit (A.submatrix id I).det := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (((RingHom.map_det _ _).trans (Matrix.det_transpose _).symm).trans_ne n)
  exact ⟨fun i j => (A i j).2, I, (congrArg _ (O.subtype.map_det (A.submatrix id I)).symm).trans ((O.valuation_eq_one_iff _).1 u)⟩
end ProjectiveVarieties2.E.KernelTestPolynomials
