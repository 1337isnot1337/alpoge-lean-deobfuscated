/- Reading edition
Repackages polynomials in several blocks of variables as polynomials with polynomial
coefficients, relating coefficients, homogeneity, derivatives and linear substitutions to
multihomogeneous components.
-/

import P.Varieties.A.AlternatingMultiformsAndReduction
noncomputable section
open MvPolynomial SmoothHypersurfaces2
namespace ProjectiveVarieties2.Coordinates6
variable {s N d : ℕ} {A : Type} [CommRing A]
def sliceExpand : MultiForm s N A →ₐ[A] MvPolynomial (Fin s × Fin N) (Poly2 N A) := aeval fun q => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1
theorem component_eq_coeff_twisted (F : MultiForm s N A) (β : multiDegreeIndex s N d) : components3 d F β = (sliceExpand F).coeff β.1 := rfl
theorem twisted_X_zero (i : Fin N) : sliceExpand (X (0, i) : MultiForm s N A) = C (X i) := aeval_X _ _
theorem slice_X_succ (l : Fin s) (i : Fin N) : sliceExpand (X (l.succ, i) : MultiForm s N A) = X (l, i) := aeval_X _ _
theorem twisted_C (a : A) : sliceExpand (C a : MultiForm s N A) = C (C a) := aeval_C _ _
def ex (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) : CoordIndex s N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun q => Fin.cases (α q.2) (fun l => β (l, q.2)) q.1
theorem ex_apply_zero (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (i : Fin N) : ex β α (0, i) = α i := rfl
theorem ex_apply_succ (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (l : Fin s) (i : Fin N) : ex β α (l.succ, i) = β (l, i) := rfl
theorem ex_surjective (γ : CoordIndex s N →₀ ℕ) : ∃ β α, ex β α = γ :=
  ⟨Finsupp.equivFunOnFinite.symm fun q => γ (q.1.succ, q.2), Finsupp.equivFunOnFinite.symm fun i => γ (0, i),
    Finsupp.ext fun ⟨l, i⟩ => Fin.cases rfl (fun _ => rfl) l⟩
theorem ex_inj {β β' : Fin s × Fin N →₀ ℕ} {α α' : Fin N →₀ ℕ} (h : ex β α = ex β' α') : β = β' ∧ α = α' :=
  ⟨Finsupp.ext fun q => DFunLike.congr_fun h (q.1.succ, q.2), Finsupp.ext fun i => DFunLike.congr_fun h (0, i)⟩
theorem twisted_monomial (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (c : A) : sliceExpand (monomial (ex β α) c) = monomial β (monomial α c) := by
  simp only [monomial_eq, Finsupp.prod_pow, map_mul, map_prod, map_pow, Fintype.prod_prod_type, Fin.prod_univ_succ, twisted_X_zero, slice_X_succ, twisted_C, ex_apply_zero, ex_apply_succ,
    mul_assoc]
theorem coeff_eq4 (F : MultiForm s N A) (β α) : ((sliceExpand F).coeff β).coeff α = F.coeff (ex β α) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq]
  | monomial γ c =>
    obtain ⟨β', α', rfl⟩ := ex_surjective γ
    rw [twisted_monomial, coeff_monomial, coeff_monomial]
    by_cases h : β' = β
    · subst h
      rw [if_pos rfl, coeff_monomial]
      exact if_congr ⟨fun h => h ▸ rfl, fun h => (ex_inj h).2⟩ rfl rfl
    · rw [if_neg h, if_neg fun e => h (ex_inj e).1]
      rfl
theorem wt {σ : Type} [Fintype σ] (β : σ →₀ ℕ) : Finsupp.weight (1 : σ → ℕ) β = ∑ i, β i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp
theorem degree_sum_of_mem_support {β : Fin s × Fin N →₀ ℕ} {α : Fin N →₀ ℕ} (h : ex β α ∈ multiDegreeSupport s N d) : ∑ i, α i = d ∧ ∑ q, β q = s * d := by
  have := (Finset.mem_filter.1 h).2
  refine ⟨this 0, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun l _ => show ∑ i, β (l, i) = d from this l.succ]
  simp
theorem hom {F : MultiForm s N A} (h : IsMultihomogeneous d F) : (sliceExpand F).IsHomogeneous (s * d) := fun β n => by
  obtain ⟨α, hα⟩ := ne_zero_iff.1 n
  exact (wt β).trans (degree_sum_of_mem_support (h (mem_support_iff.2 (coeff_eq4 F β α ▸ hα)))).2
theorem coeff_mem_span_range {F : MultiForm s N A} (h : (sliceExpand F).IsHomogeneous (s * d)) (T : Poly2 N A →ₐ[A] Poly2 N A) (β) :
    T ((sliceExpand F).coeff β) ∈ Submodule.span A (Set.range fun β => T (components3 d F β)) := by
  by_cases z : (sliceExpand F).coeff β = 0
  · rw [z, map_zero]
    exact zero_mem _
  · exact Submodule.subset_span ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(wt β).symm.trans (h z), Finset.subset_univ _⟩⟩, rfl⟩
def linearSubstSlices (g : Matrix (Fin N) (Fin N) A) : MvPolynomial (Fin s × Fin N) (Poly2 N A) →ₐ[Poly2 N A] MvPolynomial (Fin s × Fin N) (Poly2 N A) :=
  aeval fun q => map C (∑ j, C (g q.2 j) * X (q.1, j))
theorem permute_coeff_mem (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (Poly2 N A)} {U : Submodule A (Poly2 N A)} (h : ∀ β, Q.coeff β ∈ U) (β) :
    (linearSubstSlices g Q).coeff β ∈ U := by
  rw [linearSubstSlices, aeval_def, eval₂_eq', coeff_sum]
  refine sum_mem fun γ _ => ?_
  simp only [← map_pow, ← map_prod]
  rw [algebraMap_eq, coeff_C_mul, coeff_map, mul_comm, C_mul']
  exact U.smul_mem _ (h γ)
theorem permute_left_inverse {g h : Matrix (Fin N) (Fin N) A} (e : g * h = 1) (Q : MvPolynomial (Fin s × Fin N) (Poly2 N A)) : linearSubstSlices h (linearSubstSlices g Q) = Q := by
  refine AlgHom.congr_fun (φ₁ := (linearSubstSlices h).comp (linearSubstSlices g)) (φ₂ := AlgHom.id _ _) (algHom_ext fun q => ?_) Q
  simp only [linearSubstSlices, AlgHom.comp_apply, aeval_X, map_sum, map_mul, map_C, map_X, aeval_C, algebraMap_eq, AlgHom.id_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_mul, ← map_sum, ← Matrix.mul_apply, e, Matrix.one_apply]
  rw [Finset.sum_eq_single q.2 (fun j _ n => by simp [n.symm]) (by simp)]
  simp
theorem permute_isHomogeneous (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (Poly2 N A)} {n : ℕ} (h : Q.IsHomogeneous n) : (linearSubstSlices g Q).IsHomogeneous n :=
  one_mul n ▸ h.aeval _ fun q => IsHomogeneous.map (IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _) _
def linearSubst3 (g : Matrix (Fin N) (Fin N) A) : Poly2 N A →ₐ[A] Poly2 N A := aeval fun i => ∑ j, C (g i j) * X j
theorem twisted_matrix_action (g : Matrix (Fin N) (Fin N) A) (F : MultiForm s N A) : sliceExpand (linearSubst4 g F) = linearSubstSlices g (map (linearSubst3 g : Poly2 N A →+* Poly2 N A) (sliceExpand F)) := by
  unfold linearSubst4
  induction F using MvPolynomial.induction_on with
  | C a => simp [twisted_C, linearSubstSlices, linearSubst3]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp =>
    obtain ⟨l, i⟩ := q
    simp only [map_mul, hp]
    refine congrArg _ (Fin.cases ?_ (fun l => ?_) l) <;> simp [twisted_X_zero, slice_X_succ, twisted_C, linearSubstSlices, linearSubst3]
theorem coeff_slice_pderiv_zero (F : MultiForm s N A) (i : Fin N) (β) : (sliceExpand (pderiv (0, i) F)).coeff β = pderiv i ((sliceExpand F).coeff β) := by
  ext α
  rw [coeff_eq4, coeff_pderiv, coeff_pderiv, coeff_eq4, ex_apply_zero]
  refine congrArg (F.coeff · * _) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [ex_apply_zero, ex_apply_succ, Finsupp.single_apply, (Fin.succ_ne_zero _).symm]
theorem coeff_slice_pderiv_succ (F : MultiForm s N A) (l : Fin s) (i : Fin N) (β) :
    (sliceExpand (pderiv (l.succ, i) F)).coeff β = ((β (l, i) : A) + 1) • (sliceExpand F).coeff (β + Finsupp.single (l, i) 1) := by
  ext α
  rw [coeff_eq4, coeff_pderiv, MvPolynomial.coeff_smul, coeff_eq4, ex_apply_succ, smul_eq_mul, mul_comm]
  refine congrArg (_ * F.coeff ·) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [ex_apply_zero, ex_apply_succ, Finsupp.single_apply]
theorem slicePolynomial_laws : SlicePolynomialLaws := by
  classical
  refine fun s N d => ⟨⟨fun β => ex β.1, fun γ h => ?_, fun A _ F β => coeff_eq4 F β.1⟩, fun A _ F h => ⟨fun β α n =>
    (wt α).trans (degree_sum_of_mem_support (h (mem_support_iff.2 (coeff_eq4 F β.1 α ▸ n)))).1, fun g => le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun Y β => ?_⟩⟩
  · obtain ⟨β, α, rfl⟩ := ex_surjective γ
    exact ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(degree_sum_of_mem_support h).2, Finset.subset_univ _⟩⟩, α, rfl⟩
  · rintro _ ⟨β, rfl⟩
    rw [component_eq_coeff_twisted, twisted_matrix_action]
    exact permute_coeff_mem _ (fun β => by rw [coeff_map]; exact coeff_mem_span_range (hom h) (linearSubst3 g.val) β) _
  · rintro _ ⟨β, rfl⟩
    have := permute_coeff_mem (g⁻¹).val (coeff_mem_span_range (F := linearSubst4 g.val F) (d := d) (twisted_matrix_action g.val F ▸ permute_isHomogeneous _ ((hom h).map _)) (AlgHom.id _ _)) β.1
    rwa [twisted_matrix_action, permute_left_inverse g.mul_inv, coeff_map] at this
  · simp only [component_eq_coeff_twisted, matrixAction2, act2, Fin.sum_univ_succ, map_add, map_sum, map_mul, twisted_C, twisted_X_zero, slice_X_succ, MvPolynomial.coeff_add, coeff_sum, coeff_C_mul, coeff_slice_pderiv_zero,
      add_sub_cancel_left]
    refine sum_mem fun l _ => sum_mem fun i _ => sum_mem fun j _ => ?_
    rw [C_mul', coeff_X_mul']
    split_ifs
    · rw [coeff_slice_pderiv_succ]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (coeff_mem_span_range (hom h) (AlgHom.id _ _) _))
    · exact Submodule.smul_mem _ _ (zero_mem _)
end ProjectiveVarieties2.Coordinates6
