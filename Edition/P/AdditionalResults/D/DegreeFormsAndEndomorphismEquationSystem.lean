/- Reading edition
Defines evaluation of degree-d forms and a polynomial system encoding an endomorphism
through linear combinations and power relations, proving scaling, ring-map naturality,
homogeneity bounds, and existence of a solving coefficient vector.
-/

import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ValuationHeights3.EndomorphismEquations
open MvPolynomial Submodule Sum
noncomputable section
variable {R S ι α β : Type} [CommRing R] [CommRing S] [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq β] {d δ t : ℕ}

def dyadicScale (c : (Fin d → ι) → R) (u : ι → R) : R := ∑ ω, c ω * ∏ k, u (ω k)
theorem formEval_smul (c : (Fin d → ι) → R) (s : R) (u : ι → R) : dyadicScale c (s • u) = s ^ d * dyadicScale c u := by
  simp [dyadicScale, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm]
abbrev UniformResiduesBelowDepth (ι α β : Type) (δ t : ℕ) := (ι × α × β) ⊕ (β × ι × α) ⊕ (ι × β) ⊕ (ι × (Fin δ → ι)) ⊕ (ι × ι × (Fin t → ι))
section
variable (a₀ : α) (y : UniformResiduesBelowDepth ι α β δ t → R)
def upperUnit (q : β → R) (i : ι) : R := ∑ l, y (inl (i, a₀, l)) * q l
def singleScale (u : ι → R) (i : ι) : R := dyadicScale (fun ω => y (inr (inr (inr (inl (i, ω)))))) u
def dyadicPairEntry (u : ι → R) (i j : ι) : R := dyadicScale (fun ω => y (inr (inr (inr (inr (i, j, ω)))))) u
def E (p : α → R) (q q' : β → R) : (ι × α) ⊕ (ι × ι) ⊕ ι → R
  | inl (i, a) => p a * upperUnit a₀ y q i - p a₀ * upperUnit a y q i
  | inr (inl (i, j)) => singleScale y (upperUnit a₀ y q) i * upperUnit a₀ y q' j - singleScale y (upperUnit a₀ y q) j * upperUnit a₀ y q' i
  | inr (inr i) => upperUnit a₀ y q i ^ (t + δ) - ∑ j, dyadicPairEntry y (upperUnit a₀ y q) i j * singleScale y (upperUnit a₀ y q) j
def inverseEquations : (β × β) ⊕ (ι × ι) → R
  | inl (l, l') => ∑ p : ι × α, y (inr (inl (l, p))) * y (inl (p.1, p.2, l')) - if l = l' then 1 else 0
  | inr (i, i') => ∑ l, y (inr (inr (inl (i, l)))) * y (inl (i', a₀, l)) - if i = i' then 1 else 0
theorem linearCombo_smul (s : R) (q : β → R) : upperUnit a₀ y (s • q) = s • upperUnit a₀ y q := by
  funext i; simp [upperUnit, Finset.mul_sum, mul_left_comm]
theorem equations_zero_of_smul {p : α → R} {q q' : β → R} {k} (h : E a₀ y p q q' k = 0) (a b c : R) : E a₀ y (a • p) (b • q) (c • q') k = 0 := by
  rcases k with ⟨i, j⟩ | ⟨i, j⟩ | i <;> simp only [E, singleScale, dyadicPairEntry, linearCombo_smul, formEval_smul, Pi.smul_apply, smul_eq_mul] at h ⊢
  · linear_combination a * b * h
  · linear_combination b ^ δ * c * h
  · rw [mul_pow, sub_eq_zero.1 h, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun _ _ => by ring
variable {G : Type} [FunLike G R S] [RingHomClass G R S] (f : G)
theorem map_linearCombo2 (q : β → R) (i : ι) : f (upperUnit a₀ y q i) = upperUnit a₀ (f ∘ y) (f ∘ q) i := by simp [upperUnit]
theorem map_imageForm (u : ι → R) (i : ι) : f (singleScale y u i) = singleScale (f ∘ y) (f ∘ u) i := by simp [singleScale, dyadicScale]
theorem map_powerForm (u : ι → R) (i j : ι) : f (dyadicPairEntry y u i j) = dyadicPairEntry (f ∘ y) (f ∘ u) i j := by simp [dyadicPairEntry, dyadicScale]
theorem map_equations (p : α → R) (q q' : β → R) (k) : f (E a₀ y p q q' k) = E a₀ (f ∘ y) (f ∘ p) (f ∘ q) (f ∘ q') k := by
  rcases k with ⟨i, j⟩ | ⟨i, j⟩ | i <;> simp [E, upperUnit, singleScale, dyadicPairEntry, dyadicScale]
theorem map_inverseEquations (k) : f (inverseEquations a₀ y k) = inverseEquations a₀ (f ∘ y) k := by
  rcases k with ⟨i, j⟩ | ⟨i, j⟩ <;> simp [inverseEquations, apply_ite f]
theorem formEval_isHomogeneous {σ : Type} (c : (Fin d → ι) → R) {u : ι → MvPolynomial σ R} {e : ℕ} (h : ∀ i, (u i).IsHomogeneous e) :
    (dyadicScale (fun ω => C (c ω)) u).IsHomogeneous (d * e) := .sum _ _ _ fun ω _ => .C_mul (by
  simpa using IsHomogeneous.prod Finset.univ (fun k => u (ω k)) (fun _ => e) fun k _ => h _) _
theorem equations_isHomogeneous_bound {σ : Type} {p : α → MvPolynomial σ R} {q q' : β → MvPolynomial σ R} {a b c : ℕ} (hp : ∀ i, (p i).IsHomogeneous a)
    (hq : ∀ i, (q i).IsHomogeneous b) (hq' : ∀ i, (q' i).IsHomogeneous c) (k) :
    ∃ e ≤ a + b + c + (t + δ) * b, (E a₀ (C ∘ y) p q q' k).IsHomogeneous e := by
  have u : ∀ a {q : β → MvPolynomial σ R} {b}, (∀ i, (q i).IsHomogeneous b) → ∀ i, (upperUnit a (C ∘ y) q i).IsHomogeneous b :=
    fun a q b h i => .sum _ _ _ fun l _ => (h l).C_mul _
  rcases k with ⟨i, j⟩ | ⟨i, j⟩ | i
  · exact ⟨a + b, by omega, ((hp _).mul (u _ hq _)).sub ((hp _).mul (u _ hq _))⟩
  · exact ⟨δ * b + c, by rw [add_mul]; omega, ((formEval_isHomogeneous _ (u _ hq)).mul (u _ hq' _)).sub ((formEval_isHomogeneous _ (u _ hq)).mul (u _ hq' _))⟩
  · exact ⟨(t + δ) * b, by omega, (mul_comm b (t + δ) ▸ (u _ hq i).pow (t + δ)).sub (.sum _ _ _ fun j _ =>
      (add_mul t δ b).symm ▸ (formEval_isHomogeneous _ (u _ hq)).mul (formEval_isHomogeneous _ (u _ hq)))⟩
end

variable [Algebra R S]
abbrev prob (R : Type) [CommRing R] [Algebra R S] (x : ι → S) (ψ : α → S) : Submodule R S :=
  span R (Set.range fun p : ι × α => x p.1 * ψ p.2)
theorem pairing_indicator_eq (x : ι → S) (ψ : α → S) : prob R x ψ = span R (Set.range x) * span R (Set.range ψ) := by
  rw [span_mul_span, prob]
  congr 1
  ext z
  exact ⟨by rintro ⟨p, rfl⟩; exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩, by rintro ⟨_, ⟨i, rfl⟩, _, ⟨a, rfl⟩, rfl⟩; exact ⟨(i, a), rfl⟩⟩
theorem span_pow_eq_span_prod (u : ι → S) : span R (Set.range u) ^ d = span R (Set.range fun ω : Fin d → ι => ∏ k, u (ω k)) := by
  induction d with
  | zero => simp [one_eq_span]
  | succ d ih =>
    rw [pow_succ', ih, ← pairing_indicator_eq, prob]
    congr 1
    ext z
    exact ⟨by rintro ⟨p, rfl⟩; exact ⟨Fin.cons p.1 p.2, by simp [Fin.prod_univ_succ]⟩,
      by rintro ⟨ω, rfl⟩; exact ⟨(ω 0, Fin.tail ω), (Fin.prod_univ_succ fun k => u (ω k)).symm⟩⟩
theorem mem_span_pow_iff2 {u : ι → S} {a : S} : a ∈ span R (Set.range u) ^ d ↔ ∃ c : (Fin d → ι) → R, dyadicScale (algebraMap R S ∘ c) u = a := by
  simp only [span_pow_eq_span_prod, mem_span_range_iff_exists_fun, dyadicScale, Algebra.smul_def, Function.comp_apply]
theorem exists_formCoeffs_of_homogeneous {P : MvPolynomial ι R} (h : P.IsHomogeneous d) (x : ι → S) : ∃ c : (Fin d → ι) → R, dyadicScale (algebraMap R S ∘ c) x = aeval x P := by
  have : P ∈ span R (Set.range (X : ι → MvPolynomial ι R)) ^ d := by
    rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X] at h
    simpa using h
  obtain ⟨c, rfl⟩ := mem_span_pow_iff2.1 this
  exact ⟨c, by simp [dyadicScale]⟩
theorem sum_smul_sum_smul2 (g : α → R) (B : α → β → R) (v : β → S) : ∑ a, g a • ∑ l, B a l • v l = ∑ l, (∑ a, g a * B a l) • v l := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

variable {Q L : Type} [Field Q] [Field L] [Algebra Q L] {x : ι → L} {ψ : α → L} {χ : β → L} (φ : L →ₐ[Q] L) {a₀ : α}
theorem ex (h0 : ψ a₀ ≠ 0) (ind : LinearIndependent Q χ) (hLinIndepX : LinearIndependent Q x) (hm : span Q (Set.range χ) = prob Q x ψ)
    {f : ι → (Fin δ → ι) → Q} {G : ι → ι → (Fin t → ι) → Q} (hF : ∀ i, dyadicScale (algebraMap Q L ∘ f i) x = φ (x i))
    (hG : ∀ i, x i ^ (t + δ) = ∑ j, dyadicScale (algebraMap Q L ∘ G i j) x * φ (x j)) :
    ∃ y : UniformResiduesBelowDepth ι α β δ t → Q, (∀ k, inverseEquations a₀ y k = 0) ∧ ∀ k, E a₀ (algebraMap Q L ∘ y) ψ χ (φ ∘ χ) k = 0 := by
  choose N hN using fun i a => (mem_span_range_iff_exists_fun Q).1 (hm.ge (subset_span ⟨(i, a), rfl⟩))
  choose coeffs21 h1 using fun l => (mem_span_range_iff_exists_fun Q).1 (hm.le (subset_span ⟨l, rfl⟩))
  obtain ⟨r, hr⟩ := (Matrix.toLin' (Matrix.of fun l i => N i a₀ l)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v h =>
    funext (Fintype.linearIndependent_iff.1 hLinIndepX v (mul_right_cancel₀ h0 (by
      have : ∀ l, ∑ i, v i * N i a₀ l = 0 := fun l => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (congrFun h l)
      simp only [Finset.sum_mul, smul_mul_assoc, ← hN, sum_smul_sum_smul2, this, zero_smul, Finset.sum_const_zero, zero_mul]))))
  have h2 := congrArg LinearMap.toMatrix' hr
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h2
  obtain ⟨y, hy⟩ : ∃ y : UniformResiduesBelowDepth ι α β δ t → Q, y = Sum.elim (fun p => N p.1 p.2.1 p.2.2) (Sum.elim (fun p => coeffs21 p.1 p.2) (Sum.elim
    (fun p => LinearMap.toMatrix' r p.1 p.2) (Sum.elim (fun p => f p.1 p.2) fun p => G p.1 p.2.1 p.2.2))) := ⟨_, rfl⟩
  have u : ∀ a, upperUnit a (algebraMap Q L ∘ y) χ = ψ a • x := fun a => funext fun i => by
    rw [hy]; exact (Finset.sum_congr rfl fun _ _ => (Algebra.smul_def _ _).symm).trans ((hN i a).trans (mul_comm _ _))
  have u' : ∀ i, upperUnit a₀ (algebraMap Q L ∘ y) (φ ∘ χ) i = φ (ψ a₀) * φ (x i) := fun i => by
    rw [← map_mul]
    refine .trans ?_ (congrArg φ (congrFun (u a₀) i))
    rw [map_linearCombo2]; congr 1; funext k; simp
  have v : ∀ i, singleScale (algebraMap Q L ∘ y) (ψ a₀ • x) i = ψ a₀ ^ δ * φ (x i) := fun i => by rw [singleScale, formEval_smul, ← hF, hy]; rfl
  refine ⟨y, ?_, ?_⟩
  · rintro (⟨l, l'⟩ | ⟨i, i'⟩)
    · refine Fintype.linearIndependent_iff.1 ind (fun l' => inverseEquations a₀ y (inl (l, l'))) ?_ l'
      simp only [hy, inverseEquations, sub_smul, Finset.sum_sub_distrib, elim_inl, elim_inr, ← sum_smul_sum_smul2 (coeffs21 l) (fun p => N p.1 p.2) χ, hN, h1]
      simp
    · exact hy ▸ sub_eq_zero.2 (congrFun₂ h2 i i')
  · rintro (⟨i, j⟩ | ⟨i, j⟩ | i) <;> simp only [E, u, u', v, Pi.smul_apply, smul_eq_mul]
    · ring
    · ring
    · rw [mul_pow, hG, Finset.mul_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dyadicPairEntry, formEval_smul, hy]
      exact .trans (by ring) (mul_mul_mul_comm (ψ a₀ ^ t) (ψ a₀ ^ δ) (dyadicScale (algebraMap Q L ∘ G i j) x) _)
theorem exists_generic_point_endomorphism {I : Ideal (MvPolynomial ι Q)} (hp : I.IsPrime) {F : ι → MvPolynomial ι Q} (h : ∀ P, bind₁ F P ∈ I ↔ P ∈ I) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra Q L) (x : ι → L) (φ : L →ₐ[Q] L), (∀ P, aeval x P = 0 ↔ P ∈ I) ∧
      IntermediateField.adjoin Q (Set.range x) = ⊤ ∧ ∀ P, φ (aeval x P) = aeval x (bind₁ F P) := by
  let A := MvPolynomial ι Q ⧸ I
  let j := (IsScalarTower.toAlgHom Q A (FractionRing A)).comp (Ideal.Quotient.mkₐ Q I)
  have e : (aeval fun i => j (X i)) = j := algHom_ext fun i => aeval_X _ _
  have k : ∀ P, j P = 0 ↔ P ∈ I := fun P => (map_eq_zero_iff _ (IsFractionRing.injective A _)).trans Ideal.Quotient.eq_zero_iff_mem
  have inj : Function.Injective (Ideal.Quotient.liftₐ I (j.comp (bind₁ F)) fun P m => (k _).2 ((h P).2 m)) :=
    (injective_iff_map_eq_zero _).2 fun a z => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((h P).1 ((k _).1 z))
  refine ⟨FractionRing A, inferInstance, inferInstance, fun i => j (X i), IsFractionRing.liftAlgHom inj, e.symm ▸ k,
    eq_top_iff.2 fun a _ => ?_, fun P => ?_⟩
  · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) a
    have : ∀ a : A, algebraMap A (FractionRing A) a ∈ IntermediateField.adjoin Q (Set.range fun i => j (X i)) := fun a => by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine IntermediateField.algebra_adjoin_le_adjoin _ _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval, e]
      exact ⟨P, rfl⟩
    exact div_mem (this a) (this b)
  · rw [e]
    exact IsFractionRing.lift_algebraMap inj (Ideal.Quotient.mk I P)

end
end ValuationHeights3.EndomorphismEquations
