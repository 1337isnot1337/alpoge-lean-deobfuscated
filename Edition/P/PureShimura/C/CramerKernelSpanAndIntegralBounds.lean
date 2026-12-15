/- Reading edition
Uses nonzero minors and Cramer rules to show kernels of bounded algebraic integer matrices
are spanned by vectors with controlled coordinates, alongside closure lemmas for house
bounds.
-/

import P.PureShimura.A.AlgebraicBoundsInputHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimura2.W.CramerKernelSpan
open Matrix

section
variable {K ι κ : Type} [Field K] [Fintype κ] (a : ι → κ → K)
def minorDet3 {r : ℕ} (I : Fin r → ι) (J : Fin r → κ) : K := (Matrix.of fun p q => a (I p) (J q)).det

theorem hRankLe3 {r : ℕ} (I : Fin r → ι) (J : Fin r → κ) (h : minorDet3 a I J ≠ 0) : r ≤ (Set.range a).finrank K := by
  have h1 : LinearIndependent K (fun p => a (I p)) :=
    LinearIndependent.of_comp (LinearMap.funLeft K K J) (Matrix.linearIndependent_rows_of_det_ne_zero h)
  have h2 := finrank_span_eq_card h1
  rw [Fintype.card_fin] at h2
  exact h2.symm.le.trans (Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)))

theorem top : ∃ (r : ℕ) (I : Fin r → ι) (J : Fin r → κ), minorDet3 a I J ≠ 0 ∧
    ∀ (I' : Fin (r + 1) → ι) (J' : Fin (r + 1) → κ), minorDet3 a I' J' = 0 := by
  classical
  have hex : ∃ r, ∀ (I : Fin (r + 1) → ι) (J : Fin (r + 1) → κ), minorDet3 a I J = 0 :=
    ⟨(Set.range a).finrank K, fun I J => by_contra fun h => absurd (hRankLe3 a I J h) (by omega)⟩
  have h1 := Nat.find_spec hex
  have h2 := fun m => Nat.find_min hex (m := m)
  generalize Nat.find hex = n at h1 h2
  rcases n with _ | r
  · exact ⟨0, Fin.elim0, Fin.elim0, by simp [minorDet3], h1⟩
  · have h3 := h2 r (by omega)
    push Not at h3
    obtain ⟨I, J, h4⟩ := h3
    exact ⟨r + 1, I, J, h4, h1⟩

theorem exists_minor_basis : ∃ (r : ℕ) (I : Fin r → ι), r ≤ (Set.range a).finrank K ∧ ∀ x : κ → K, (∀ i, a i ⬝ᵥ x = 0) →
    x ∈ Submodule.span K {v | (∀ i, a i ⬝ᵥ v = 0) ∧ ∀ j, v j = 0 ∨ ∃ (J : Fin r → κ) (q : ℕ), v j = (-1) ^ q * minorDet3 a I J} := by
  classical
  obtain ⟨r, I, J, hd, hz⟩ := top a
  refine ⟨r, I, hRankLe3 a I J hd, fun x hx => ?_⟩
  have Ji : Function.Injective J := fun p q h => by_contra fun hn =>
    hd (det_zero_of_column_eq hn fun k => by simp [h])
  let c : κ → Fin (r + 1) → κ := fun k => Fin.cons k J
  let v : κ → κ → K := fun k j => ∑ q, if c k q = j then (-1) ^ (q : ℕ) * minorDet3 a I (c k ∘ q.succAbove) else 0
  have hWitness : ∀ k i, a i ⬝ᵥ v k = 0 := fun k i => by
    rw [← hz (Fin.cons i I) (c k), minorDet3, det_succ_row_zero]
    simp only [dotProduct, v, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← mul_assoc, mul_comm (a i _)]
    rfl
  have hl : ∀ k l, l ∉ Set.range J → v k l = if k = l then minorDet3 a I J else 0 := fun k l h => by
    have e0 : ∀ q : Fin r, ¬c k q.succ = l := fun q e => h ⟨q, e⟩
    simp only [v, Fin.sum_univ_succ, e0, if_false, Finset.sum_const_zero, add_zero]
    exact if_congr Iff.rfl (by rw [Fin.val_zero, pow_zero, one_mul]; rfl) rfl
  let s : Finset κ := Finset.univ.filter (· ∉ Set.range J)
  let y : κ → K := x - ∑ k ∈ s, (x k / minorDet3 a I J) • v k
  have hYZeroOffRange : ∀ l, l ∉ Set.range J → y l = 0 := fun l h => by
    simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hl _ l h, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq']
    rw [if_pos (show l ∈ s from Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), div_mul_cancel₀ _ hd, sub_self]
  have y2 : ∀ i, a i ⬝ᵥ y = 0 := fun i => by
    simp only [y, dotProduct_sub, dotProduct_sum, dotProduct_smul, hx, hWitness, smul_zero, Finset.sum_const_zero, sub_self]
  have hYCompZero : y ∘ J = 0 := Matrix.eq_zero_of_mulVec_eq_zero hd (funext fun p => by
    refine Eq.trans ?_ (y2 (I p))
    exact Fintype.sum_of_injective J Ji _ _ (fun l h => by rw [hYZeroOffRange l h, mul_zero]) fun q => rfl)
  have hYZero : y = 0 := funext fun l => by
    by_cases h : l ∈ Set.range J
    · obtain ⟨q, rfl⟩ := h; exact congrFun hYCompZero q
    · exact hYZeroOffRange l h
  rw [sub_eq_zero.1 hYZero]
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨hWitness k, fun j => ?_⟩)
  have ci : Function.Injective (c k) := Fin.cons_injective_iff.2 ⟨(Finset.mem_filter.1 hk).2, Ji⟩
  by_cases h : j ∈ Set.range (c k)
  · obtain ⟨q, rfl⟩ := h
    refine Or.inr ⟨c k ∘ q.succAbove, q, ?_⟩
    simp only [v, ci.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · exact Or.inl (Finset.sum_eq_zero fun q _ => if_neg fun e => h ⟨q, e⟩)

omit a in
theorem representativeOrZero {P : (κ → K) → Prop} {x : κ → K} (h : x ∈ Submodule.span K {v | P v}) {j : κ} (hj : x j ≠ 0) :
    ∃ v, P v ∧ v j ≠ 0 := by
  by_contra hn
  push Not at hn
  exact hj ((Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : κ => K) j))).2 (fun v hWitness => hn v hWitness) h)
end

variable {B B' : ℝ} {x y : ℂ}
theorem mono (h : IsBoundedAlgebraic B x) (hB : B ≤ B') : IsBoundedAlgebraic B' x := by
  exact ⟨h.1, fun σ => (h.2 σ).trans (Real.exp_le_exp.2 hB)⟩
theorem topPath : IsBoundedAlgebraic B 0 := by
  exact ⟨isIntegral_zero, fun σ => by simpa using (Real.exp_pos B).le⟩
theorem one2 : IsBoundedAlgebraic 0 1 := by
  exact ⟨isIntegral_one, fun σ => by simp⟩
theorem mul (h : IsBoundedAlgebraic B x) (h' : IsBoundedAlgebraic B' y) : IsBoundedAlgebraic (B + B') (x * y) := by
  refine ⟨h.1.mul h'.1, fun σ => ?_⟩
  rw [map_mul, norm_mul, Real.exp_add]
  exact mul_le_mul (h.2 σ) (h'.2 σ) (norm_nonneg _) (Real.exp_pos _).le
theorem pow (h : IsBoundedAlgebraic B x) (n : ℕ) : IsBoundedAlgebraic (n * B) (x ^ n) := by
  refine ⟨h.1.pow n, fun σ => ?_⟩
  rw [map_pow, norm_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.2 σ) n
theorem signOf (h : IsBoundedAlgebraic B x) (q : ℕ) : IsBoundedAlgebraic B ((-1) ^ q * x) := by
  exact ⟨(isIntegral_one.neg.pow q).mul h.1, fun σ => by simpa using h.2 σ⟩
theorem abelianProd {ι : Type} (s : Finset ι) (f : ι → ℂ) (b : ι → ℝ) (h : ∀ i ∈ s, IsBoundedAlgebraic (b i) (f i)) :
    IsBoundedAlgebraic (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one2
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem ratio_scalar_descends {ι : Type} (s : Finset ι) (c : ι → ℤ) (f : ι → ℂ) (h : ∀ i ∈ s, IsBoundedAlgebraic B (f i))
    (hc : ∑ i ∈ s, |(c i : ℝ)| ≤ Real.exp B') : IsBoundedAlgebraic (B' + B) (∑ i ∈ s, c i * f i) := by
  refine ⟨IsIntegral.sum _ fun i hi => (isIntegral_algebraMap (R := ℤ) (x := c i)).mul (h i hi).1, fun σ => ?_⟩
  rw [map_sum, Real.exp_add]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left ((h i hi).2 σ) (abs_nonneg _)
theorem det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) (h : ∀ i j, IsBoundedAlgebraic B (M i j)) : IsBoundedAlgebraic (r * (B + r)) M.det := by
  rw [det_apply']
  refine mono (ratio_scalar_descends (B' := r * r) Finset.univ (fun σ : Equiv.Perm (Fin r) => (Equiv.Perm.sign σ : ℤ)) _
    (fun σ _ => abelianProd Finset.univ _ (fun _ => B) fun i _ => h _ _) ?_) (by simp; linarith)
  have e : ∀ σ : Equiv.Perm (Fin r), |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := fun σ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Real.exp_nat_mul]
  refine le_trans (by exact_mod_cast Nat.factorial_le_pow r) (pow_le_pow_left₀ (Nat.cast_nonneg r) ?_ r)
  linarith [Real.add_one_le_exp (r : ℝ)]

theorem hSizeBound18 : siegelKernelSpanBound := by
  intro ι κ _ a B ρ hB ha hρ x hx
  obtain ⟨r, I, hr, h⟩ := exists_minor_basis a
  refine Submodule.span_mono ?_ (h x hx)
  rintro v ⟨h1, h2⟩
  refine ⟨h1, fun j => ?_⟩
  rcases h2 j with e | ⟨J, q, e⟩ <;> rw [e]
  · exact topPath
  · have : (r : ℝ) ≤ ρ := by exact_mod_cast hr.trans hρ
    exact mono (signOf (det _ fun p q => ha _ _) q) (by gcongr)

end PureShimura2.W.CramerKernelSpan
