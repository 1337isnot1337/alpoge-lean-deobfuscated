/- Reading edition
Realizes prime ideals as kernels of field-valued homomorphisms, shows algebraic images of
variables vanish, and combines coefficient space closure to prove vanishing series
generate the ideal.
-/

import P.AdditionalResults.T.TaylorExpansionBoxesAndVanishingOrders

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.TaylorSeriesIdealGeneration
open MvPowerSeries

theorem grading_rep {A σ : Type} [CommRing A] [Fintype σ] (x : σ → A) (G : ℕ → Set A) (hG : ∀ j > 0, ∀ m > 0, ∀ s ∈ G j, s ^ m ∈ G (j * m))
    (h : ∀ P : Ideal A, P.IsPrime → (∀ j > 0, G j ⊆ P) → ∀ i, x i ∈ P) :
    ∃ j > 0, ∃ (S : Finset A) (N : ℕ), (∀ s ∈ S, s ∈ G j) ∧ ∀ i, x i ^ N ∈ Ideal.span (S : Set A) := by
  classical
  have h1 : ∀ i, ∃ T : Finset A, (∀ s ∈ T, ∃ j > 0, s ∈ G j) ∧ ∃ n, x i ^ n ∈ Ideal.span (T : Set A) := by
    intro i
    have : x i ∈ (Ideal.span {s | ∃ j > 0, s ∈ G j}).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro P ⟨hle, hP⟩
      exact h P hP (fun j hj s hs => hle (Ideal.subset_span ⟨j, hj, hs⟩)) i
    obtain ⟨n, hn⟩ := this
    obtain ⟨T, hT, hm⟩ := Submodule.mem_span_finite_of_mem_span hn
    exact ⟨T, fun s hs => hT hs, n, hm⟩
  choose T hT n hn using h1
  have h2 : ∀ s : A, ∃ j > 0, s ∈ Finset.univ.biUnion T → s ∈ G j := by
    intro s
    by_cases hs : s ∈ Finset.univ.biUnion T
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hs
      obtain ⟨j, hj, hm⟩ := hT i s hi
      exact ⟨j, hj, fun _ => hm⟩
    · exact ⟨1, one_pos, fun h => (hs h).elim⟩
  choose j hj hm using h2
  have hProdPos : 0 < ∏ s ∈ Finset.univ.biUnion T, j s := Finset.prod_pos fun s _ => hj s
  have h3 : ∀ i, ∃ N, x i ^ N ∈ Ideal.span (((Finset.univ.biUnion T).image
      (fun s => s ^ ((∏ s ∈ Finset.univ.biUnion T, j s) / j s)) : Finset A) : Set A) := by
    intro i
    refine Ideal.mem_radical_of_pow_mem (m := n i) (Ideal.span_le.2 (fun s hs => ?_) (hn i))
    exact ⟨_, Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hs⟩, rfl⟩))⟩
  choose N hN using h3
  refine ⟨_, hProdPos, _, Finset.univ.sup N, fun s hs => ?_, fun i => Ideal.pow_mem_of_pow_mem _ (hN i) (Finset.le_sup (Finset.mem_univ i))⟩
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
  have hd := Finset.dvd_prod_of_mem j hr
  have := hG _ (hj r) _ (Nat.div_pos (Nat.le_of_dvd hProdPos hd) (hj r)) r (hm r hr)
  rwa [Nat.mul_div_cancel' hd] at this

theorem exists_field_hom_ker_eq_prime {k A : Type} [Field k] [CommRing A] [Algebra k A] (P : Ideal A) [P.IsPrime] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (φ : A →ₐ[k] L), ∀ a, φ a = 0 ↔ a ∈ P :=
  ⟨P.ResidueField, inferInstance, inferInstance, IsScalarTower.toAlgHom k A _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩

theorem eval_X_eq_zero_of_isAlgebraic {k K L σ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (φ : MvPowerSeries σ K →ₐ[k] L) (x : K →ₐ[k] L)
    (hx : ∀ a, x a = φ (C a)) (i : σ) (h : IsAlgebraic x.fieldRange (φ (X i))) : φ (X i) = 0 := by
  by_contra h0
  obtain ⟨p, hp, hWitness⟩ := h.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero h0)
  have hc : ∀ n, ∃ c, x c = (p.coeff n : L) := fun n => (p.coeff n).2
  choose c hc using hc
  have hu : IsUnit (∑ n ∈ Finset.range (p.natDegree + 1), C (c n) * X i ^ n : MvPowerSeries σ K) := by
    rw [isUnit_iff_constantCoeff, Finset.sum_range_succ']
    have : c 0 ≠ 0 := fun e => hp (Subtype.ext (by rw [← hc, e, map_zero]; rfl))
    simpa using this
  refine (hu.map φ).ne_zero ?_
  rw [Polynomial.aeval_eq_sum_range] at hWitness
  rw [map_sum, ← hWitness]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_pow, ← hx, hc]
  rfl

theorem ratio_scalar_descends {F σ : Type} [Field F] [CharZero F] [DecidableEq σ] (s : MvPowerSeries σ F) (i : σ)
    (h : ∀ l α, coeff α (if l = i then 1 else 0 : MvPowerSeries σ F) = (α l + 1) * coeff (α + Finsupp.single l 1) s) :
    s = C (constantCoeff s) + X i := by
  ext β
  by_cases h0 : β = 0
  · subst h0; simp
  · obtain ⟨l, hl⟩ : ∃ l, β l ≠ 0 := by
      by_contra hc
      exact h0 (Finsupp.ext fun l => by_contra fun e => hc ⟨l, e⟩)
    obtain ⟨α, rfl⟩ : ∃ α, β = α + Finsupp.single l 1 :=
      ⟨β - Finsupp.single l 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hl))).symm⟩
    have := h l α
    have hAddOneNeZero : ((α l : F) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
    rw [map_add, coeff_C, if_neg h0, zero_add, coeff_X]
    by_cases hli : l = i
    · subst hli
      rw [if_pos rfl, coeff_one] at this
      by_cases ha : α = 0
      · subst ha; simpa using this.symm
      · rw [if_neg ha] at this
        rw [if_neg (by simpa using ha)]
        exact (mul_eq_zero.1 this.symm).resolve_left hAddOneNeZero
    · rw [if_neg hli, map_zero] at this
      rw [if_neg]
      · exact (mul_eq_zero.1 this.symm).resolve_left hAddOneNeZero
      · intro e
        have := DFunLike.congr_fun e l
        simp [Finsupp.single_apply, Ne.symm hli] at this

section sec
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] (τ : F →ₐ[k] MvPowerSeries σ F)

theorem filteredWindow_mem_coefficientSpace {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : Set.range u ⊆ U) : filteredWindow τ u c ∈ filteredSeriesSet τ U := by
  refine ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, (Set.range_comp_subset_range _ _).trans h, ?_⟩
  exact (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => C (u i) * map (algebraMap F K) (τ (c i))).symm

theorem mul_mem_coefficientSpace2 {U V : Submodule k K} {s r : MvPowerSeries σ K} (hs : s ∈ filteredSeriesSet τ (U : Set K)) (hr : r ∈ filteredSeriesSet τ (V : Set K)) :
    s * r ∈ filteredSeriesSet τ ((U * V :) : Set K) := by
  obtain ⟨n, u, c, hu, rfl⟩ := hs
  obtain ⟨m, v, d, hWitness, rfl⟩ := hr
  have : filteredWindow τ u c * filteredWindow τ v d = filteredWindow τ (fun p : Fin n × Fin m => u p.1 * v p.2) (fun p => c p.1 * d p.2) := by
    simp only [filteredWindow, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  exact filteredWindow_mem_coefficientSpace τ _ _ (by rintro _ ⟨p, rfl⟩; exact Submodule.mul_mem_mul (hu ⟨_, rfl⟩) (hWitness ⟨_, rfl⟩))

theorem pow_succ_mem_coefficientSpace {U : Submodule k K} {s : MvPowerSeries σ K} (hs : s ∈ filteredSeriesSet τ (U : Set K)) (m : ℕ) :
    s ^ (m + 1) ∈ filteredSeriesSet τ ((U ^ (m + 1) :) : Set K) := by
  induction m with
  | zero => simpa using hs
  | succ m ih => rw [pow_succ s, pow_succ U]; exact mul_mem_coefficientSpace2 τ ih hs
end sec

theorem order_pow_mul {K σ : Type} [Field K] {s : MvPowerSeries σ K} {a : ℕ} (h : (a : ℕ∞) ≤ s.order) (m : ℕ) : ((a * m : ℕ) : ℕ∞) ≤ (s ^ m).order := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ, Nat.cast_add]
    exact (add_le_add ih h).trans le_order_mul

theorem vanishing_series_generate_ideal_proof : UniformBounds2.VanishingSeriesGenerateIdeal := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U hT _ a hI
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  refine grading_rep (fun i => (X i : MvPowerSeries (Fin q) K)) (fun j => {s | s ∈ filteredSeriesSet τ ((U ^ j :) : Set K) ∧ ((a * j : ℕ) : ℕ∞) ≤ s.order}) ?_ ?_
  · rintro j - m hm s ⟨h1, h2⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    refine ⟨?_, ?_⟩
    · rw [pow_mul]; exact pow_succ_mem_coefficientSpace τ h1 m
    · rw [← mul_assoc]; exact order_pow_mul h2 _
  · intro P hP hG i
    obtain ⟨L, _, _, φ, hφ⟩ := exists_field_hom_ker_eq_prime (k := k) P
    let x : K →ₐ[k] L := φ.comp (IsScalarTower.toAlgHom k K _)
    let f : F →ₐ[k] L := φ.comp ((mapAlgHom (IsScalarTower.toAlgHom k F K)).comp τ)
    have hx : ∀ b, x b = φ (C b) := fun _ => rfl
    have hf : ∀ b, f b = φ (map (algebraMap F K) (τ b)) := fun _ => rfl
    have h1 := hI L x f (fun j hj n u c hu ho => by
      have := (hφ _).2 (hG j hj ⟨⟨n, u, c, hu, rfl⟩, ho⟩)
      simpa only [filteredWindow, map_sum, map_mul, hx, hf] using this) (t i)
    have h2 : τ (t i) = C (t i) + X i := by
      have := ratio_scalar_descends (τ (t i)) i fun l α => by
        rw [← hT.shiftDerivation, hT.dual]
        split_ifs <;> simp
      rwa [hT.const] at this
    rw [hf, h2, map_add, map_add, map_C, map_X, ← hx] at h1
    have h3 : IsAlgebraic x.fieldRange (x (algebraMap F K (t i))) :=
      isAlgebraic_algebraMap (R := x.fieldRange) (A := L) ⟨_, _, rfl⟩
    exact (hφ _).1 (eval_X_eq_zero_of_isAlgebraic φ x hx i (by simpa using h1.sub h3))
end UniformBounds2.TaylorSeriesIdealGeneration
