/- Reading edition
Bounds Frobenius substitutions and products in Witt weight submodules. The first
Frobenius weight bound is a wrapper around an imported theorem with the same name.
It defines the Frobenius constant coefficient and rewrites its value on Witt
variables. It also bounds products and power differences modulo submodule sums.
Warning: the namespace name states quotient and determinant bounds not proved here.
-/

import P.ExplicitBounds.F.FrobeniusLiftConstructionBounds
import P.ExplicitBounds.W.WeightedRelationNullMembership
import P.ExplicitBounds.P.PeriodTransferConditions
import P.ExplicitBounds.W.WittConstantFrobeniusPower
import P.ExplicitBounds.W.WittVectorAndLatticeBoundInputs

noncomputable section

namespace ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial Construction6

section placeEmbedding
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem frobenius_lift_mem_weight_of_vars_le (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K F ∈ weightAtMost p _ K τ (t₀ * F.totalDegree) :=
  ArithBounds.AbcCriteria.frobenius_lift_mem_weight_of_vars_le m F τ t₀ ht hτ

theorem frobenius_lift_variable_mem_weight_at_most (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p _ K τ (τ l) := by
  simpa using frobenius_lift_mem_weight_of_vars_le (p := p) (K := K) m (X l) τ (τ l) hl
    fun l' hl' => by rw [vars_X, Finset.mem_singleton] at hl'; rw [hl']

end placeEmbedding

section frobenius
variable {p : ℕ} [Fact p.Prime]

def frobeniusConstantCoeff2 (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem frobenius_constant_coeff_apply (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    frobeniusConstantCoeff2 R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem frobenius_constant_coeff_eval_witt {ι γ : Type} (m : ℕ) (y : γ → ι)
    (P : MvPolynomial γ (WittVector p K)) :
    frobeniusConstantCoeff2 (CoordPolynomial K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => wittVariables p (fun _ : ι => m + 1) K (y l)) P) =
      wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (rename y (map (frobeniusConstantCoeff2 K m) P)) := by
  have h : (frobeniusConstantCoeff2 (CoordPolynomial K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => wittVariables p (fun _ : ι => m + 1) K (y l)) =
      (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K).toRingHom.comp
        ((rename y).toRingHom.comp (map (frobeniusConstantCoeff2 K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, frobenius_constant_coeff_apply,
        WittVector.map_coeff, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, wittFrobeniusSubstitution,
        aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', frobenius_constant_coeff_apply, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, wittFrobeniusSubstitution, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

end frobenius

section WittWeights
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem prod_mem_weight_at_most_sum {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → CoordPolynomial K dep)
    (b : ι' → ℝ) (h : ∀ i ∈ S, f i ∈ weightAtMost p dep K ω (b i)) :
    ∏ i ∈ S, f i ∈ weightAtMost p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weightAtMost2 (p := p) (dep := dep) (K := K) (ω := ω) le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weightAtMost (h j (Finset.mem_insert_self j S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pow_sub_pow_mem_mul_weight_at_most2 {M : Submodule K (CoordPolynomial K dep)} {x y : CoordPolynomial K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ weightAtMost p dep K 1 c) (hy : y ∈ weightAtMost p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
    x ^ E - y ^ E ∈ M * weightAtMost p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ weightAtMost p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine weightAtMost_mono6 ?_ (mul_mem_weightAtMost (pow_mem_weight_le hx i) (pow_mem_weight_le hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem prod_sub_prod_mem_mul_weight_at_most {ι' : Type} {M : Submodule K (CoordPolynomial K dep)} (S : Finset ι')
    (f g : ι' → CoordPolynomial K dep) {c s : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ weightAtMost p dep K 1 c)
    (hg : ∀ i ∈ S, g i ∈ weightAtMost p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * weightAtMost p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * weightAtMost p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hProdMem : ∏ i ∈ S, g i ∈ weightAtMost p dep K 1 (S.card * c) := by
      have := prod_mem_weight_at_most_sum S g (fun _ => c) fun i hi => hg i (Finset.mem_insert_of_mem hi)
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    rw [show f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i by ring]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem (mem_product_weightAtMost_mono le_rfl ?_ (mul_mem_product_weightAtMost2
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (hf j (Finset.mem_insert_self j S))))
      (mem_product_weightAtMost_mono le_rfl ?_
        (mul_mem_product_weightAtMost2 (hfg j (Finset.mem_insert_self j S)) hProdMem)) <;>
      · push_cast
        linarith

theorem span_mul_weight_at_most_le_of_mem {M : Submodule K (CoordPolynomial K dep)} {y : CoordPolynomial K dep} {s t : ℝ}
    (hy : y ∈ M * weightAtMost p dep K 1 s) :
    Submodule.span K {y} * weightAtMost p dep K 1 t ≤ M * weightAtMost p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (mul_mem_product_weightAtMost2 hy hb)

private theorem prod_mul_mem_sup_of_partial_relations {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (CoordPolynomial K dep)) (N Z : Submodule K (CoordPolynomial K dep)) (g : ι' → CoordPolynomial K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weightAtMost p dep K 1 c₁) (hg : ∀ i, g i ∈ weightAtMost p dep K 1 c₂)
    (hDataZ : ∀ q : ι' → CoordPolynomial K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → CoordPolynomial K dep, (∀ i, z i ∈ weightAtMost p dep K 1 c₁) →
      (∀ i ∈ S, z i ∈ (V i ⊔ N) * weightAtMost p dep K 1 c) → (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈
        (Z ⊔ N) * weightAtMost p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  classical
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    exact mem_product_weightAtMost_of_mem (by simpa using hA)
      (Submodule.mem_sup_left (hDataZ z fun i => hz i (Finset.notMem_empty i)))
  | insert j S hj ih =>
    intro z hz₁ hzMem hzV
    let updateProd : CoordPolynomial K dep → CoordPolynomial K dep := fun y => ∏ i, g i * Function.update z j y i
    have hLinear : ∀ y, updateProd y = y * updateProd 1 := by
      have h : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
          ∏ i ∈ Finset.univ.erase j, g i * z i := fun w =>
        Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      intro y
      simp only [updateProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, h]
      ring
    have hφ : updateProd 1 ∈ weightAtMost p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := prod_mem_weight_at_most_sum Finset.univ (fun i => g i * Function.update z j 1 i)
        (fun _ => c₂ + c₁) fun i _ => mul_mem_weightAtMost (hg i) (by
          rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact one_mem_weightAtMost2 hc₁
          · rw [Function.update_of_ne hij]; exact hz₁ i)
      rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]; push_cast; ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have hz : ∏ i, g i * z i = z j * updateProd 1 := by
      rw [← hLinear]; simp only [updateProd, Function.update_eq_self]
    rw [hz]
    refine Submodule.mul_induction_on (C := fun y => y * updateProd 1 ∈
        (Z ⊔ N) * weightAtMost p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
      (hzMem j (Finset.mem_insert_self j S)) (fun v hvMem b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 hvMem
      have h1 : v₁ * updateProd 1 ∈
          (Z ⊔ N) * weightAtMost p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
        rw [← hLinear]
        refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hV i hv₁
          · rw [Function.update_of_ne hij]; exact hz₁ i
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
          exact hzMem i (Finset.mem_insert_of_mem hi)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hv₁
          · rw [Function.update_of_ne hij]
            exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
      have h2 : n₁ * updateProd 1 ∈ (Z ⊔ N) * weightAtMost p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
        mem_product_weightAtMost_mono le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
      rw [show (v₁ + n₁) * b * updateProd 1 = v₁ * updateProd 1 * b + n₁ * updateProd 1 * b by ring]
      refine add_mem (mem_product_weightAtMost_mono le_rfl ?_ (mul_mem_product_weightAtMost2 h1 hb))
        (mem_product_weightAtMost_mono le_rfl ?_ (mul_mem_product_weightAtMost2 h2 hb)) <;>
        rw [hcard] <;> linarith
    · rw [add_mul]
      exact add_mem hx hy

theorem prod_mul_mem_sup_mul_weight_at_most {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (CoordPolynomial K dep)) (N Z : Submodule K (CoordPolynomial K dep)) (g z : ι' → CoordPolynomial K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weightAtMost p dep K 1 c₁) (hg : ∀ i, g i ∈ weightAtMost p dep K 1 c₂)
    (hDataZ : ∀ q : ι' → CoordPolynomial K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * weightAtMost p dep K 1 c) (hz₁ : ∀ i, z i ∈ weightAtMost p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * weightAtMost p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := prod_mul_mem_sup_of_partial_relations V N Z g hc hc₁ hc₂ hV hg hDataZ Finset.univ z hz₁
    (fun i _ => hz i) (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  exact mem_product_weightAtMost_mono le_rfl (le_of_eq (by ring)) h

end WittWeights

section GenericChoice
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem lifted_denominator_succ {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    denominatorPower p K (m + 1) (β := β) den =
      wittFrobeniusSubstitution p _ K (rename Sum.inl (map (frobeniusConstantCoeff2 K m) den)) := by
  rw [← frobenius_constant_coeff_eval_witt m Sum.inl den, frobenius_constant_coeff_apply, denominatorPower, wittEval,
    MvPolynomial.algebraMap_eq, Nat.add_sub_cancel, coe_eval₂Hom]

omit [Fact p.Prime] [CharP K p] in
theorem left_variable_eq_frobenius_lift {α β : Type} (n : ℕ) (a : α) :
    coordinatePower p K n (β := β) a = wittFrobeniusSubstitution p _ K (X (.inl a)) := by
  rw [coordinatePower, wittFrobeniusSubstitution, aeval_X]

end GenericChoice

theorem total_degree_map_le {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

end ArithBounds.PeriodBounds.QuotientAndDeterminantSizeBounds
