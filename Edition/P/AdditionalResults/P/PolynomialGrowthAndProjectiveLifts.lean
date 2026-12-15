/- Reading edition
Defines polynomially bounded functions with closure properties, affine coordinates of
projective points, homogenization, lifts of maps along embeddings, height compatibility
and number field models for finitely many algebraic numbers.
-/

import P.AdditionalResults.H.HeightBoundsForHomogeneousMaps
import P.AdditionalResults.H.HomogeneousSpanOfEndomorphismMonomials
import P.AdditionalResults.A.AdelicHeightDistanceFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.T
open SupplementaryConditions.K
open ArithmeticBackground (Qbar)
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (CoordSpace K N)}

def PolynomiallyBounded3 (φ : ℕ → ℕ) : Prop := ∃ c, ∀ e, 2 ≤ e → φ e ≤ e ^ c
namespace PolynomiallyBounded3
variable {φ ψ : ℕ → ℕ}
theorem const (a : ℕ) : PolynomiallyBounded3 fun _ => a := ⟨a, fun _ h => (Nat.lt_pow_self h).le⟩
theorem id2 : PolynomiallyBounded3 fun e => e := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul : PolynomiallyBounded3 φ → PolynomiallyBounded3 ψ → PolynomiallyBounded3 fun e => φ e * ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ =>
  ⟨a + b, fun e c => pow_add e a b ▸ Nat.mul_le_mul (h e c) (h' e c)⟩
theorem pow (n : ℕ) : PolynomiallyBounded3 φ → PolynomiallyBounded3 fun e => φ e ^ n := fun ⟨a, h⟩ =>
  ⟨a * n, fun e c => pow_mul e a n ▸ Nat.pow_le_pow_left (h e c) n⟩
theorem add : PolynomiallyBounded3 φ → PolynomiallyBounded3 ψ → PolynomiallyBounded3 fun e => φ e + ψ e := fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b + 1, fun e c => by
  have := (h e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (h' e c).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (e ^ (a + b)) c
  rw [pow_succ]; beta_reduce; omega⟩
end PolynomiallyBounded3

def dehomogenize15 (x : CoordSpace K N) : Fin N → K := fun l => x l.succ / x 0
theorem cons_one_affine_eq_smul {x : CoordSpace K N} (h : x 0 ≠ 0) : consOne (dehomogenize15 x) = (x 0)⁻¹ • x :=
  funext (Fin.cases (inv_mul_cancel₀ h).symm fun _ => div_eq_inv_mul _ _)
theorem homogenize_comp_ringHom (s : K →+* L) (a : Fin N → K) : consOne (s ∘ a) = s ∘ consOne a := funext (Fin.cases (map_one s).symm fun _ => rfl)
theorem affine_map_comp (s : K →+* L) (x : CoordSpace K N) : dehomogenize15 (s ∘ x) = s ∘ dehomogenize15 x := funext fun _ => (map_div₀ s _ _).symm
theorem affine_smul {c : K} (h : c ≠ 0) (x : CoordSpace K N) : dehomogenize15 (c • x) = dehomogenize15 x := funext fun _ => mul_div_mul_left _ _ h
theorem hIdealNeBot5 (a : Fin N → K) : consOne a ≠ 0 := fun z => one_ne_zero (congrFun z 0)
theorem exists_homogenization7 [CharZero K] {A : MvPolynomial (Fin N) K} (h : A.totalDegree ≤ m) : ∃ G : ProjPolynomial K N, G.IsHomogeneous m ∧
    (A ≠ 0 → G ≠ 0) ∧ ∀ x, x 0 ≠ 0 → eval x G = x 0 ^ m * eval (dehomogenize15 x) A := by
  have u : (∑ i ∈ Finset.range (A.totalDegree + 1), MvPolynomial.X 0 ^ (m - i) * rename Fin.succ (homogeneousComponent i A) :
      ProjPolynomial K N).IsHomogeneous m := IsHomogeneous.sum _ _ _ fun i a => by
    have := (isHomogeneous_X_pow (R := K) (0 : Fin (N + 1)) (m - i)).mul
      ((homogeneousComponent_isHomogeneous i A).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel ((Nat.le_of_lt_succ (Finset.mem_range.1 a)).trans h)] at this
  generalize hG : (∑ i ∈ _, _ : ProjPolynomial K N) = G at u
  have v : ∀ a, eval (consOne a) G = eval a A := fun a => by
    conv_rhs => rw [← sum_homogeneousComponent A]
    rw [← hG, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, eval_X, eval_rename]
    exact (congrArg (· * _) (one_pow _)).trans (one_mul _)
  exact ⟨G, u, fun n z => n (MvPolynomial.funext fun a => by rw [← v, z, map_zero, map_zero]), fun x n => by
    rw [← v, ← eval_smul_of_isHomogeneous2 u, cons_one_affine_eq_smul n, smul_inv_smul₀ n]⟩
theorem adapted_eval_ne_zero (s : K →+* L) {H : ProjPolynomial L N} (h : H.IsHomogeneous m) (n : H ≠ 0) : IsAdapted m X fun x => eval (s ∘ x) H ≠ 0 := by
  obtain ⟨μ, hμ⟩ := ne_zero_iff.1 n
  obtain ⟨φ, Φ, a, -, b⟩ := exists_coeff_descent_separating (σ := Fin (N + 1)) s hμ
  exact ⟨Φ H, m, ne_zero_iff.2 ⟨μ, (b H).1 μ ▸ a⟩, (b H).2.1 m h, le_rfl, fun x _ z w => z (by rw [(b H).2.2, w, map_zero])⟩
theorem isAdapted_coord_zero : IsAdapted 1 X fun x => x 0 ≠ 0 :=
  ⟨_, 1, X_ne_zero 0, isHomogeneous_X _ _, le_rfl, fun _ _ z => by simpa using z⟩
theorem adapted_affine_eval_ne_zero [CharZero L] (s : K →+* L) {A : MvPolynomial (Fin N) L} (h : A.totalDegree ≤ m) (n : A ≠ 0) :
    IsAdapted m X fun x => x 0 ≠ 0 → eval (s ∘ dehomogenize15 x) A ≠ 0 :=
  let ⟨_, a, b, c⟩ := exists_homogenization7 h
  (adapted_eval_ne_zero s a (b n)).mono le_rfl subset_rfl fun x _ z w =>
    affine_map_comp s x ▸ right_ne_zero_of_mul (c (s ∘ x) ((map_ne_zero s).2 w) ▸ z)
section
variable {σ : K →+* Qbar} {f : HomogeneousSelfMap K N e} {g : ArithmeticBackground.HomogeneousSelfMap Qbar N}
theorem exists_lift12 (σ : K →+* Qbar) (f : HomogeneousSelfMap K N e) (h : 0 < e) : ∃ g, Lift σ f g :=
  ⟨⟨(f.map σ).F, e, h, (f.map σ).hom, fun _ a => by_contra fun n => (f.map σ).arithmeticAction_ne_zero n (funext a)⟩, rfl, fun _ => rfl⟩
theorem lift_apply_comp (h : Lift σ f g) (x : CoordSpace K N) : g.map_mem2 (σ ∘ x) = σ ∘ f.act2 x :=
  funext fun i => (congrArg _ (h.2 i)).trans (eval_map_comp2 σ _ x)
theorem lift_den_comp (h : Lift σ f g) (a : Fin N → K) : den g (σ ∘ a) = σ (f.act2 (consOne a) 0) := by
  rw [den, homogenize_comp_ringHom, lift_apply_comp h]; rfl
theorem lift_action_comp (h : Lift σ f g) (a : Fin N → K) : act2 g (σ ∘ a) = σ ∘ dehomogenize15 (f.act2 (consOne a)) := by
  rw [← affine_map_comp, ← lift_apply_comp h, ← homogenize_comp_ringHom]; rfl
theorem lift_map_of_comp {s : K →+* L} {j : L →+* Qbar} (h : Lift (j.comp s) f g) : Lift j (f.map s) g :=
  ⟨h.1, fun i => (h.2 i).trans (map_map _ _ _).symm⟩
end
variable [NumberField K]
theorem height_comp_eq (H : HeightAxioms2) (σ : K →+* Qbar) (a : Fin N → K) : projLogHeight (σ ∘ a) = ht (consOne a) := by rw [projLogHeight, homogenize_comp_ringHom, H.1, ht]
theorem height_affine_comp_eq (H : HeightAxioms2) (σ : K →+* Qbar) {x : CoordSpace K N} (h : x 0 ≠ 0) : projLogHeight (σ ∘ dehomogenize15 x) = ht x := by
  rw [height_comp_eq H, cons_one_affine_eq_smul h]; exact logHouse_smul _ (inv_ne_zero h)
def hFlatRep (σ : K →+* Qbar) : IntermediateField ℚ Qbar := σ.toRatAlgHom.fieldRange
theorem finrank_fieldRange_eq2 (σ : K →+* Qbar) : finrank ℚ (hFlatRep σ) = finrank ℚ K :=
  (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finrank_eq.symm
theorem finiteDimensional_rat_range (σ : K →+* Qbar) : FiniteDimensional ℚ (hFlatRep σ) :=
  Module.finite_of_finrank_pos (finrank_fieldRange_eq2 σ ▸ Module.finrank_pos)
theorem exists_numberField_model {ι : Type} [Fintype ι] (σ : K →+* Qbar) (a : ι → Qbar) : ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (j : L →+* Qbar) (s : K →+* L) (x : ι → L), j.comp s = σ ∧ j ∘ x = a :=
  have := finiteDimensional_rat_range σ
  ⟨↥(hFlatRep σ ⊔ IntermediateField.adjoin ℚ (Set.range a)), inferInstance, NumberField.of_module_finite ℚ _, algebraMap _ _,
    σ.codRestrict _ fun t => (le_sup_left : hFlatRep σ ≤ _) ⟨t, rfl⟩,
    fun i => ⟨a i, (le_sup_right : _ ≤ hFlatRep σ ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩, rfl, rfl⟩

theorem polynomial_height_bound (H : HeightAxioms2) : LiftHeightGrowth := by
  intro N
  have p : PolynomiallyBounded3 fun e => SupplementaryConditions.X.hMeasB N e + e := ((PolynomiallyBounded3.const _).mul (PolynomiallyBounded3.id2.mul ((PolynomiallyBounded3.const _).mul (PolynomiallyBounded3.id2.pow N)))).add PolynomiallyBounded3.id2
  obtain ⟨c, hc⟩ := (PolynomiallyBounded3.const 2).mul (p.add ((PolynomiallyBounded3.const 4).mul
    (((PolynomiallyBounded3.const ((N + 1) ^ 2)).mul ((p.add (PolynomiallyBounded3.const 1)).pow (N + 1))).pow 2)))
  refine ⟨c, fun K _ _ e f X Y U e2 hPlaceExt h a b hGauss σ g hIgnore z z0 => ?_⟩
  replace hc : 2 * (SupplementaryConditions.X.hMeasB N e + e + constantLift N (SupplementaryConditions.X.hMeasB N e + e)) ≤ e ^ c := hc e e2
  obtain ⟨L, _, _, j, s, z, rfl, rfl⟩ := exists_numberField_model σ z
  replace hIgnore := lift_map_of_comp hIgnore
  rw [lift_den_comp hIgnore, map_ne_zero] at z0
  rw [lift_action_comp hIgnore, height_affine_comp_eq H _ z0, height_comp_eq H]
  refine (height_map_lower_bound (m := SupplementaryConditions.X.hMeasB N e) (fun i => by
      obtain ⟨A, -, w⟩ := SupplementaryConditions.X.finite_span_of_slot_degree_bounds (f.map s) (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩) (h.map s)
    ((generalPosition_image_iff s).2 (hGauss.mono (by omega) subset_rfl)) (a.map s) (b.map s) (hIdealNeBot5 z)).trans (add_le_add_right ?_ _)
  have : (2 * constantLift N (SupplementaryConditions.X.hMeasB N e + e) : ℝ) ≤ e ^ c := by exact_mod_cast le_trans (by omega) hc
  nlinarith [Nat.cast_nonneg (α := ℝ) (constantLift N (SupplementaryConditions.X.hMeasB N e + e))]

end SupplementaryConditions.T
