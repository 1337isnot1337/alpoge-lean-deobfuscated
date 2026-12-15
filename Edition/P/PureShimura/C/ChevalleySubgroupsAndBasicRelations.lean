/- Reading edition
Introduces admissible coefficient rings and develops basic membership, monotonicity,
invertibility and grading lemmas for torus, unipotent and generated submonoids, assembling
them into the standard Chevalley commutation relations and torus–unipotent factorization.
-/

import P.PureShimura.T.TorusAndRootElementCommutation
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub S : Set (Fin l → ℤ)} {g t : SquareMatrix n R}

variable (H R) in
structure IsGoodRing : Prop extends TaggedIndex H R where
  standard_statement : Std H
  coordStepRel_spec : ∀ {i j m ν}, LocalPowers H i j m ν → IsUnit (m : R)
  sep : ∃ μ, ∀ a b, H.wt a ≠ H.wt b → IsUnit ((H.wt a ⬝ᵥ μ - H.wt b ⬝ᵥ μ : ℤ) : R)
theorem gen {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) (h : ∀ i, v i ≠ 0) : ∃ μ, ∀ i, v i ⬝ᵥ μ ≠ 0 := by
  by_contra! e
  have ev : ∀ i μ, MvPolynomial.eval μ (∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) = v i ⬝ᵥ μ := by simp [dotProduct]
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (MvPolynomial.funext
    (p := ∏ i, ∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) (q := 0) fun μ => by
      obtain ⟨i, hi⟩ := e μ
      rw [map_prod, map_zero]; exact Finset.prod_eq_zero (Finset.mem_univ i) ((ev i μ).trans hi))
  exact h i (dotProduct_self_eq_zero.1 (by rw [← ev, hi, map_zero]))
theorem LocalPowers.mEq (c : LocalPowers H i j m ν) : m = (H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i := by
  have := congrFun₂ c.monoElt i i
  simp only [Matrix.smul_apply, diagonal_apply_eq, c.two, smul_eq_mul] at this
  omega
theorem Std.exists_factorial_bound2 (σ : Std H) : ∃ c, 0 < c ∧ (∀ {i j m ν}, LocalPowers H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → IsGoodRing H R := by
  obtain ⟨μ, hμ⟩ := gen (fun p : {p : Fin n × Fin n // H.wt p.1 ≠ H.wt p.2} => H.wt p.1.1 - H.wt p.1.2) fun p => sub_ne_zero.2 p.2
  obtain ⟨c, hc⟩ := Finite.exists_le fun p : Fin n × Fin n =>
    ((H.L.c p.1 * H.L.c p.2 - H.L.c p.2 * H.L.c p.1) p.1 p.1).natAbs + (H.wt p.1 ⬝ᵥ μ - H.wt p.2 ⬝ᵥ μ).natAbs
  have h1 : ∀ {i j m ν}, LocalPowers H i j m ν → m.natAbs ≤ c := fun {i j _ _} d => by
    rw [d.mEq]; exact le_of_add_le_left (hc (i, j))
  exact ⟨(PureShimura2.killingMatrix2 H.L ℤ).det.natAbs + 3 + c, by omega, fun d => (h1 d).trans le_add_self, fun c' e R _ u =>
    ⟨σ.hRelation3 (le_of_add_le_left e) u, σ, fun d => det_unit_and_eq_inv_mul_vec u d.ne ((h1 d).trans (le_of_add_le_right e)), μ, fun a b f =>
      det_unit_and_eq_inv_mul_vec u (by rw [← sub_dotProduct]; exact hμ ⟨(a, b), f⟩) ((le_of_add_le_right (hc (a, b))).trans (le_of_add_le_right e))⟩⟩
theorem IsGoodRing.map (γ : IsGoodRing H R) {R' : Type} [CommRing R'] (φ : R →+* R') : IsGoodRing H R' :=
  ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, by
    rw [killing_det_cast, ← map_intCast φ, ← killing_det_cast]; exact γ.killingMatrix2.map φ, fun i hi => by
      have := congrArg (Int.castRingHom R').mapMatrix (γ.standard_statement.ResidueVector i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from coeff_operator_eigen_eq i] at this
      rw [coeff_operator_eigen_eq]; exact this⟩, γ.standard_statement, fun d => map_intCast φ _ ▸ (γ.coordStepRel_spec d).map φ,
    γ.sep.imp fun _ h a b e => map_intCast φ _ ▸ (h a b e).map φ⟩
theorem Std.exists_sl2_data (σ : Std H) (hi : H.wt i ≠ 0) : ∃ j m ν, LocalPowers H i j m ν := ⟨_, σ.coordStepRel_spec hi (σ.of_equiv2 i).choose_spec.1⟩

theorem rootElt_mem_U (hi : H.wt i ≠ 0) (h : H.wt i ∈ Ψ) {a : R} (ha : a ∈ A) : x H i a ∈ U H A Ψ :=
  Submonoid.subset_closure ⟨i, hi, h, a, ha, rfl⟩
theorem torusElt_mem_T (ν) {u : Rˣ} (h : u.1 ∈ A) (h' : u⁻¹.1 ∈ A) : H.scale2 ν u ∈ T H A := Submonoid.subset_closure ⟨ν, u, h, h', rfl⟩
theorem unipotentSubmonoid_le {M : Submonoid (SquareMatrix n R)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, x H i a ∈ M) : U H A Ψ ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact h i a b c d)
theorem add_bound_le_pow {M : Submonoid (SquareMatrix n R)} (h : ∀ ν (u : Rˣ), u.1 ∈ A → u⁻¹.1 ∈ A → H.scale2 ν u ∈ M) : T H A ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨ν, u, a, b, rfl⟩; exact h ν u a b)
theorem U_mono (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ PsiSub) : U H A Ψ ≤ U H A PsiSub := unipotentSubmonoid_le fun i a b _ c => rootElt_mem_U a (h i a b) c
theorem T_le_G : T H A ≤ G H Λ A := le_sup_left
theorem U_le_G : U H A Λ ≤ G H Λ A := le_sup_right
theorem upper_le_G : Upper H Λ A ν ≤ G H Λ A := (U_mono fun _ _ a => a.1).trans U_le_G
theorem rootElt_mem_G (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) : x H i a ∈ G H Λ A := U_le_G (rootElt_mem_U hi h ha)
theorem G_mono {Λ' : AuxVar2 l} (h : Λ ≤ Λ') : G H Λ A ≤ G H Λ' A := sup_le_sup_left (U_mono fun _ _ a => h a) _
theorem G_induction {p : SquareMatrix n R → Prop} (h1 : p 1) (ht : ∀ t ∈ T H A, ∀ g ∈ G H Λ A, p g → p (t * g))
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, ∀ g ∈ G H Λ A, p g → p (x H i a * g)) (hg : g ∈ G H Λ A) : p g := by
  have e : G H Λ A = Submonoid.closure (_ ∪ _) := (Submonoid.closure_union _ _).symm
  rw [e] at hg
  induction hg using Submonoid.closure_induction_left with
  | one => exact h1
  | mul_left y hy g hg ih =>
    rcases hy with hy | ⟨i, a, b, c, d, rfl⟩
    exacts [ht y (Submonoid.subset_closure hy) g (e.ge hg) ih, hx i a b c d g (e.ge hg) ih]
def unitsSubmonoid {X : Type} [Monoid X] (M : Submonoid X) : Submonoid X where
  carrier := {g | ∃ g' ∈ M, g * g' = 1 ∧ g' * g = 1}
  one_mem' := ⟨1, one_mem _, one_mul _, one_mul _⟩
  mul_mem' := fun {a b} ⟨a', a1, a2, a3⟩ ⟨b', b1, b2, first_index_card_le_two_pow_T⟩ => ⟨b' * a', mul_mem b1 a1,
    by rw [mul_assoc, ← mul_assoc b, b2, one_mul, a2], by rw [mul_assoc, ← mul_assoc a', a3, one_mul, first_index_card_le_two_pow_T]⟩
theorem T_le_units : T H A ≤ unitsSubmonoid (T H A) := add_bound_le_pow fun ν u a b => ⟨_, torusElt_mem_T ν (u := u⁻¹) b a, by simp [tensorPow_mul, tensorPow_one]⟩
theorem TaggedIndex.exists_inv_mem (γ : TaggedIndex H R) : U H A Ψ ≤ unitsSubmonoid (U H A Ψ) := unipotentSubmonoid_le fun i a b c d =>
  ⟨_, rootElt_mem_U a b (neg_mem d), by simp [γ.root_mul_root a, rootElt_zero]⟩
theorem TaggedIndex.G_le_units (γ : TaggedIndex H R) : G H Λ A ≤ unitsSubmonoid (G H Λ A) :=
  sup_le (fun _ h => (T_le_units h).imp fun _ a => ⟨T_le_G a.1, a.2⟩) fun _ h => (γ.exists_inv_mem h).imp fun _ a => ⟨U_le_G a.1, a.2⟩
theorem diagonal_mem_graded (h : 0 ∈ S) (d : Fin n → R) : diagonal d ∈ TaggedSlotIndex H R S := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e])
theorem rootElt_sub_one_mem (h : H.wt i ∈ S) (h' : H.wt i + H.wt i ∈ S) (a : R) : x H i a - 1 ∈ TaggedSlotIndex H R S := by
  rw [x, add_assoc, add_sub_cancel_left, pow_two (ad H.L R (Pi.single i 1))]
  exact add_mem (Submodule.smul_mem _ _ (ad_single_mem_graded h)) (Submodule.smul_mem _ _
    (mul_mem_graded_of_add_mem (ad_single_mem_graded (S := {H.wt i}) rfl) (ad_single_mem_graded (S := {H.wt i}) rfl) (by rintro _ rfl _ rfl; exact h')))
theorem mem_of_sub_one_mem (h0 : 0 ∈ S) (h : g - 1 ∈ TaggedSlotIndex H R S) : g ∈ TaggedSlotIndex H R S := sub_add_cancel g 1 ▸ add_mem h (diagonal_mem_graded h0 _)
variable (H R) in
def heightSubmodule (C : AddSubmonoid (Fin l → ℤ)) : Submonoid (SquareMatrix n R) where
  carrier := {g | harm H.L g ∧ g ∈ TaggedSlotIndex H R C}
  one_mem' := ⟨limMatrix_const_one, diagonal_mem_graded (zero_mem C) _⟩
  mul_mem' := fun a b => ⟨a.1.mul b.1, mul_mem_graded_of_add_mem a.2 b.2 fun _ c _ d => add_mem c d⟩
theorem T_le_heightSubmodule (C) : T H A ≤ heightSubmodule H R C := add_bound_le_pow fun ν u _ _ => ⟨torusElt_preserves_bracket ν u, diagonal_mem_graded (zero_mem C) _⟩
theorem TaggedIndex.U_le_heightSubmodule (γ : TaggedIndex H R) {C : AddSubmonoid (Fin l → ℤ)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ C) : U H A Ψ ≤ heightSubmodule H R C :=
  unipotentSubmonoid_le fun i a b c _ => ⟨γ.rootElt_preserves_bracket a c, mem_of_sub_one_mem (zero_mem C) (rootElt_sub_one_mem (h i a b) (add_mem (h i a b) (h i a b)) c)⟩
theorem TaggedIndex.G_le_heightSubmodule (γ : TaggedIndex H R) : G H Λ A ≤ heightSubmodule H R Λ.toAddSubmonoid := sup_le (T_le_heightSubmodule _) (γ.U_le_heightSubmodule fun _ _ a => a)
theorem TaggedIndex.mem_lieAut_of_mem_G (γ : TaggedIndex H R) (h : g ∈ G H Λ A) : Lie.isAutomorphismMatrix H.L g :=
  let ⟨g', _, a, b⟩ := γ.G_le_units h; ⟨⟨⟨g, g', a, b⟩, rfl⟩, (γ.G_le_heightSubmodule h).1⟩
theorem G_entries_mem (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (exists_unit_preimage_of_mem_G A h2 Λ).ge h; exact (g a b).2
theorem mul_rootElt_of_monomial_column (h : harm H.L g) (e : ∀ a, a ≠ j → g a i = 0) (a : R) : g * x H i a = x H j (g j i * a) * g := mul_rootElt_of_mul_ad (by
  rw [h, ← smul_mul_assoc, ← ad_smul]
  congr 2
  ext b
  by_cases f : b = j <;> simp [f, e]) a
theorem exists_diagonal_of_mem_T (h : t ∈ T H A) : ∃ d, t = diagonal d :=
  (add_bound_le_pow (M := MonoidHom.mrange (diagonalRingHom (Fin n) R)) (fun _ _ _ _ => ⟨_, rfl⟩) h).imp fun _ a => a.symm
theorem torus_mul_rootElt (h : t ∈ T H A) (i) (a : R) : t * x H i a = x H i (t i i * a) * t :=
  mul_rootElt_of_monomial_column (T_le_heightSubmodule ⊤ h).1 (fun b e => by obtain ⟨d, rfl⟩ := exists_diagonal_of_mem_T h; exact diagonal_apply_ne _ e) a
theorem TaggedIndex.mem_upper_iff (γ : TaggedIndex H R) : g ∈ Upper H Λ ⊤ ν ↔ harm H.L g ∧ g - 1 ∈ TaggedSlotIndex H R (affineLineGrading Λ ν 0) :=
  have := γ.unipotentRadical_eq_closure (S := Λ) (ν := ν) fun _ a _ b => add_mem a b
  ⟨fun h => this.ge h, fun h => this.le h⟩

theorem IsGoodRing.mul_eq_smul_one_of_reverse (γ : IsGoodRing H R) (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (e : H.wt i + H.wt j ≠ 0) (a b : R) :
    ∃ y ∈ U H ⊤ {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j}, x H i a * x H j b = x H j b * x H i a * y := by
  obtain ⟨ν, h1, h2⟩ := γ.standard_statement.cellsFromWires hi hj e
  let S : ℕ → ℕ → Set (Fin l → ℤ) := fun s t => {v | ∃ p q : ℕ, v = (p + s) • H.wt i + (q + t) • H.wt j}
  have k : ∀ s t s' t', ∀ v ∈ S s t, ∀ w ∈ S s' t', v + w ∈ S (s + s') (t + t') := by
    rintro s t s' t' _ ⟨p, q, rfl⟩ _ ⟨p', q', rfl⟩; exact ⟨p + p', q + q', by module⟩
  have z : ∀ s t, ∀ v ∈ S s t, v ∈ S 0 0 := by rintro s t _ ⟨p, q, rfl⟩; exact ⟨p + s, q + t, rfl⟩
  have P : ∀ a : R, x H i a - 1 ∈ TaggedSlotIndex H R (S 1 0) := rootElt_sub_one_mem ⟨0, 0, by module⟩ ⟨1, 0, by module⟩
  have Q : ∀ a : R, x H j a - 1 ∈ TaggedSlotIndex H R (S 0 1) := rootElt_sub_one_mem ⟨0, 0, by module⟩ ⟨0, 1, by module⟩
  have o : (0 : Fin l → ℤ) ∈ S 0 0 := ⟨0, 0, by module⟩
  have e1 : x H i (-a) * x H j (-b) * (x H j b * x H i a) = 1 := by
    rw [mul_assoc, ← mul_assoc (x H j _)]; simp [γ.root_mul_root hi, γ.root_mul_root hj, rootElt_zero]
  refine ⟨x H i (-a) * x H j (-b) * (x H i a * x H j b), U_mono (fun _ _ a => a.1) ((γ.unipotentRadical_eq_closure (S := S 1 1) (ν := ν)
    fun v a w b => k 1 1 0 0 v a w (z _ _ w b)).le ⟨((γ.rootElt_preserves_bracket hi _).mul (γ.rootElt_preserves_bracket hj _)).mul ((γ.rootElt_preserves_bracket hi _).mul (γ.rootElt_preserves_bracket hj _)), ?_⟩),
    by rw [← mul_assoc, mul_eq_one_comm.1 e1, one_mul]⟩
  rw [← e1, ← mul_sub, show x H i a * x H j b - x H j b * x H i a =
    (x H i a - 1) * (x H j b - 1) - (x H j b - 1) * (x H i a - 1) by noncomm_ring]
  refine mem_of_subset2 (mul_mem_graded_of_add_mem (mul_mem_graded_of_add_mem (mem_of_sub_one_mem o (mem_of_subset2 (P _) (z _ _))) (mem_of_sub_one_mem o (mem_of_subset2 (Q _) (z _ _))) (k 0 0 0 0))
    (sub_mem (mul_mem_graded_of_add_mem (P a) (Q b) (k 1 0 0 1)) (mul_mem_graded_of_add_mem (Q b) (P a) (k 0 1 1 0))) (k 0 0 1 1)) fun v h => ⟨h, ?_⟩
  obtain ⟨p, q, rfl⟩ := h
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_zero]
  positivity
theorem K_eq_G_top (h2 : IsUnit (2 : R)) : H.K A = G H ⊤ A := by
  rw [G, T, U, ← Submonoid.closure_union, WeightedLieData.K]
  refine congrArg _ (Set.ext fun g => or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨i, a, b, c, h, d, rfl⟩
    exact ⟨i, a, trivial, b, c, by rw [x, ← h2.mul_left_cancel (d.trans (Ring.mul_inverse_cancel _ h2).symm)]⟩
  · rintro ⟨i, a, -, b, c, rfl⟩
    exact ⟨i, a, b, c, _, Ring.mul_inverse_cancel _ h2, rfl⟩

theorem kernel_generators : BoundedSeminormKernelGenerators := fun n l H σ => by
  obtain ⟨c, c0, c1, c2⟩ := σ.exists_factorial_bound2
  refine ⟨c, c0, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.scaleParameter
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨K_eq_G_top γ'.two, fun g h => ⟨γ'.mem_lieAut_of_mem_G h, G_entries_mem γ.two h, (γ'.G_le_units h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.root_mul_root hi, (σ.of_equiv2 i).imp fun _ a => a.1, fun ν u a => torusElt_mul_rootElt ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.mul_eq_smul_one_of_reverse hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (unipotent_map_subtype A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, mapMatrix_root _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.coordStepRel_spec hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.one2 γ'.toTaggedIndex (γ'.coordStepRel_spec d)⟩

theorem tensorPow_zsmul (z : ℤ) (ν) (u : Rˣ) : H.scale2 (z • ν) u = H.scale2 ν (u ^ z) := by
  simp only [WeightedLieData.scale2, dotProduct_smul, smul_eq_mul, _root_.zpow_mul]
theorem tensorPow_pow (ν) (u : Rˣ) (c : ℕ) : H.scale2 ν u ^ c = H.scale2 ν (u ^ c) := by
  induction c with
  | zero => simp [tensorPow_one]
  | succ c ih => rw [pow_succ, ih, tensorPow_mul, pow_succ]
theorem IsGoodRing.torusElt_mem_U_of_roots (γ : IsGoodRing H R) (c : LocalPowers H i j m ν) (hi : H.wt i ∈ Ψ) (hj : H.wt j ∈ Ψ) (u : Rˣ) : H.scale2 ν u ∈ U H ⊤ Ψ := by
  obtain ⟨w, hw⟩ := (γ.coordStepRel_spec c).exists_right_inv
  have := c.one2 γ.toTaggedIndex (γ.coordStepRel_spec c) (w * (2 * u - 2)) 1 u (by rw [← mul_assoc, hw]; ring)
  generalize w * (2 * u - 2) = a at this
  rw [show H.scale2 ν u = x H j (-(1 * u⁻¹.1)) * (x H i a * x H j 1) * x H i (-(a * u⁻¹.1)) by
    simp only [this, ← mul_assoc, γ.root_mul_root c.wt_ne_zero_right]; simp [mul_assoc, γ.root_mul_root c.coroot2, rootElt_zero]]
  exact mul_mem (mul_mem (rootElt_mem_U c.wt_ne_zero_right hj trivial) (mul_mem (rootElt_mem_U c.coroot2 hi trivial) (rootElt_mem_U c.wt_ne_zero_right hj trivial))) (rootElt_mem_U c.coroot2 hi trivial)
theorem Std.exists_basis_of_localPowers (σ : Std H) : ∃ V : Matrix (Fin l) (Fin l) ℤ, V.det ≠ 0 ∧
    ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ LocalPowers H i j m (V k) := by
  choose s hs using σ.base.1
  choose j m V c using fun k => σ.exists_sl2_data (i := s k) (by simp [hs])
  refine ⟨of V, fun e => ?_, fun k => ⟨_, _, _, hs k, c k⟩⟩
  obtain ⟨v, v0, hVecMulZero⟩ := exists_vecMul_eq_zero_iff.2 e
  refine v0 (funext fun k => mul_left_cancel₀ (c k).scaled_adjoint_product_nonneg.ne' ?_)
  have : ∑ k', v k' * (2 * ∑ a, H.wt a ⬝ᵥ V k' * H.wt a k) = 2 * ∑ a, H.wt a ⬝ᵥ (v ᵥ* of V) * H.wt a k := by
    simp only [vecMul_eq_sum, dotProduct_sum, dotProduct_smul, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by show _ = 2 * (_ * _ ⬝ᵥ V _ * _); ring
  simp only [(c _).form, hs, hVecMulZero] at this
  simpa [Pi.single_apply, mul_comm] using this
theorem torus_unipotent_factorization : FrobeniusProjectiveFiltration := fun n l H σ => by
  obtain ⟨c, c0, -, c2⟩ := σ.exists_factorial_bound2
  obtain ⟨V, v0, hV⟩ := σ.exists_basis_of_localPowers
  have hCLeMulNatAbs := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, c0.trans_le hCLeMulNatAbs, fun _ R _ A ok => ?_⟩
  have γ := c2 _ hCLeMulNatAbs _ ok.scaleParameter
  have γ' := c2 _ hCLeMulNatAbs _ ok.unit'
  refine ⟨fun g hg => G_induction (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((K_eq_G_top γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, hNewTCondition⟩ := T_le_units b
    refine ⟨t, b, _, mul_mem (rootElt_mem_U (Ψ := Set.univ) hi trivial (mul_mem (G_entries_mem γ.two (T_le_G (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, torus_mul_rootElt t1, mul_assoc, mul_assoc, ← mul_assoc t', hNewTCondition, one_mul]
  obtain ⟨t, h, rfl⟩ := (torus_map_subtype A).ge ht
  refine (unipotent_map_subtype A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := exists_diagonal_of_mem_T ha
    obtain ⟨b, rfl⟩ := exists_diagonal_of_mem_T hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [tensorPow_pow, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← tensorPow_zsmul, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.scale2 ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← tensorPow_add]; exact mul_mem c d)
      (by simp [WeightedLieData.scale2]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [tensorPow_zsmul]; exact γ.torusElt_mem_U_of_roots (Ψ := Set.univ) d trivial trivial _

end PureShimura2.FiniteGrowthAlgebra
