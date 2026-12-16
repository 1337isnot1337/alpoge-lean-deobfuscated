/- Reading edition
Develops signed antisymmetrization over families of permutations, products of minor
determinants and evaluation maps, proving linear and homogeneity identities and using
ultrafilters to extract eventually spanning bases and proportionality to determinant
products.
-/

import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformBounds2.TowerTransitivityReduction
open Equiv Set Filter

section ring
variable {A A' S I Λ ρ ν : Type} [CommRing A] [CommRing A'] [CommRing S] [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ]
  [Fintype ρ] [DecidableEq ρ] [Fintype ν]

def columnMinorDet (B : ρ → ν → A) (J : ρ → ν) : A := (Matrix.of fun x y => B x (J y)).det
def blockDetProduct (B : ρ → ν → A) (J : Λ × ρ → ν) : A := ∏ l, columnMinorDet B fun y => J (l, y)
def blockSign (π : Λ → Perm ρ) : ℤ := ∏ l, (Perm.sign (π l) : ℤ)
def blockAntisymmetrize (a : (Λ × ρ → ν) → A) : (Λ × ρ → ν) → A := ∑ π : Λ → Perm ρ, blockSign π • fun J => a (J ∘ prodCongrRight π)
def prodEval (f : I → ν → A) (J : I → ν) : A := ∏ i, f i (J i)
def ad (u : (ρ → ν) → A) (J₀ : ρ → ν) (i : ρ) (j : ν) : A := u (Function.update J₀ i j)
def rel (u : (ρ → ν) → A) (s : (Λ × ρ → ν) → A) (J₀ : ρ → ν) (J : Λ × ρ → ν) : A :=
  s J * ∏ _l : Λ, ∏ _x : ρ, u J₀ - s (J₀ ∘ Prod.snd) * blockDetProduct (ad u J₀) J
def relRight (u : (ρ → ν) → A) (e : ν → A) (J₀ : ρ → ν) (j : ν) : A := e j * u J₀ - ∑ i, e (J₀ i) * ad u J₀ i j

theorem antisymmetrize_apply (a : (Λ × ρ → ν) → A) (J : Λ × ρ → ν) : blockAntisymmetrize a J = ∑ π : Λ → Perm ρ, (blockSign π : A) * a (J ∘ prodCongrRight π) := by
  rw [blockAntisymmetrize, Finset.sum_apply]
  exact Finset.sum_congr rfl fun π _ => zsmul_eq_mul _ _

variable (f : A →+* A')
theorem map_minorDet (B : ρ → ν → A) (J : ρ → ν) : f (columnMinorDet B J) = columnMinorDet (fun x j => f (B x j)) J := f.map_det _
theorem map_antisymmetrize (a : (Λ × ρ → ν) → A) : f ∘ blockAntisymmetrize a = blockAntisymmetrize (f ∘ a) := funext fun J => by
  simp only [Function.comp_apply, antisymmetrize_apply, map_sum, map_mul, map_intCast]
theorem map_rel (u : (ρ → ν) → A) (s : (Λ × ρ → ν) → A) (J₀ : ρ → ν) (J : Λ × ρ → ν) :
    f (rel u s J₀ J) = rel (f ∘ u) (f ∘ s) J₀ J := by
  simp only [rel, blockDetProduct, map_sub, map_mul, map_prod, map_minorDet]
  rfl
theorem map_spanDefect (u : (ρ → ν) → A) (e : ν → A) (J₀ : ρ → ν) (j : ν) : f (relRight u e J₀ j) = relRight (f ∘ u) (f ∘ e) J₀ j := by
  simp only [relRight, map_sub, map_mul, map_sum]
  rfl

theorem prod_det_eq_sum_signs (Y : Λ → Matrix ρ ρ A) : ∏ l, (Y l).det = ∑ π : Λ → Perm ρ, (blockSign π : A) * ∏ p : Λ × ρ, Y p.1 (π p.1 p.2) p.2 := by
  simp only [Matrix.det_apply']
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, blockSign, Int.cast_prod]

theorem antisymmetrize_monomial_eq_prod_det (g : Λ × ρ → ν → A) (J : Λ × ρ → ν) : blockAntisymmetrize (prodEval g) J = ∏ l, columnMinorDet (fun x => g (l, x)) fun y => J (l, y) := by
  rw [antisymmetrize_apply]
  refine (prod_det_eq_sum_signs fun l => (Matrix.of fun x y => g (l, x) (J (l, y))).transpose).symm.trans ?_
  simp only [Matrix.det_transpose]
  rfl

theorem minorDet_linear_comb (γ : Matrix ρ ρ A) (B : ρ → ν → A) (J : ρ → ν) : columnMinorDet (fun x => ∑ z, γ x z • B z) J = γ.det * columnMinorDet B J := by
  rw [columnMinorDet, columnMinorDet, ← Matrix.det_mul]
  congr 1
  ext x y
  simp [Matrix.mul_apply]

theorem sum_mul_adjugate_eq_det_mul (B : ρ → ν → A) (J₀ : ρ → ν) (x : ρ) (j : ν) : ∑ i, B x (J₀ i) * ad (columnMinorDet B) J₀ i j = columnMinorDet B J₀ * B x j := by
  have e : ∀ i, ad (columnMinorDet B) J₀ i j = Matrix.cramer (Matrix.of fun x y => B x (J₀ y)) (fun x => B x j) i := fun i => by
    rw [Matrix.cramer_apply, ad, columnMinorDet]
    congr 1
    ext x y
    rw [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  simp only [e]
  exact congrFun (Matrix.mulVec_cramer (Matrix.of fun x y => B x (J₀ y)) fun x => B x j) x

theorem det_mul_det_adjugate (μ : A) (B : ρ → ν → A) (J₀ J : ρ → ν) :
    columnMinorDet B J₀ * columnMinorDet (ad (fun J => μ * columnMinorDet B J) J₀) J = columnMinorDet B J * ∏ _x : ρ, μ * columnMinorDet B J₀ := by
  rw [Finset.prod_const, Finset.card_univ, mul_comm (columnMinorDet B J)]
  refine (Matrix.det_mul _ _).symm.trans ((congrArg Matrix.det ?_).trans (Matrix.det_smul _ _))
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_assoc, ← sum_mul_adjugate_eq_det_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply, ad]
  ring

theorem rel_blockDetProduct_eq_zero (μ c : A) (B : ρ → ν → A) (J₀ : ρ → ν) (J : Λ × ρ → ν) :
    rel (fun J => μ * columnMinorDet B J) (fun J => c * blockDetProduct B J) J₀ J = 0 := by
  rw [rel, mul_assoc, mul_assoc, ← mul_sub, blockDetProduct, blockDetProduct, blockDetProduct, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine mul_eq_zero_of_right _ (sub_eq_zero.2 (Finset.prod_congr rfl fun l _ => (det_mul_det_adjugate μ B J₀ _).symm))

theorem spanDefect_eq_zero_of_mem_span (μ : A) (B : ρ → ν → A) {e : ν → A} (h : e ∈ Submodule.span A (range B)) (J₀ : ρ → ν) (j : ν) :
    relRight (fun J => μ * columnMinorDet B J) e J₀ j = 0 := by
  induction h using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨x, rfl⟩ := m
    have e := sum_mul_adjugate_eq_det_mul B J₀ x j
    simp only [relRight, ad, mul_left_comm _ μ, ← Finset.mul_sum] at e ⊢
    rw [e]
    ring
  | zero => simp [relRight]
  | add a b _ _ p q =>
    simp only [relRight, Pi.add_apply, add_mul, Finset.sum_add_distrib] at p q ⊢
    linear_combination p + q
  | smul c a _ p =>
    simp only [relRight, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at p ⊢
    linear_combination c * p

section hom
open MvPolynomial
variable {σ G : Type} [AddCommMonoid G] {w : σ → G} {d d' : G} {u : (ρ → ν) → MvPolynomial σ A}

theorem rel_isWeightedHomogeneous {s : (Λ × ρ → ν) → MvPolynomial σ A} (hu : ∀ J, (u J).IsWeightedHomogeneous w d)
    (hs : ∀ J, (s J).IsWeightedHomogeneous w d') (J₀ : ρ → ν) (J : Λ × ρ → ν) :
    (rel u s J₀ J).IsWeightedHomogeneous w (d' + ∑ _l : Λ, ∑ _x : ρ, d) := by
  refine ((hs _).mul (.prod _ _ _ fun _ _ => .prod _ _ _ fun _ _ => hu _)).sub ((hs _).mul (.prod _ _ _ fun l _ => ?_))
  rw [columnMinorDet, Matrix.det_apply']
  refine .sum _ _ _ fun π _ => ?_
  rw [← map_intCast (C : A →+* MvPolynomial σ A)]
  exact .C_mul (.prod _ _ _ fun _ _ => hu _) _

theorem spanDefect_isWeightedHomogeneous (hu : ∀ J, (u J).IsWeightedHomogeneous w d) (e : ν → A) (J₀ : ρ → ν) (j : ν) :
    (relRight u (C ∘ e) J₀ j).IsWeightedHomogeneous w d :=
  ((hu _).C_mul _).sub (.sum _ _ _ fun _ _ => (hu _).C_mul _)
end hom

variable (A) in
def antisymmetrizeLinear : ((Λ × ρ → ν) → A) →ₗ[A] (Λ × ρ → ν) → A where
  toFun := blockAntisymmetrize
  map_add' a b := funext fun J => by simp only [antisymmetrize_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := funext fun J => by
    simp only [antisymmetrize_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm c]

variable [Algebra A S]
variable (A) in
def ev (X : I → ν → S) : ((I → ν) → A) →ₗ[A] S := Fintype.linearCombination A (prodEval X)

theorem ev_apply (X : I → ν → S) (a : (I → ν) → A) : ev A X a = ∑ J, a J • prodEval X J := Fintype.linearCombination_apply _ _ _

theorem ev_monomial_eq_prod_sum (X : I → ν → S) (g : I → ν → A) : ev A X (prodEval g) = ∏ i, ∑ j, g i j • X i j := by
  rw [ev_apply, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [prodEval, Algebra.smul_def, map_prod, Finset.prod_mul_distrib]

theorem ev_comp_perm (X : I → ν → S) (a : (I → ν) → A) (e : I ≃ I) : ev A X (fun J => a (J ∘ e)) = ev A (X ∘ e) a := by
  rw [ev_apply, ev_apply]
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl ν)) _ _ fun J => ?_
  exact congrArg (a (J ∘ e) • ·) (e.prod_comp fun i => X i (J i)).symm

theorem ev_antisymmetrize (X : Λ × ρ → ν → S) (a : (Λ × ρ → ν) → A) :
    ev A X (blockAntisymmetrize a) = ∑ π : Λ → Perm ρ, blockSign π • ev A (X ∘ prodCongrRight π) a := by
  simp only [blockAntisymmetrize, map_sum, map_zsmul, ev_comp_perm]

theorem ev_blockDetProduct (X : Λ × ρ → ν → S) (B : ρ → ν → A) :
    ev A X (blockDetProduct B) = ∏ l, (Matrix.of fun a b => ∑ j, B b j • X (l, a) j).det := by
  have e : blockDetProduct B = blockAntisymmetrize (prodEval fun p : Λ × ρ => B p.2) := funext fun J => (antisymmetrize_monomial_eq_prod_det (fun p : Λ × ρ => B p.2) J).symm
  rw [e, ev_antisymmetrize, prod_det_eq_sum_signs]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [ev_monomial_eq_prod_sum, zsmul_eq_mul]
  rfl

theorem algHom_ev {S' : Type} [CommRing S'] [Algebra A S'] (α : S →ₐ[A] S') (X : I → ν → S) (a : (I → ν) → A) :
    α (ev A X a) = ev A (fun i j => α (X i j)) a := by
  simp only [ev_apply, map_sum, map_smul, prodEval, map_prod]

theorem exists_coeffs_of_mem_prod_map_span {R : Type} [CommRing R] [Algebra A R] (ψ : ν → R) (ι : I → R →ₐ[A] S) {g : S}
    (h : g ∈ ∏ i, (Submodule.span A (range ψ)).map (ι i).toLinearMap) : ∃ a, g = ev A (fun i j => ι i (ψ j)) a := by
  simp only [Submodule.map_span, Submodule.prod_span] at h
  have l := Submodule.span_mono (R := A) (t := range (prodEval fun i j => ι i (ψ j))) (fun x m => by
    obtain ⟨v, hvMem, rfl⟩ := (Set.mem_fintype_prod _ x).1 m
    choose y hy e using hvMem
    choose J hIndexJ using hy
    exact ⟨J, Finset.prod_congr rfl fun i _ => (congrArg (ι i) (hIndexJ i)).trans (e i)⟩) h
  obtain ⟨a, e⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 l
  exact ⟨a, e.symm.trans (ev_apply _ a).symm⟩
end ring

variable {κ S Λ ρ ν : Type} [Field κ] [Fintype Λ] [DecidableEq Λ] [Fintype ρ] [DecidableEq ρ] [Fintype ν]

theorem linearCombination_injective [AddCommGroup S] [Module κ S] {P : ν → S} (li : LinearIndependent κ P) :
    Function.Injective (Fintype.linearCombination κ P) := (injective_iff_map_eq_zero _).2 fun a h =>
  funext (Fintype.linearIndependent_iff.1 li a ((Fintype.linearCombination_apply κ P a).symm.trans h))

theorem exists_basis_of_image_fg {V : Type} [AddCommGroup S] [Module κ S] [AddCommGroup V] [Module κ V] (f : V →ₗ[κ] S) (A : V →ₗ[κ] V)
    (inj : Function.Injective f) {M : Submodule κ S} (fg : M.FG) : ∃ (n : ℕ) (w : Fin n → V), LinearIndependent κ (f ∘ w) ∧
      (∀ i, ∃ a, f a ∈ M ∧ A a = w i) ∧ ∀ a, f a ∈ M → ∃ T : Fin n → κ, ∑ i, T i • w i = A a := by
  have := Module.Finite.iff_fg.2 fg
  have f1 : (M.comap f).FG := Submodule.fg_of_fg_map_injective _ inj
    (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ M)))
  have : Module.Finite κ (Submodule.span κ ((M.comap f).map A : Set V)) := by
    rw [Submodule.span_eq]
    exact Module.Finite.iff_fg.2 (f1.map _)
  obtain ⟨w, hw, sp, l⟩ := Submodule.exists_fun_fin_finrank_span_eq κ ((M.comap f).map A : Set V)
  exact ⟨_, w, l.map' _ (LinearMap.ker_eq_bot.2 inj), hw, fun a m =>
    (Submodule.mem_span_range_iff_exists_fun κ).1 (sp.ge (Submodule.subset_span ⟨a, m, rfl⟩))⟩

theorem exists_nonzero_minor_of_linearIndependent {B : ρ → ν → κ} (h : LinearIndependent κ B) : ∃ J, columnMinorDet B J ≠ 0 := by
  obtain ⟨f, hf, -, li⟩ := Submodule.exists_fun_fin_finrank_span_eq κ (range (Matrix.of B).col)
  have e : Fintype.card ρ = Module.finrank κ (Submodule.span κ (range (Matrix.of B).col)) := by
    rw [← Matrix.rank_eq_finrank_span_cols]
    exact (LinearIndependent.rank_matrix (M := Matrix.of B) h).symm
  choose J hIndexJ using hf
  let q := Fintype.equivFinOfCardEq e
  refine ⟨J ∘ q, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 ?_)).ne_zero⟩
  rw [← funext hIndexJ] at li
  exact li.comp q q.injective

theorem exists_mem_blockAntisymmetrize_eq_mul_blockDetProduct [AddCommGroup S] [Module κ S] {P : (Λ × ρ → ν) → S} (li : LinearIndependent κ P) {B : ρ → ν → κ}
    (hIndep81 : LinearIndependent κ B) {G M : Set S} (h1 : ∑ J, prodEval (fun p : Λ × ρ => B p.2) J • P J ∈ G)
    (h2 : ∀ x ∈ G, ∃ g : Λ × ρ → ν → κ, (∀ i, g i ∈ Submodule.span κ (range B)) ∧ x = ∑ J, prodEval g J • P J)
    (h : Submodule.span κ G ≤ Submodule.span κ {a | a ∈ Submodule.span κ G ∧ a ∈ M}) :
    ∃ (a : (Λ × ρ → ν) → κ) (c : κ), ∑ J, a J • P J ∈ M ∧ blockAntisymmetrize a ≠ 0 ∧ blockAntisymmetrize a = fun J => c * blockDetProduct B J := by
  have inj := linearCombination_injective li
  have l1 : Submodule.span κ G ≤ ((Submodule.span κ {blockDetProduct B}).comap (antisymmetrizeLinear κ)).map (Fintype.linearCombination κ P) :=
    Submodule.span_le.2 fun x m => by
      obtain ⟨g, hg, rfl⟩ := h2 x m
      choose γ hγ using fun i => (Submodule.mem_span_range_iff_exists_fun κ).1 (hg i)
      refine ⟨prodEval g, Submodule.mem_span_singleton.2 ⟨∏ l, (Matrix.of fun x => γ (l, x)).det, funext fun J => ?_⟩,
        Fintype.linearCombination_apply _ _ _⟩
      refine Eq.trans ?_ (antisymmetrize_monomial_eq_prod_det g J).symm
      rw [Pi.smul_apply, smul_eq_mul, blockDetProduct, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← minorDet_linear_comb]
      exact congrArg (columnMinorDet · _) (funext fun x => hγ (l, x))
  by_contra n
  have hSpanLe : Submodule.span κ {a | a ∈ Submodule.span κ G ∧ a ∈ M} ≤ (LinearMap.ker (antisymmetrizeLinear κ)).map (Fintype.linearCombination κ P) :=
    Submodule.span_le.2 fun x m => by
      obtain ⟨a, ha, rfl⟩ := l1 m.1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨a, by_contra fun z => n ⟨a, c, (Fintype.linearCombination_apply κ P a).subst m.2, z, hc.symm⟩, rfl⟩
  obtain ⟨a, ha, e⟩ := hSpanLe (h (Submodule.subset_span h1))
  obtain rfl := inj (e.trans (Fintype.linearCombination_apply _ _ _).symm)
  obtain ⟨J, hIndexJ⟩ := exists_nonzero_minor_of_linearIndependent hIndep81
  exact Finset.prod_ne_zero_iff.2 (fun _ _ => hIndexJ) ((antisymmetrize_monomial_eq_prod_det _ (J ∘ Prod.snd)).symm.trans (congrFun ha _))

variable {Q Ω R L : Type} [Field Q] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L]

def reduce2 {O : ValuationSubring Ω} (r : O →+* κ) (ψ : ν → R) (F : Set R) : Set (ν → κ) :=
  {x | ∃ a : ν → O, ∑ j, (a j : Ω) • ψ j ∈ F ∧ x = r ∘ a}

theorem exists_reduced_antisymmetric_element [AddCommGroup S] [Module κ S] {O : ValuationSubring Ω} (r : O →+* κ) (ψ : ν → R) (ι : Λ × ρ → R →ₐ[Ω] L) {F : Set R}
    (hF : ∀ g ∈ F, ∃ a : ν → O, ∑ j, (a j : Ω) • ψ j = g) {B : ρ → ν → κ} (hB : ∀ x, B x ∈ reduce2 r ψ F)
    (sp : reduce2 r ψ F ⊆ Submodule.span κ (range B)) (hIndep81 : LinearIndependent κ B) (q : L → S)
    (li : LinearIndependent κ (q ∘ prodEval fun i j => ι i (ψ j)))
    (lc : ∀ a : (Λ × ρ → ν) → O, q (ev Ω (fun i j => ι i (ψ j)) (O.subtype ∘ a)) = ∑ J, r (a J) • q (prodEval (fun i j => ι i (ψ j)) J))
    (co : ∀ a, q (ev Ω (fun i j => ι i (ψ j)) a) ≠ 0 → ∀ J, a J ∈ O) {M : Set L}
    (hM : ∀ g ∈ M, ∃ a, g = ev Ω (fun i j => ι i (ψ j)) a)
    (h : ∀ T : Submodule κ S, T = Submodule.span κ {a | ∃ g : Λ × ρ → R, (∀ i, g i ∈ F) ∧ a = q (∏ i, ι i (g i))} →
      T ≤ Submodule.span κ {a | a ∈ T ∧ a ∈ q '' M}) :
    ∃ (a : (Λ × ρ → ν) → Ω) (a' : (Λ × ρ → ν) → O) (c : κ), ev Ω (fun i j => ι i (ψ j)) a ∈ M ∧
      q (ev Ω (fun i j => ι i (ψ j)) (blockAntisymmetrize a)) ≠ 0 ∧ blockAntisymmetrize a = O.subtype ∘ a' ∧ r ∘ a' = fun J => c * blockDetProduct B J := by
  have key : ∀ a : Λ × ρ → ν → O, q (∏ i, ι i (∑ j, (a i j : Ω) • ψ j)) =
      ∑ J, prodEval (fun i => r ∘ a i) J • (q ∘ prodEval fun i j => ι i (ψ j)) J := by
    intro a
    have e : O.subtype ∘ prodEval a = prodEval fun i j => (a i j : Ω) := funext fun J => map_prod O.subtype _ _
    have e' := lc (prodEval a)
    rw [e, ev_monomial_eq_prod_sum] at e'
    simp only [map_sum, map_smul]
    exact e'.trans (Finset.sum_congr rfl fun J _ => congrArg (· • _) (map_prod r _ _))
  obtain ⟨a₀, c, ⟨g, hgMem, eg⟩, n0, hNonvanish⟩ := exists_mem_blockAntisymmetrize_eq_mul_blockDetProduct li hIndep81 (by
    choose b hb hEq71 using hB
    exact ⟨fun i => ∑ j, (b i.2 j : Ω) • ψ j, fun i => hb _, by rw [key, funext hEq71]⟩) (by
    rintro _ ⟨g, hg, rfl⟩
    choose a hFinsumEq2 using fun i => hF _ (hg i)
    exact ⟨fun i => r ∘ a i, fun i => sp ⟨a i, (hFinsumEq2 i).symm ▸ hg i, rfl⟩, by rw [← key]; simp only [hFinsumEq2]⟩) (h _ rfl)
  obtain ⟨a, rfl⟩ := hM g hgMem
  have z := Fintype.linearIndependent_iff.1 li
  have m := co a fun e => n0 (by rw [show a₀ = 0 from funext (z a₀ (eg.symm.trans e))]; exact map_zero (antisymmetrizeLinear κ))
  let a₁ : (Λ × ρ → ν) → O := fun J => ⟨a J, m J⟩
  have e1 : r ∘ a₁ = a₀ := linearCombination_injective li ((Fintype.linearCombination_apply _ _ _).trans
    (((lc a₁).symm.trans eg).trans (Fintype.linearCombination_apply _ _ _).symm))
  have e2 : blockAntisymmetrize a = O.subtype ∘ blockAntisymmetrize a₁ := (map_antisymmetrize O.subtype a₁).symm
  have hMulLe63 : r ∘ blockAntisymmetrize a₁ = blockAntisymmetrize a₀ := by rw [map_antisymmetrize, e1]
  refine ⟨a, blockAntisymmetrize a₁, c, hgMem, fun e => n0 ?_, e2, hMulLe63.trans hNonvanish⟩
  rw [e2, lc] at e
  rw [← hMulLe63]
  exact funext (z _ e)

theorem exists_antisymmetrized_basis_of_fg [Algebra Q Ω] [Algebra Q L] [IsScalarTower Q Ω L] {X : Λ × ρ → ν → L} (li : LinearIndependent Ω (prodEval X))
    {M : Submodule Q L} (fg : M.FG) : ∃ (n : ℕ) (w : Fin n → (Λ × ρ → ν) → Ω), LinearIndependent Q (fun i => ev Ω X (w i)) ∧
      (∀ i, ∃ a, ev Ω X a ∈ M ∧ blockAntisymmetrize a = w i) ∧ ∀ a, ev Ω X a ∈ M → ∃ T : Fin n → Q, ∑ i, T i • w i = blockAntisymmetrize a :=
  exists_basis_of_image_fg ((ev Ω X).restrictScalars Q) ((antisymmetrizeLinear Ω).restrictScalars Q) (linearCombination_injective li) fg

theorem exists_ultrafilter (m : ℕ) (h : 1 < m) : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ⊓ principal {p | p.Prime} ∧ ∀ᶠ p in U, p % m = 1 := by
  have : (atTop ⊓ principal {p : ℕ | p.Prime ∧ p % m = 1}).NeBot := frequently_iff_neBot.1 (frequently_atTop.2 fun n => by
    obtain ⟨p, a, b, c⟩ := Nat.exists_prime_gt_modEq_one n (k := m) (by omega)
    exact ⟨p, b.le, a, (show p % m = 1 % m from c).trans (Nat.mod_eq_of_lt h)⟩)
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop ⊓ principal {p : ℕ | p.Prime ∧ p % m = 1})
  exact ⟨U, hU.trans (inf_le_inf_left _ (principal_mono.2 fun _ a => a.1)),
    hU (mem_inf_of_right (mem_principal.2 fun _ a => a.2))⟩

theorem exists_eventual_spanning_basis (U : Ultrafilter ℕ) (κ : ℕ → Type) [∀ p, Field (κ p)] (s : ∀ p, Set (ν → κ p)) :
    ∃ (r : ℕ) (B : ∀ p, Fin r → ν → κ p), ∀ᶠ p in U, (∀ x, B p x ∈ s p) ∧ s p ⊆ Submodule.span (κ p) (range (B p)) ∧
      LinearIndependent (κ p) (B p) := by
  obtain ⟨r, hr⟩ := (Ultrafilter.eventually_exists_iff (f := U) (P := fun (r : Fin (Fintype.card ν + 1)) p =>
    ∃ B : Fin r → ν → κ p, (∀ x, B x ∈ s p) ∧ s p ⊆ Submodule.span (κ p) (range B) ∧ LinearIndependent (κ p) B)).1
    (Eventually.of_forall fun p => by
      obtain ⟨f, a, b, c⟩ := Submodule.exists_fun_fin_finrank_span_eq (κ p) (s p)
      exact ⟨⟨_, Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card _))⟩, f, a,
        fun x m => b.ge (Submodule.subset_span m), c⟩)
  exact ⟨r, fun p => Classical.epsilon _, hr.mono fun p h => Classical.epsilon_spec h⟩

open MvPolynomial in
theorem pass [Algebra Q Ω] {U : Filter ℕ} {κ : ℕ → Type} [∀ p, Field (κ p)] {O : ℕ → ValuationSubring Ω} (r : ∀ p, O p →+* κ p)
    (hr : ∀ p a, r p a = 0 → (O p).valuation a < 1) (B : ∀ p, ρ → ν → κ p) {n : ℕ → ℕ} (w : ∀ N, Fin (n N) → (Fin N × ρ → ν) → Ω)
    (T : ℕ → (Σ a, Fin (n a)) → Q) (T' : (Σ a, Fin (n a)) → Q)
    (H : ∀ (P : MvPolynomial (Σ a, Fin (n a)) Ω) (d : ℕ →₀ ℕ), P.IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) d →
      (∀ᶠ p in U, (O p).valuation (P.eval (algebraMap Q Ω ∘ T p)) < 1) → P.eval (algebraMap Q Ω ∘ T') = 0)
    (h : ∀ N, ∀ᶠ p in U, ∃ (a : (Fin N × ρ → ν) → O p) (c : κ p), ∑ i, T p ⟨N, i⟩ • w N i = (O p).subtype ∘ a ∧
      r p ∘ a = fun J => c * blockDetProduct (B p) J) (J₀ : ρ → ν) :
    (∀ N J, rel (fun J => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) (∑ i, T' ⟨N, i⟩ • w N i) J₀ J = 0) ∧
      ∀ e : ν → Ω, (∀ᶠ p in U, ∃ e' : ν → O p, e = (O p).subtype ∘ e' ∧ r p ∘ e' ∈ Submodule.span (κ p) (range (B p))) →
        ∀ j, relRight (fun J => (∑ i, T' ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) e J₀ j = 0 := by
  let x : ∀ N, (Fin N × ρ → ν) → MvPolynomial (Σ a, Fin (n a)) Ω := fun N J => ∑ i, C (w N i J) * X ⟨N, i⟩
  have hx : ∀ N J, (x N J).IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) (Finsupp.single N 1) := fun N J =>
    .sum _ _ _ fun i _ => (isWeightedHomogeneous_X _ _ (⟨N, i⟩ : Σ a, Fin (n a))).C_mul _
  have ex : ∀ (t : (Σ a, Fin (n a)) → Q) N, eval (algebraMap Q Ω ∘ t) ∘ x N = ∑ i, t ⟨N, i⟩ • w N i := fun t N =>
    funext fun J => by
      simp only [x, Function.comp_apply, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply, Pi.smul_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
  have hEvalComp : ∀ t : (Σ a, Fin (n a)) → Q, (eval (algebraMap Q Ω ∘ t) ∘ fun J : ρ → ν => x 1 (J ∘ Prod.snd)) =
      fun J => (∑ i, t ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd) := fun t => funext fun J => congrFun (ex t 1) _
  have h1 : ∀ᶠ p in U, ∃ (a : (ρ → ν) → O p) (c : κ p), (fun J : ρ → ν => (∑ i, T p ⟨1, i⟩ • w 1 i) (J ∘ Prod.snd)) =
      (O p).subtype ∘ a ∧ r p ∘ a = fun J => c * columnMinorDet (B p) J := (h 1).mono fun p ⟨a, c, e, e'⟩ =>
    ⟨fun J => a (J ∘ Prod.snd), c, funext fun J => congrFun e _, funext fun J =>
      (congrFun e' _).trans (congrArg (c * ·) (Fin.prod_univ_one _))⟩
  refine ⟨fun N J => ?_, fun e he j => ?_⟩
  · rw [← hEvalComp, ← ex, ← map_rel]
    refine H _ _ (rel_isWeightedHomogeneous (fun _ => hx 1 _) (hx N) J₀ J) ((h1.and (h N)).mono ?_)
    rintro p ⟨⟨a, c, e1, e2⟩, a', c', hMulLe63, hRel36⟩
    rw [map_rel, hEvalComp, ex, e1, hMulLe63, ← map_rel]
    exact hr p _ (by rw [map_rel, e2, hRel36, rel_blockDetProduct_eq_zero])
  · have hEvalConst : ∀ t : (Σ a, Fin (n a)) → Ω, eval t ∘ (C ∘ e) = e := fun t => funext fun j => eval_C _
    rw [← hEvalComp, ← hEvalConst (algebraMap Q Ω ∘ T'), ← map_spanDefect]
    refine H _ _ (spanDefect_isWeightedHomogeneous (fun _ => hx 1 _) e J₀ j) ((h1.and he).mono ?_)
    rintro p ⟨⟨a, c, e1, e2⟩, e', hMulLe63, hRel36⟩
    rw [map_spanDefect, hEvalComp, hEvalConst, e1, hMulLe63, ← map_spanDefect]
    exact hr p _ (by rw [map_spanDefect, e2, spanDefect_eq_zero_of_mem_span _ _ hRel36])

theorem exists_smul_blockDetProduct {u : (ρ → ν) → Ω} {s : (Λ × ρ → ν) → Ω} {J₀ : ρ → ν} (u0 : u J₀ ≠ 0) (s0 : s ≠ 0) (h : ∀ J, rel u s J₀ J = 0) :
    ∃ g ≠ (0 : Ω), s = g • blockDetProduct (ad u J₀) := by
  have p0 : ∏ _l : Λ, ∏ _x : ρ, u J₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => u0
  have e : s = (s (J₀ ∘ Prod.snd) / ∏ _l : Λ, ∏ _x : ρ, u J₀) • blockDetProduct (ad u J₀) := funext fun J => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff p0]
    exact sub_eq_zero.1 (h J)
  exact ⟨_, fun z => s0 (by rw [e, z, zero_smul]), e⟩

theorem linear_independent_of_cover {ψ : ν → R} (li : LinearIndependent Ω ψ) {A : ρ → ν → Ω} {J : ρ → ν} (h : columnMinorDet A J ≠ 0) :
    LinearIndependent Ω fun b => ∑ j, A b j • ψ j := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have z := Fintype.linearIndependent_iff.1 li (fun j => ∑ b, c b * A b j) (by
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simpa only [Finset.smul_sum] using hc)
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero h (funext fun y => z (J y)))

theorem mem_span_of_spanDefect_eq_zero (ψ : ν → R) {u : (ρ → ν) → Ω} {J₀ : ρ → ν} (u0 : u J₀ ≠ 0) {e : ν → Ω} (h : ∀ j, relRight u e J₀ j = 0) :
    ∑ j, e j • ψ j ∈ Submodule.span Ω (range fun b => ∑ j, ad u J₀ b j • ψ j) := by
  refine (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨fun i => e (J₀ i) / u J₀, ?_⟩
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div, div_eq_iff u0]
  exact (sub_eq_zero.1 (h j)).symm

theorem controlledRatioField {r : ℕ} {ψ : Fin r → R} (li : LinearIndependent Ω ψ) {E : Submodule Ω R} (e0 : E ≠ ⊥)
    (le : E ≤ Submodule.span Ω (range ψ)) (top : IntermediateField.adjoin Ω {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'} = ⊤) :
    0 < r ∧ IntermediateField.adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} = ⊤ := by
  have hRPos : 0 < r := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [range_eq_empty, Submodule.span_empty] at le
    exact e0 (le_bot_iff.1 le))
  have key : ∀ g ∈ Submodule.span Ω (range ψ), g / ψ ⟨0, hRPos⟩ ∈ IntermediateField.adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} := by
    intro g hg
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hg
    rw [Finset.sum_div]
    refine sum_mem fun i _ => ?_
    rw [smul_div_assoc]
    exact IntermediateField.smul_mem _ (IntermediateField.subset_adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} ⟨i, _, rfl⟩)
  refine ⟨hRPos, top_le_iff.1 (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_))⟩
  rintro _ ⟨g, hg, g', hg', rfl⟩
  rw [← div_div_div_cancel_right₀ (li.ne_zero ⟨0, hRPos⟩) g g']
  exact div_mem (key g (le hg)) (key g' (le hg'))

end UniformBounds2.TowerTransitivityReduction
