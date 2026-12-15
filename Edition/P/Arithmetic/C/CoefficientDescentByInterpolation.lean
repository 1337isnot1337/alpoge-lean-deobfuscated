/- Reading edition
Constructs linear equations from preperiodic points and their images to descend
homogeneous map coefficients up to a common nonzero scalar.
-/

module
public import P.Arithmetic.C.CoefficientDescentToSubfield
public import P.Arithmetic.A.AffineToProjectiveOrbitCount

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

open MvPolynomial

namespace CoefficientDescentReduction

variable {F : Type} [Field F] {δ : ℕ}

def binaryExponent3 (δ : ℕ) (i : Fin (δ + 1)) : Fin 2 →₀ ℕ := Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (δ - i)

theorem binaryExponent_zero2 (i : Fin (δ + 1)) : binaryExponent3 δ i 0 = i := by simp [binaryExponent3]

theorem binaryExponent_one (i : Fin (δ + 1)) : binaryExponent3 δ i 1 = δ - i := by simp [binaryExponent3]

theorem binaryExponent_injective : Function.Injective (binaryExponent3 δ) := by
  intro i j h
  have h0 := congrArg (fun m => m 0) h
  simp only [binaryExponent_zero2] at h0
  exact Fin.ext h0

theorem exists_binaryExponent_of_coeff_ne_zero {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    {m : Fin 2 →₀ ℕ} (hm : p.coeff m ≠ 0) : ∃ i, binaryExponent3 δ i = m := by
  have h := hp hm
  have h2 : m 0 + m 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  refine ⟨⟨m 0, by omega⟩, ?_⟩
  ext j
  fin_cases j <;> simp [binaryExponent3]; omega

def binaryForm (c : Fin (δ + 1) → F) : MvPolynomial (Fin 2) F := ∑ i, monomial (binaryExponent3 δ i) (c i)

theorem coeff_binaryForm (c : Fin (δ + 1) → F) (i : Fin (δ + 1)) : (binaryForm c).coeff (binaryExponent3 δ i) = c i := by
  simp [binaryForm, coeff_monomial, binaryExponent_injective.eq_iff]

theorem binaryForm_isHomogeneous (c : Fin (δ + 1) → F) : (binaryForm c).IsHomogeneous δ := by
  refine IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ ?_
  simp only [binaryExponent3, map_add, Finsupp.degree_single]
  omega

theorem eval_binaryForm_at_one (c : Fin (δ + 1) → F) (t : F) : eval ![t, 1] (binaryForm c) = ∑ i, c i * t ^ (i : ℕ) := by
  simp only [binaryForm, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, binaryExponent_zero2,
    binaryExponent_one]
  simp

theorem eq_binaryForm_of_isHomogeneous {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ) :
    p = binaryForm fun i => p.coeff (binaryExponent3 δ i) := by
  ext m
  by_cases h : ∃ i, binaryExponent3 δ i = m
  · obtain ⟨i, rfl⟩ := h
    rw [coeff_binaryForm]
  · have h1 : p.coeff m = 0 := by
      by_contra hNonzero
      exact h (exists_binaryExponent_of_coeff_ne_zero hp hNonzero)
    have h2 : (binaryForm fun i => p.coeff (binaryExponent3 δ i)).coeff m = 0 := by
      by_contra hNonzero
      exact h (exists_binaryExponent_of_coeff_ne_zero (binaryForm_isHomogeneous _) hNonzero)
    rw [h1, h2]

theorem det_eq_zero_of_common_direction {a y w : Fin 2 → F} (hw : w ≠ 0) (ha : wedge3 a w = 0)
    (hy : wedge3 y w = 0) : wedge3 a y = 0 := by
  have key : ∀ j, wedge3 a y * w j = 0 := by
    intro j
    simp only [wedge3] at ha hy ⊢
    fin_cases j
    · simp only [Fin.zero_eta]
      linear_combination y 0 * ha - a 0 * hy
    · simp only [Fin.mk_one]
      linear_combination y 1 * ha - a 1 * hy
  by_contra h
  exact hw (funext fun j => by simpa [h] using key j)

theorem isPreperiodic_smul (f : HomogeneousMap2 F δ) {a : F} {y : Fin 2 → F} (ha : a ≠ 0)
    (hy : f.isPreperiodic y) : f.isPreperiodic (a • y) := by
  have hlift : ∀ (b : F) (x : Fin 2 → F), f.lift (b • x) = b ^ δ • f.lift x := by
    intro b x
    funext e
    simp only [HomogeneousMap2.lift, Pi.smul_apply, smul_eq_mul]
    have hp := f.homogeneous e
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeg : ∑ i ∈ d.support, d i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hd)
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    ring
  have hIterate : ∀ n : ℕ, f.lift^[n] (a • y) = a ^ (δ ^ n) • f.lift^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hlift, ← pow_mul, pow_succ]
  obtain ⟨hy0, i, j, hij, hb⟩ := hy
  refine ⟨smul_ne_zero ha hy0, i, j, hij, ?_⟩
  rw [hIterate, hIterate]
  simp only [wedge3, Pi.smul_apply, smul_eq_mul] at hb ⊢
  linear_combination a ^ δ ^ i * a ^ δ ^ j * hb

theorem exists_subfield_representative (E : Subfield F) (f : HomogeneousMap2 F δ) (hE : ∀ t : F, f.isPreperiodic ![t, 1] → t ∈ E)
    {y : Fin 2 → F} (hy : f.isPreperiodic y) :
    ∃ w : Fin 2 → E, (fun j => (w j : F)) ≠ 0 ∧ wedge3 y (fun j => (w j : F)) = 0 := by
  by_cases h1 : y 1 = 0
  · refine ⟨![1, 0], fun h => ?_, ?_⟩
    · simpa using congrFun h 0
    · simp [wedge3, h1]
  · have hs : y 0 / y 1 ∈ E := by
      refine hE _ ?_
      have heq : (![y 0 / y 1, 1] : Fin 2 → F) = (y 1)⁻¹ • y := by
        funext j
        fin_cases j
        · simp [div_eq_inv_mul]
        · simp [h1]
      rw [heq]
      exact isPreperiodic_smul f (inv_ne_zero h1) hy
    refine ⟨![⟨_, hs⟩, 1], fun h => ?_, ?_⟩
    · simpa using congrFun h 1
    · simp only [wedge3]
      simp
      field_simp
      ring

def interpolationEntry {R : Type} [CommRing R] (s : R) (w : Fin 2 → R) (p : Fin 2 × Fin (δ + 1)) : R :=
  s ^ (p.2 : ℕ) * (if p.1 = 0 then w 1 else -w 0)

theorem map_interpolationEntry {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s : R) (w : Fin 2 → R)
    (p : Fin 2 × Fin (δ + 1)) : φ (interpolationEntry s w p) = interpolationEntry (φ s) (fun j => φ (w j)) p := by
  simp [interpolationEntry, apply_ite φ]

theorem sum_interpolationEntry_mul_eq_det (s : F) (w : Fin 2 → F) (u : Fin 2 × Fin (δ + 1) → F) :
    ∑ p, interpolationEntry s w p * u p = wedge3 (fun e => eval ![s, 1] (binaryForm fun i => u (e, i))) w := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [wedge3, eval_binaryForm_at_one, interpolationEntry, Finset.sum_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp <;> ring

theorem exists_injection_of_le_encard {α : Type} {s : Set α} {n : ℕ} (h : (n : ℕ∞) ≤ s.encard) :
    ∃ t : Fin n → α, Function.Injective t ∧ ∀ k, t k ∈ s := by
  obtain ⟨T, hTs, hCountBound⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hCountBound
  have hcard : hfin.toFinset.card = n := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [hCountBound] at this
    exact_mod_cast this.symm
  let e := Finset.equivFinOfCardEq hcard
  exact ⟨fun k => (e.symm k : α), Subtype.val_injective.comp e.symm.injective,
    fun k => hTs (hfin.mem_toFinset.mp (e.symm k).2)⟩

end CoefficientDescentReduction

open CoefficientDescentReduction in
theorem coefficient_descent_reduction : CoefficientDescentReduction := by
  intro hLocal37 hLift2 hDistBound19 hCP hDerivEval F _ E δ f hE hCount
  have hS : ((2 * δ + 1 : ℕ) : ℕ∞) ≤ {t : F | f.isPreperiodic ![t, 1]}.encard := by
    by_contra h
    exact hCount (projective_bound_of_affine_bound F δ f _ (2 * δ + 1) subset_rfl (not_le.mp h).le)
  obtain ⟨t, ht, hGenMem11⟩ := exists_injection_of_le_encard hS
  have hTMem : ∀ k, t k ∈ E := fun k => hE _ (hGenMem11 k)
  let x : Fin (2 * δ + 1) → Fin 2 → F := fun k => ![t k, 1]
  have hdist : pairwiseNonproportional x := by
    intro i j hij
    simp only [x, wedge3]
    simpa [sub_eq_zero] using ht.ne hij
  choose w hw0 hwy using fun k => exists_subfield_representative E f hE (hLift2 F δ f _ (hGenMem11 k))
  let idx : Fin 2 × Fin (δ + 1) ≃ Fin (2 * (δ + 1)) := finProdFinEquiv
  let A : Matrix (Fin (2 * δ + 1)) (Fin (2 * (δ + 1))) E := fun k j =>
    interpolationEntry (⟨t k, hTMem k⟩ : E) (w k) (idx.symm j)
  let v : Fin (2 * (δ + 1)) → F := fun j => (f.form (idx.symm j).1).coeff (binaryExponent3 δ (idx.symm j).2)
  have hmul : ∀ (u : Fin (2 * (δ + 1)) → F) (k : Fin (2 * δ + 1)),
      (A.map (E.subtype : E →+* F)).mulVec u k =
        wedge3 (fun e => eval (x k) (binaryForm fun i => u (idx (e, i)))) (fun j => (w k j : F)) := by
    intro u k
    rw [show x k = ![t k, 1] from rfl, ← sum_interpolationEntry_mul_eq_det (t k) _ (fun p => u (idx p))]
    simp only [Matrix.mulVec, dotProduct]
    rw [← idx.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    show E.subtype (interpolationEntry (⟨t k, hTMem k⟩ : E) (w k) (idx.symm (idx p))) * u (idx p) = _
    rw [map_interpolationEntry, Equiv.symm_apply_apply]
    rfl
  have hFormEq4 : ∀ e, (binaryForm fun i => v (idx (e, i))) = f.form e := by
    intro e
    simpa [v] using (eq_binaryForm_of_isHomogeneous (f.homogeneous e)).symm
  have hNz2 : v ≠ 0 := by
    intro hWitness
    have hz : ∀ e, f.form e = 0 := by
      intro e
      rw [← hFormEq4 e]
      simp [hWitness, binaryForm]
    exact hLocal37 F δ f ![1, 0] (by simp) (funext fun e => by simp [HomogeneousMap2.lift, hz e])
  have hAv : (A.map (E.subtype : E →+* F)).mulVec v = 0 := by
    funext k
    rw [hmul]
    simp only [hFormEq4]
    exact hwy k
  have hSolution : ∀ u, (A.map (E.subtype : E →+* F)).mulVec u = 0 → ∃ a : F, u = a • v := by
    intro u hu
    let P : Fin 2 → MvPolynomial (Fin 2) F := fun e => binaryForm fun i => u (idx (e, i))
    have hPy : ∀ k, wedge3 (fun e => eval (x k) (P e)) (f.lift (x k)) = 0 := by
      intro k
      refine det_eq_zero_of_common_direction (hw0 k) ?_ (hwy k)
      rw [← hmul, hu]
      rfl
    have hD : (P 0 * f.form 1 - P 1 * f.form 0).IsHomogeneous (2 * δ) := by
      rw [two_mul]
      exact ((binaryForm_isHomogeneous _).mul (f.homogeneous 1)).sub
        ((binaryForm_isHomogeneous _).mul (f.homogeneous 0))
    have hD0 := hDistBound19 F (2 * δ) _ hD x hdist fun k => by
      simpa [wedge3, HomogeneousMap2.lift] using hPy k
    obtain ⟨a, ha0, hA7⟩ := hCP F δ f (P 0) (P 1) (binaryForm_isHomogeneous _) (binaryForm_isHomogeneous _)
      (sub_eq_zero.mp hD0)
    have hPe : ∀ e, P e = C a * f.form e := by
      intro e
      fin_cases e
      · exact ha0
      · exact hA7
    refine ⟨a, funext fun j => ?_⟩
    obtain ⟨⟨e, i⟩, rfl⟩ := idx.surjective j
    calc u (idx (e, i)) = (P e).coeff (binaryExponent3 δ i) := (coeff_binaryForm (fun i => u (idx (e, i))) i).symm
      _ = (a • v) (idx (e, i)) := by simp [hPe e, coeff_C_mul, v]
  obtain ⟨c, hc0, hc⟩ := hDerivEval F E (2 * δ + 1) (2 * (δ + 1)) A v hNz2 hAv hSolution
  refine ⟨c, hc0, fun e m => ?_⟩
  by_cases hm : (f.form e).coeff m = 0
  · rw [hm, mul_zero]
    exact E.zero_mem
  · obtain ⟨i, rfl⟩ := exists_binaryExponent_of_coeff_ne_zero (f.homogeneous e) hm
    simpa [v] using hc (idx (e, i))

end ArithmeticCore.UniformDegreeBound2
