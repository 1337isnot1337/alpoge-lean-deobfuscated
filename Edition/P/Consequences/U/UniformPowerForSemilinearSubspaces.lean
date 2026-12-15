/- Reading edition
Finds one positive power of an invertible rational matrix preserving every subspace whose
image under a pointwise periodic automorphism lies in its matrix image.
-/

module
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2

open Polynomial
open scoped Matrix

variable {E : Type} [Field E]

private theorem root_multiplicity_comp_pow_le [CharZero E] {h : E[X]} (hh : h ≠ 0) {i : ℕ} (hi : i ≠ 0) {x : E}
    (hx : x ≠ 0) : rootMultiplicity x (h.comp (X ^ i)) ≤ rootMultiplicity (x ^ i) h := by
  obtain ⟨r, hr, hNotDvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd h hh (x ^ i)
  set a := rootMultiplicity (x ^ i) h
  have hNotRoot : ¬ (r.comp (X ^ i)).IsRoot x := by
    rw [IsRoot, eval_comp, eval_pow, eval_X]
    exact fun h0 => hNotDvd (dvd_iff_isRoot.2 h0)
  have hp0 : (X ^ i - C (x ^ i) : E[X]) ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hi) _
  have hsep : Separable (X ^ i - C (x ^ i) : E[X]) :=
    separable_X_pow_sub_C _ (by exact_mod_cast hi) (pow_ne_zero _ hx)
  have hr0 : r.comp (X ^ i) ≠ 0 := fun h0 => hNotRoot (by rw [h0]; simp)
  have hcomp : h.comp (X ^ i) = (X ^ i - C (x ^ i)) ^ a * r.comp (X ^ i) := by
    conv_lhs => rw [hr]
    rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
  have key : ∀ b : ℕ, rootMultiplicity x ((X ^ i - C (x ^ i)) ^ b) ≤ b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp0) hp0)]
      have := rootMultiplicity_le_one_of_separable hsep x
      omega
  rw [hcomp, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp0) hr0), rootMultiplicity_eq_zero hNotRoot, add_zero]
  exact key a

private theorem exists_dvd_comp_pow_sub_X [IsAlgClosed E] [CharZero E] {m : E[X]} (hm : m.Monic) {i : ℕ}
    (hi : i ≠ 0) (h0 : ∀ x ∈ m.roots, x ≠ 0)
    (hinj : ∀ x ∈ m.roots, ∀ y ∈ m.roots, x ^ i = y ^ i → x = y) :
    ∃ p : E[X], m ∣ p.comp (X ^ i) - X := by
  classical
  let pb := AdjoinRoot.powerBasis' hm
  haveI : Module.Finite E (AdjoinRoot m) := pb.finite
  set y : AdjoinRoot m := AdjoinRoot.root m ^ i
  have hy : IsIntegral E y := IsIntegral.of_finite E y
  set h := minpoly E y
  have hh : h ≠ 0 := minpoly.ne_zero hy
  have hdvd : m ∣ h.comp (X ^ i) := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, aeval_comp, map_pow, aeval_X]
    exact minpoly.aeval E y
  have hc : h.comp (X ^ i) ≠ 0 := by
    rw [Ne, comp_eq_zero_iff]
    rintro (h1 | ⟨-, h2⟩)
    · exact hh h1
    · have := congrArg natDegree h2
      rw [natDegree_X_pow, natDegree_C] at this
      exact hi this
  have hNatDegreeLe : m.natDegree ≤ h.natDegree := by
    rw [← IsAlgClosed.card_roots_eq_natDegree, ← Multiset.card_map (· ^ i)]
    refine le_trans (Multiset.card_le_card ?_) (card_roots' h)
    rw [Multiset.le_iff_count]
    intro ν
    by_cases hν : ∃ x ∈ m.roots, x ^ i = ν
    · obtain ⟨x, hx, rfl⟩ := hν
      rw [Multiset.count_map_eq_count _ _ (fun a ha b hb hab => hinj a ha b hb hab) x hx, count_roots, count_roots]
      have h1 := Multiset.le_iff_count.1 (roots.le_of_dvd hc hdvd) x
      rw [count_roots, count_roots] at h1
      exact h1.trans (root_multiplicity_comp_pow_le hh hi (h0 x hx))
    · rw [Multiset.count_eq_zero.2]
      · exact Nat.zero_le _
      · intro hmem
        obtain ⟨x, hx, hx'⟩ := Multiset.mem_map.1 hmem
        exact hν ⟨x, hx, hx'⟩
  have htop : Algebra.adjoin E {y} = ⊤ := by
    let powerBasis3 := Algebra.adjoin.powerBasis hy
    apply Subalgebra.toSubmodule_injective
    apply Submodule.eq_top_of_finrank_eq
    refine le_antisymm (Submodule.finrank_le _) ?_
    have e1 : Module.finrank E (Algebra.adjoin E {y}) = h.natDegree := powerBasis3.finrank
    have e2 : Module.finrank E (AdjoinRoot m) = m.natDegree := pb.finrank
    rw [Subalgebra.finrank_toSubmodule, e1, e2]
    exact hNatDegreeLe
  have hr : AdjoinRoot.root m ∈ Algebra.adjoin E {y} := htop ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
  obtain ⟨p, hp⟩ := hr
  refine ⟨p, ?_⟩
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, map_sub, aeval_comp, map_pow, aeval_X, sub_eq_zero]
  exact hp

private theorem minpoly_root_ne_zero_of_is_unit {R : Type} [Ring R] [Algebra E R] [FiniteDimensional E R] {a : R}
    (ha : IsUnit a) {x : E} (hx : (minpoly E a).IsRoot x) : x ≠ 0 := by
  rintro rfl
  have hint : IsIntegral E a := IsIntegral.of_finite E a
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hx
  have h1 : aeval a q = 0 := by
    have := minpoly.aeval E a
    rw [hq, map_mul, map_sub, aeval_X, aeval_C, map_zero, sub_zero] at this
    exact ha.mul_right_eq_zero.1 this
  have hQNeZero : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact minpoly.ne_zero hint hq
  have := natDegree_le_of_dvd (minpoly.dvd E a h1) hQNeZero
  rw [hq, natDegree_mul (X_sub_C_ne_zero 0) hQNeZero, natDegree_X_sub_C] at this
  omega

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem pow_mul_vec_mem_of_invariant (B : Matrix n n E) (T : Submodule E (n → E)) (hT : ∀ v ∈ T, B *ᵥ v ∈ T)
    (k : ℕ) :
    ∀ v ∈ T, (B ^ k) *ᵥ v ∈ T := by
  induction k with
  | zero => intro v hWitness; rwa [pow_zero, Matrix.one_mulVec]
  | succ k ih => intro v hWitness; rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hT _ (ih v hWitness)

private theorem aeval_mul_vec_mem_of_invariant (B : Matrix n n E) (T : Submodule E (n → E)) (hT : ∀ v ∈ T, B *ᵥ v ∈ T)
    (p : E[X]) : ∀ v ∈ T, (aeval B p) *ᵥ v ∈ T := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => intro v hWitness; rw [map_add, Matrix.add_mulVec]; exact T.add_mem (hp v hWitness) (hq v hWitness)
  | monomial k a =>
    intro v hWitness
    rw [aeval_monomial, ← Algebra.smul_def, Matrix.smul_mulVec]
    exact T.smul_mem _ (pow_mul_vec_mem_of_invariant B T hT k v hWitness)

private theorem map_rat_matrix_mul_vec (s : E ≃+* E) (N : Matrix n n ℚ) [CharZero E] (x : n → E) :
    (fun p => s ((N.map (algebraMap ℚ E) *ᵥ x) p)) = N.map (algebraMap ℚ E) *ᵥ fun p => s (x p) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
  have hs : ∀ c : ℚ, s (algebraMap ℚ E c) = algebraMap ℚ E c := fun c =>
    RingHom.congr_fun (RingHom.ext_rat ((s : E →+* E).comp (algebraMap ℚ E)) (algebraMap ℚ E)) c
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hs]

private theorem pow_apply_eq_of_fixed (s : E ≃+* E) {a : E} (ha : s a = a) (c : ℕ) : (s ^ c) a = a := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [pow_succ']
    show s ((s ^ c) a) = a
    rw [ih, ha]

private theorem exists_pos_pow_preserving_submodule [CharZero E] (s : E ≃+* E) (hs : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a)
    (A : Matrix n n ℚ) (T : Submodule E (n → E))
    (hT : ∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)) *ᵥ u) :
    ∃ r : ℕ, r ≠ 0 ∧ ∀ v ∈ T, (A.map (algebraMap ℚ E)) ^ r *ᵥ v ∈ T := by
  classical
  set A' := A.map (algebraMap ℚ E)
  have hPowAct : ∀ t : ℕ, ∀ v ∈ T, ∃ u ∈ T, (fun i => (s ^ t) (v i)) = A' ^ t *ᵥ u := by
    intro t
    induction t with
    | zero => intro v hWitness; exact ⟨v, hWitness, by rw [pow_zero, pow_zero, Matrix.one_mulVec]; rfl⟩
    | succ t ih =>
      intro v hWitness
      obtain ⟨u, hu, hvu⟩ := ih v hWitness
      obtain ⟨u', hu', hUSpec⟩ := hT u hu
      refine ⟨u', hu', ?_⟩
      have hPowMap : A' ^ t = (A ^ t).map (algebraMap ℚ E) := (map_pow (algebraMap ℚ E).mapMatrix A t).symm
      have e : (fun i => (s ^ (t + 1)) (v i)) = fun i => s ((A' ^ t *ᵥ u) i) := by
        funext i
        rw [pow_succ']
        show s ((s ^ t) (v i)) = s ((A' ^ t *ᵥ u) i)
        rw [← congrFun hvu i]
      rw [e, hPowMap, map_rat_matrix_mul_vec s (A ^ t) u, hUSpec, ← hPowMap, Matrix.mulVec_mulVec, ← pow_succ]
  obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional T).2 inferInstance
  let orbitPeriod : E → ℕ := fun a => if h : ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a then Classical.choose h else 1
  have hper : ∀ a, orbitPeriod a ≠ 0 ∧ (s ^ orbitPeriod a) a = a := by
    intro a
    simp only [orbitPeriod, dif_pos (hs a)]
    exact Classical.choose_spec (hs a)
  set r := ∏ v ∈ S, ∏ i, orbitPeriod (v i)
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 fun i _ => (hper _).1
  have hfix : ∀ v ∈ S, ∀ i, (s ^ r) (v i) = v i := by
    intro v hWitness i
    obtain ⟨c, hc⟩ : orbitPeriod (v i) ∣ r :=
      (Finset.dvd_prod_of_mem (fun i => orbitPeriod (v i)) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun v : n → E => ∏ i, orbitPeriod (v i)) hWitness)
    rw [hc, pow_mul]
    exact pow_apply_eq_of_fixed _ (hper _).2 c
  refine ⟨r, hr, ?_⟩
  have hle : T ≤ T.map (Matrix.mulVecLin (A' ^ r)) := by
    rw [← hS, Submodule.span_le]
    intro v hWitness
    have hvMemT : v ∈ T := hS ▸ Submodule.subset_span hWitness
    obtain ⟨u, hu, hvu⟩ := hPowAct r v hvMemT
    refine ⟨u, hS ▸ hu, ?_⟩
    rw [Matrix.mulVecLin_apply, ← hvu]
    funext i
    exact hfix v hWitness i
  have heq := Submodule.eq_of_le_of_finrank_le hle (Submodule.finrank_map_le _ _)
  intro v hWitness
  rw [heq]
  exact ⟨v, hWitness, rfl⟩

theorem exists_uniform_invariant_pow : UniformMatrixPowerStability := by
  intro E _ _ _ s hs n _ _ A hA
  classical
  set A' := A.map (algebraMap ℚ E)
  have hA' : IsUnit A' := hA.map (algebraMap ℚ E).mapMatrix
  set M := (minpoly E A').roots
  let ord : E × E → ℕ := fun q => if h : ∃ k : ℕ, 0 < k ∧ (q.1 / q.2) ^ k = 1 then Nat.find h else 1
  have hOrdPos : ∀ q, 0 < ord q := by
    intro q
    simp only [ord]
    split_ifs with h
    · exact (Nat.find_spec h).1
    · exact one_pos
  set j := ∏ q ∈ M.toFinset ×ˢ M.toFinset, ord q
  have hj : j ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => (hOrdPos q).ne'
  have hRootsNeZero : ∀ x ∈ M, x ≠ 0 := fun x hx =>
    minpoly_root_ne_zero_of_is_unit hA' ((mem_roots (minpoly.ne_zero (IsIntegral.of_finite E A'))).1 hx)
  refine ⟨j, hj, ?_⟩
  intro T hT
  obtain ⟨r, hr, hrSpec⟩ := exists_pos_pow_preserving_submodule s hs A T hT
  set m : E[X] := ((M.map (· ^ j)).map fun a => X - C a).prod
  have hMonic2 : m.Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hroots : m.roots = M.map (· ^ j) := roots_multiset_prod_X_sub_C _
  have hAevalZero : aeval (A' ^ j) m = 0 := by
    have hsplit : (M.map fun a => X - C a).prod = minpoly E A' :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq (minpoly.monic (IsIntegral.of_finite E A'))
        IsAlgClosed.card_roots_eq_natDegree
    have hdvd : minpoly E A' ∣ m.comp (X ^ j) := by
      rw [← hsplit, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
      refine Multiset.prod_dvd_prod_of_dvd _ _ fun a _ => ?_
      simp only [Function.comp_apply, sub_comp, X_comp, C_comp]
      rw [C_pow]
      exact sub_dvd_pow_sub_pow X (C a) j
    obtain ⟨c, hc⟩ := hdvd
    rw [show A' ^ j = aeval A' (X ^ j : E[X]) by rw [map_pow, aeval_X], ← aeval_comp, hc, map_mul,
      minpoly.aeval, zero_mul]
  have h0 : ∀ x ∈ m.roots, x ≠ 0 := by
    intro x hx
    rw [hroots] at hx
    obtain ⟨hyPos, hy0, rfl⟩ := Multiset.mem_map.1 hx
    exact pow_ne_zero _ (hRootsNeZero hyPos hy0)
  have hinj : ∀ x ∈ m.roots, ∀ y ∈ m.roots, x ^ r = y ^ r → x = y := by
    intro x hx y hy hxy
    rw [hroots] at hx hy
    obtain ⟨x0, hx0, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨hyPos, hy0, rfl⟩ := Multiset.mem_map.1 hy
    have hRootOfUnity := hRootsNeZero hyPos hy0
    have hk : ∃ k : ℕ, 0 < k ∧ ((x0, hyPos).1 / (x0, hyPos).2) ^ k = 1 := by
      refine ⟨j * r, Nat.pos_of_ne_zero (mul_ne_zero hj hr), ?_⟩
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hRootOfUnity), pow_mul, pow_mul]
      exact hxy
    have hspec : ((x0, hyPos).1 / (x0, hyPos).2) ^ ord (x0, hyPos) = 1 := by
      simp only [ord, dif_pos hk]
      exact (Nat.find_spec hk).2
    obtain ⟨c, hc⟩ : ord (x0, hyPos) ∣ j :=
      Finset.dvd_prod_of_mem _ (Finset.mem_product.2 ⟨Multiset.mem_toFinset.2 hx0, Multiset.mem_toFinset.2 hy0⟩)
    have : (x0 / hyPos) ^ j = 1 := by rw [hc, pow_mul]; simp only at hspec; rw [hspec, one_pow]
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hRootOfUnity)] at this
  obtain ⟨p, hp⟩ := exists_dvd_comp_pow_sub_X hMonic2 hr h0 hinj
  have hAevalPowEq : aeval ((A' ^ j) ^ r) p = A' ^ j := by
    obtain ⟨c, hc⟩ := hp
    have := congrArg (aeval (A' ^ j)) hc
    rw [map_mul, hAevalZero, zero_mul, map_sub, aeval_comp, map_pow, aeval_X, sub_eq_zero] at this
    exact this
  have hTInvariant : ∀ v ∈ T, (A' ^ j) ^ r *ᵥ v ∈ T := by
    intro v hWitness
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_mul_vec_mem_of_invariant _ T hrSpec j v hWitness
  intro v hWitness
  have hMapPow : (A ^ j).map (algebraMap ℚ E) = A' ^ j := map_pow (algebraMap ℚ E).mapMatrix A j
  rw [hMapPow, ← hAevalPowEq]
  exact aeval_mul_vec_mem_of_invariant _ T hTInvariant p v hWitness

end ArithmeticResults.LogCotangent2
