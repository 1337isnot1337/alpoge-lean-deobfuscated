/- Reading edition
Q.M11001 (project-zilber-pink) · Viewing a multivariate polynomial as univariate in one variable

From Q.M32042: `WeightedDegeneration w N P` (`w821299`) means
Finsupp.weight w a ≤ N for all a ∈ P.support (a weighted-degree upper bound, not a degeneration),
and `WeightedOrderAtLeast w s P` (`w423888`) means s ≤ Finsupp.weight w a for all a ∈ P.support.

Over `[CommRing k]` with `[DecidableEq σ]` (in `WittAuxiliary.Elimination`), for a fixed y : σ:
· `splitVariableEquiv y` (`w679729`, source lines 14–15) is the k-algebra equivalence
  MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] via `(Equiv.optionSubtypeNe y).symm`
  and `optionEquivLeft`.
· `polyInVarHom y` (`w456816`, source lines 17–19; locally renamed from the shared reading
  `exceptionRateNNReal`, with zero external callers outside Q.M11001 and Q.M54146 in
  project-zilber-pink) is the ring homomorphism `MvPolynomial σ k →+* (MvPolynomial σ k)[X]`
  embedding each coefficient back along `Subtype.val`. `polyInVar_eq_map` (`w601609`, 21–22)
  states this by `rfl`; lines 23–28 evaluate it on `X y`, `X u` (u ≠ y) and `C a`.
· `polyInVar_coeff_coeff` (`w488382`, 29–51) shows `((polyInVarHom y P).coeff i).coeff b` equals
  `P.coeff (b + Finsupp.single y i)` when `b y = 0` and `0` otherwise;
  `mem_support_polyInVar_coeff` (`w953891`, 52–57) extracts both facts on the support.
· Weight transfer for any `w : σ → ℕ` (no positivity needed; N, s, i : ℕ with truncated ℕ
  subtraction): `weight_add_single` (`w910399`, 58–61, including `omit [DecidableEq σ] in`),
  `polyInVar_coeff_degree_bound` (`w590293`, 62–67, from `WeightedDegeneration w N P` to
  `WeightedDegeneration w (N - i * w y)`), `polyInVar_coeff_order_bound` (`w393009`, 68–73, from
  `WeightedOrderAtLeast w s P` to `WeightedOrderAtLeast w (s - i * w y)`), and
  `natDegree_polyInVar_mul_le` (`w873809`, 74–81, from `WeightedDegeneration w N P` to
  `(polyInVarHom y P).natDegree * w y ≤ N`, including `polyInVarHom y P = 0` where the left side
  is `0`).
· Support and degree: `polyInVar_coeff_supported_lower_rank` (`w283897`, 82–94) assumes
  `Function.Injective rk`, `rk y = l` (l may be 0) and `P ∈ supported k {v | rk v < l + 1}`,
  placing every coefficient in `supported k {v | rk v < l}`; `polyInVar_of_supported`
  (`w751960`, 95–103) gives `polyInVarHom y c = Polynomial.C c` when `y ∉ s` and
  `c ∈ supported k s`; `natDegree_polyInVar` (`w144387`, 104–107) equates the `natDegree` with
  that of `splitVariableEquiv y P` by injectivity of `rename Subtype.val`.
-/

module
public import Q.SpecialSubvarieties.W.WeightedDegreeOrderAndWeightFiltrations

@[expose] public section

noncomputable section
namespace WittAuxiliary
namespace Elimination
open MvPolynomial
open scoped Polynomial

variable {σ k : Type*} [CommRing k] [DecidableEq σ]

def splitVariableEquiv (y : σ) : MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})

def polyInVarHom (y : σ) : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom).comp
    (splitVariableEquiv y).toRingEquiv.toRingHom

theorem polyInVar_eq_map (y : σ) (P : MvPolynomial σ k) :
    polyInVarHom y P = (splitVariableEquiv y P).map (rename (Subtype.val : {u // u ≠ y} → σ)).toRingHom := rfl
theorem polyInVar_X_self (y : σ) : polyInVarHom y (X y : MvPolynomial σ k) = Polynomial.X := by
  simp [polyInVar_eq_map, splitVariableEquiv, optionEquivLeft_X_none]
theorem polyInVar_X_of_ne {y u : σ} (h : u ≠ y) : polyInVarHom y (X u : MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [polyInVar_eq_map, splitVariableEquiv, h, optionEquivLeft_X_some]
theorem polyInVar_C (y : σ) (a : k) : polyInVarHom y (C a : MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [polyInVar_eq_map, splitVariableEquiv, optionEquivLeft_C]
theorem polyInVar_coeff_coeff (y : σ) (P : MvPolynomial σ k) (i : ℕ) (b : σ →₀ ℕ) :
    ((polyInVarHom y P).coeff i).coeff b = if b y = 0 then P.coeff (b + Finsupp.single y i) else 0 := by
  rw [polyInVar_eq_map, Polynomial.coeff_map]
  change (rename Subtype.val ((optionEquivLeft k _
    (rename (Equiv.optionSubtypeNe y).symm P)).coeff i)).coeff b = _
  have hr : y ∉ Set.range (Subtype.val : {u // u ≠ y} → σ) := by simp
  split_ifs with hb
  · let b' : {u // u ≠ y} →₀ ℕ := b.subtypeDomain (· ≠ y)
    have e1 : b = b'.mapDomain Subtype.val := by
      ext v
      by_cases hWitness : v = y
      · rw [hWitness, hb, Finsupp.mapDomain_notin_range _ _ hr]
      · exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective b' ⟨v, hWitness⟩).symm
    have e2 : b'.optionElim i =
        (b + Finsupp.single y i).mapDomain (Equiv.optionSubtypeNe y).symm := by
      ext (_ | u) <;> rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
      · simp [hb]
      · simp [b', Finsupp.single_apply, Ne.symm u.2]
    conv_lhs => rw [e1]
    rw [coeff_rename_mapDomain _ Subtype.val_injective, optionEquivLeft_coeff_coeff, e2,
      coeff_rename_mapDomain _ (Equiv.injective _)]
  · refine coeff_rename_eq_zero _ _ _ fun u hu => absurd ?_ hb
    rw [← hu, Finsupp.mapDomain_notin_range _ _ hr]
theorem mem_support_polyInVar_coeff {y : σ} {P : MvPolynomial σ k} {i : ℕ} {b : σ →₀ ℕ}
    (hb : b ∈ ((polyInVarHom y P).coeff i).support) : b y = 0 ∧ b + Finsupp.single y i ∈ P.support := by
  rw [MvPolynomial.mem_support_iff, polyInVar_coeff_coeff] at hb
  split_ifs at hb with h
  · exact ⟨h, MvPolynomial.mem_support_iff.2 hb⟩
  · exact absurd rfl hb
omit [DecidableEq σ] in
theorem weight_add_single (w : σ → ℕ) (b : σ →₀ ℕ) (y : σ) (i : ℕ) :
    Finsupp.weight w (b + Finsupp.single y i) = Finsupp.weight w b + i * w y := by
  simp [Finsupp.weight_apply, Finsupp.sum_add_index', add_mul, Finsupp.sum_single_index]
theorem polyInVar_coeff_degree_bound {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : WeightedDegeneration w N P) (i : ℕ) :
    WeightedDegeneration w (N - i * w y) ((polyInVarHom y P).coeff i) := by
  intro b hb
  have := h _ (mem_support_polyInVar_coeff hb).2
  rw [weight_add_single] at this
  omega
theorem polyInVar_coeff_order_bound {w : σ → ℕ} {s : ℕ} {y : σ} {P : MvPolynomial σ k} (h : WeightedOrderAtLeast w s P) (i : ℕ) :
    WeightedOrderAtLeast w (s - i * w y) ((polyInVarHom y P).coeff i) := by
  intro b hb
  have := h _ (mem_support_polyInVar_coeff hb).2
  rw [weight_add_single] at this
  omega
theorem natDegree_polyInVar_mul_le {w : σ → ℕ} {N : ℕ} {y : σ} {P : MvPolynomial σ k} (h : WeightedDegeneration w N P) :
    (polyInVarHom y P).natDegree * w y ≤ N := by
  by_cases h0 : polyInVarHom y P = 0
  · simp [h0]
  obtain ⟨b, hb⟩ := ne_zero_iff.1 (Polynomial.leadingCoeff_ne_zero.2 h0)
  have := h _ (mem_support_polyInVar_coeff (i := (polyInVarHom y P).natDegree) (MvPolynomial.mem_support_iff.2 hb)).2
  rw [weight_add_single] at this
  omega
theorem polyInVar_coeff_supported_lower_rank {rk : σ → ℕ} (hrk : Function.Injective rk) {l : ℕ} {y : σ}
    (hy : rk y = l) {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) (i : ℕ) :
    (polyInVarHom y P).coeff i ∈ supported k {v | rk v < l} := by
  rw [mem_supported] at hP ⊢
  intro v hWitness
  obtain ⟨b, hb, hvb⟩ := (mem_vars_iff_mem_support v).1 hWitness
  obtain ⟨hby, hbs⟩ := mem_support_polyInVar_coeff hb
  have hbv : b v ≠ 0 := Finsupp.mem_support_iff.1 hvb
  have hRankLt : rk v < l + 1 := hP ((mem_vars_iff_mem_support v).2
    ⟨_, hbs, Finsupp.mem_support_iff.2 (by simp [hbv])⟩)
  have : rk v ≠ l := fun e => hbv (hrk (e.trans hy.symm) ▸ hby)
  show rk v < l
  omega
theorem polyInVar_of_supported {s : Set σ} {y : σ} (hy : y ∉ s) {c : MvPolynomial σ k}
    (hc : c ∈ supported k s) : polyInVarHom y c = Polynomial.C c := by
  have hz : ∀ d : σ →₀ ℕ, d y ≠ 0 → c.coeff d = 0 := fun d hd => by
    by_contra hNonzero
    exact hy (mem_supported.1 hc ((mem_vars_iff_mem_support y).2
      ⟨d, MvPolynomial.mem_support_iff.2 hNonzero, Finsupp.mem_support_iff.2 hd⟩))
  ext n b : 2
  rw [polyInVar_coeff_coeff, Polynomial.coeff_C]
  by_cases h : b y = 0 <;> by_cases hn : n = 0 <;> simp [h, hn, hz]
theorem natDegree_polyInVar (y : σ) (P : MvPolynomial σ k) :
    (polyInVarHom y P).natDegree = (splitVariableEquiv y P).natDegree := by
  rw [polyInVar_eq_map]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _
end Elimination
end WittAuxiliary
