/- Reading edition
Bounds filtered polynomial evaluations and derivative factors, proves the factors are
inverses, and establishes finiteness and enlargement properties of chart weight windows.
-/

import P.ExplicitBounds.F.FilteredWittFrameConstruction

noncomputable section

namespace ArithBounds.WeightedMonomials

open MvPolynomial WittAuxiliary

section Degree

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ}
  (Φ : Construction6.PolynomialGrowthFiltration K R s H)

theorem pow_mem_space {x : R} {a : ℕ} (hx : x ∈ Φ.space a) (n : ℕ) : x ^ n ∈ Φ.space (a * n) := by
  induction n with
  | zero => simpa using Φ.one_mem
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul_mem ih hx

theorem prod_mem_space {ι : Type} (t : Finset ι) (y : ι → R) (e : ι → ℕ)
    (h : ∀ i ∈ t, y i ∈ Φ.space (e i)) : ∏ i ∈ t, y i ∈ Φ.space (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one_mem
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul_mem (h a (Finset.mem_insert_self a t))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem algebra_map_mem_space_zero (a : K) : algebraMap K R a ∈ Φ.space 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a Φ.one_mem

theorem eval_mem_space_totalDegree (p : ℕ) [Fact p.Prime] [CharP K p] {σ : Type} {x : σ → R}
    (hx : ∀ i, x i ∈ Φ.space 1) (Q : MvPolynomial σ (WittVector p K)) :
    Construction6.evalConstantCoeff p K x Q ∈ Φ.space Q.totalDegree := by
  classical
  rw [Construction6.evalConstantCoeff, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => Φ.mono (le_totalDegree hd) ?_
  simpa [Finsupp.sum] using Φ.mul_mem (algebra_map_mem_space_zero Φ _)
    (prod_mem_space Φ d.support _ _ fun i _ => pow_mem_space Φ (hx i) (d i))

private theorem totalDegree_pderiv_le {σ S : Type} [CommRing S] (i : σ) (P : MvPolynomial σ S) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

end Degree

section Edge

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R] {s H g : ℕ} {Φ : Construction6.PolynomialGrowthFiltration K R s H} {y : R} {ξ : Fin s → R}

private theorem eval_pderiv_mem_space (E : Construction6.CoordinateExchange p K Φ g y ξ) (o : Option (Fin s)) :
    Construction6.evalConstantCoeff p K
        (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.space (g - 1) := by
  refine Φ.mono ?_ (eval_mem_space_totalDegree Φ p (fun o => ?_) _)
  · have := totalDegree_pderiv_le o E.P
    have := E.totalDegreeLt
    omega
  · cases o with
    | none => exact E.mem.1
    | some i => exact E.mem.2.1 i

theorem unit_mem_space (E : Construction6.CoordinateExchange p K Φ g y ξ) (hg : 0 < g) :
    E.exchangeDerivative ∈ Φ.space g := by
  refine neg_mem (Φ.mono ?_ (Φ.mul_mem E.mem.2.2.1 (eval_pderiv_mem_space E (some E.i₀))))
  omega

theorem inverse_mem_space (E : Construction6.CoordinateExchange p K Φ g y ξ) (hg : 0 < g) :
    E.inverseExchangeDerivative ∈ Φ.space g := by
  refine neg_mem (Φ.mono ?_ (Φ.mul_mem E.mem.2.2.2 (eval_pderiv_mem_space E none)))
  omega

omit [CharP K p] in
theorem mul_inverse_eq_one (E : Construction6.CoordinateExchange p K Φ g y ξ) :
    E.exchangeDerivative * E.inverseExchangeDerivative = 1 := by
  simp only [Construction6.CoordinateExchange.exchangeDerivative, Construction6.CoordinateExchange.inverseExchangeDerivative]
  linear_combination
    (E.u' * Construction6.evalConstantCoeff p K
        (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.invPartialY +
      E.invPartialXi

end Edge

section Weight

variable (p : ℕ) [Fact p.Prime]

theorem weight_le_weight_of_le {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v)
    (b : σ →₀ ℕ) : Finsupp.weight w b ≤ Finsupp.weight w' b := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem weight_eq_sum_mul2 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

omit [Fact p.Prime] in
theorem chartWeight_le_totalWeight {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) :
    Construction6.wittBlockWeight p i v ≤ Construction6.chartLevelWeight p v := by
  unfold Construction6.wittBlockWeight Construction6.chartLevelWeight
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

private theorem apply_le_weight {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (Construction6.chartLevelWeight p) b := by
  have hWeightPos : 0 < Construction6.chartLevelWeight p v :=
    Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [weight_eq_sum_mul2]
  calc b v ≤ b v * Construction6.chartLevelWeight p v := Nat.le_mul_of_pos_right _ hWeightPos
    _ ≤ ∑ u, b u * Construction6.chartLevelWeight p u :=
      Finset.single_le_sum (f := fun u => b u * Construction6.chartLevelWeight p u) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ v)

theorem finite_weight_le2 (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (Construction6.chartLevelWeight p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((apply_le_weight p b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell

variable (p : ℕ) [Fact p.Prime] {s m : ℕ}

def AdmissibleExponent (l y w₀ : ℕ) (b : Fin s × Fin m →₀ ℕ) : Prop :=
  (∀ i, |(Finsupp.weight (Construction6.wittBlockWeight p i) b : ℤ) - l * p ^ m| ≤ y * p ^ m) ∧
    Finsupp.weight (Construction6.chartLevelWeight p) b ≤ w₀ ∧
      w₀ ≤ Finsupp.weight (Construction6.chartLevelWeight p) b + y * p ^ m

variable (l : ℕ)

omit [Fact p.Prime] in
theorem admissible_mono2 {y y' w₀ : ℕ} (h : y ≤ y') {b : Fin s × Fin m →₀ ℕ} (hb : AdmissibleExponent p l y w₀ b) :
    AdmissibleExponent p l y' w₀ b := by
  obtain ⟨h1, h2, h3⟩ := hb
  refine ⟨fun i => (h1 i).trans ?_, h2, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem admissible_of_weight_le {w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ}
    (hb : Finsupp.weight (Construction6.chartLevelWeight p) b ≤ w₀) : AdmissibleExponent p l (w₀ + l) w₀ b := by
  have hT : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  refine ⟨fun i => ?_, hb, ?_⟩
  · have hd : Finsupp.weight (Construction6.wittBlockWeight p i) b ≤ w₀ :=
      (weight_le_weight_of_le (chartWeight_le_totalWeight p i) b).trans hb
    have hT' : (1 : ℤ) ≤ (p : ℤ) ^ m := by exact_mod_cast hT
    have hd' : ((Finsupp.weight (Construction6.wittBlockWeight p i) b : ℕ) : ℤ) ≤ w₀ := by exact_mod_cast hd
    have hw : (w₀ : ℤ) ≤ w₀ * (p : ℤ) ^ m := le_mul_of_one_le_right (by positivity) hT'
    have hl : (0 : ℤ) ≤ l * (p : ℤ) ^ m := by positivity
    rw [abs_le]
    push_cast
    constructor <;> nlinarith
  · calc w₀ ≤ (w₀ + l) * p ^ m := (Nat.le_add_right w₀ l).trans (Nat.le_mul_of_pos_right _ hT)
      _ ≤ _ := Nat.le_add_left _ _

theorem exists_minimal_admissible {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ}
    (hb : Finsupp.weight (Construction6.chartLevelWeight p) b ≤ w₀) (hc : ¬ AdmissibleExponent p l c w₀ b) :
    ∃ y, c < y ∧ y ≤ w₀ + l ∧ AdmissibleExponent p l y w₀ b ∧ ¬ AdmissibleExponent p l (y - 1) w₀ b := by
  classical
  have hex : ∃ y, AdmissibleExponent p l y w₀ b := ⟨_, admissible_of_weight_le p l hb⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex (admissible_of_weight_le p l hb), Nat.find_spec hex,
    Nat.find_min hex ?_⟩
  · by_contra h
    exact hc (admissible_mono2 p l (not_lt.1 h) (Nat.find_spec hex))
  · by_contra h
    exact hc (admissible_mono2 p l (by omega) (Nat.find_spec hex))

omit [Fact p.Prime] in
theorem le_of_admissible {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : AdmissibleExponent p l c w₀ b) :
    w₀ ≤ (m * s * (l + c) + c) * p ^ m := by
  obtain ⟨h1, -, h3⟩ := hb
  have hWeightLe (i : Fin s) : Finsupp.weight (Construction6.wittBlockWeight p i) b ≤ (l + c) * p ^ m := by
    have h := (abs_le.1 (h1 i)).2
    have : ((Finsupp.weight (Construction6.wittBlockWeight p i) b : ℕ) : ℤ) ≤
        (((l + c) * p ^ m : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  have hWeightBound (v : Fin s × Fin m) :
      Construction6.chartLevelWeight p v ≤ m * ∑ i, Construction6.wittBlockWeight p i v := by
    rw [show ∑ i, Construction6.wittBlockWeight p i v = p ^ ((v.2 : ℕ) + 1) by simp [Construction6.wittBlockWeight]]
    exact Nat.mul_le_mul_right _ v.2.isLt
  have hwt : Finsupp.weight (Construction6.chartLevelWeight p) b ≤
      m * ∑ i, Finsupp.weight (Construction6.wittBlockWeight p i) b := by
    refine (weight_le_weight_of_le hWeightBound b).trans_eq ?_
    simp only [weight_eq_sum_mul2, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring
  have hsum : ∑ i, Finsupp.weight (Construction6.wittBlockWeight p i) b ≤ s * ((l + c) * p ^ m) :=
    (Finset.sum_le_sum fun i _ => hWeightLe i).trans (by simp)
  calc w₀ ≤ Finsupp.weight (Construction6.chartLevelWeight p) b + c * p ^ m := h3
    _ ≤ m * (s * ((l + c) * p ^ m)) + c * p ^ m :=
      Nat.add_le_add_right (hwt.trans (Nat.mul_le_mul_left _ hsum)) _
    _ = _ := by ring

end Shell

end ArithBounds.WeightedMonomials
