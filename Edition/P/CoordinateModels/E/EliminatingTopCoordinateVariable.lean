/- Reading edition
Studies polynomials avoiding a fixed top coordinate variable, shows derivatives preserve
this, relates D operators to p-power iterates of base operators, and produces nonzero
lower-weight polynomials free of that slot.
-/

module
public import P.CoordinateModels.D.DerivativeIdealsAndExactWeightComponents

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.PolynomialElimination
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K]

section supported
variable {σ : Type} {y : σ} {Q : MvPolynomial σ K}

theorem mem_supported_ne_iff : Q ∈ supported K {u | u ≠ y} ↔ ∀ a ∈ Q.support, a y = 0 := by
  simp only [mem_supported, Set.subset_def, Finset.mem_coe, mem_vars, Set.mem_setOf_eq]
  refine ⟨fun h a ha => by_contra fun hy => h y ⟨a, ha, Finsupp.mem_support_iff.2 hy⟩ rfl, ?_⟩
  rintro h u ⟨a, ha, hu⟩ rfl
  exact Finsupp.mem_support_iff.1 hu (h a ha)

theorem pderiv_mem_supported_ne (h : Q ∈ supported K {u | u ≠ y}) (u : σ) :
    pderiv u Q ∈ supported K {u | u ≠ y} := by
  rw [mem_supported_ne_iff] at h ⊢
  intro a ha
  rw [mem_support_iff, coeff_pderiv] at ha
  have hy := h _ (mem_support_iff.2 (left_ne_zero_of_mul ha))
  simp only [Finsupp.add_apply] at hy
  omega

theorem pderiv_eq_zero_of_supported_ne (h : Q ∈ supported K {u | u ≠ y}) : pderiv y Q = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hy => mem_supported.1 h hy rfl

omit [Fact p.Prime] in
theorem dvd_exponent_of_pderiv_eq_zero [CharP K p] (h : pderiv y Q = 0) {a : σ →₀ ℕ} (ha : a ∈ Q.support) :
    p ∣ a y := by
  rcases Nat.eq_zero_or_pos (a y) with h0 | h0
  · simp [h0]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + Finsupp.single y 1 :=
    ⟨_, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h0)).symm⟩
  have hc : Q.coeff (b + Finsupp.single y 1) * ((b y : K) + 1) = 0 := by
    simpa [h] using (coeff_pderiv (i := y) Q b).symm
  rw [Finsupp.add_apply, Finsupp.single_eq_same, ← CharP.cast_eq_zero_iff K p, Nat.cast_succ]
  exact (mul_eq_zero.1 hc).resolve_left (mem_support_iff.1 ha)
end supported

variable {y : CoordIndex dep} {Q : CoordPolynomial K dep}

theorem D_single_mem_supported_ne_terminal (hy : y.1.2 + 1 = dep y.1.1) (v : CoordIndex dep)
    (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single v 1) Q ∈ supported K {u | u ≠ y} := by
  rw [diff_single_eq_sum_pderiv]
  refine Subalgebra.sum_mem _ fun u _ => Subalgebra.mul_mem _ ?_ (pderiv_mem_supported_ne h u)
  refine supported_mono (fun t ht hTMem => ?_) (diff_single_X_triangular v u).2.2
  obtain ⟨h1, h2⟩ := ht
  subst hTMem
  have := u.2
  rw [← h1, ← hy] at this
  omega

theorem D_terminal_eq_zero_of_supported_ne (hy : y.1.2 + 1 = dep y.1.1) (h : Q ∈ supported K {u | u ≠ y}) :
    D p K (Finsupp.single y 1) Q = 0 := by
  rw [diff_single_eq_sum_pderiv]
  refine Finset.sum_eq_zero fun u _ => ?_
  rcases eq_or_ne u y with rfl | hu
  · rw [pderiv_eq_zero_of_supported_ne h, mul_zero]
  refine mul_eq_zero_of_left ((diff_single_X_triangular y u).2.1 ?_) _
  by_contra! hc
  have := u.2
  rw [hc.1] at this
  exact hu (Subtype.ext (Prod.ext hc.1 (by omega)))

theorem D_zero_pow_prime_pow_eq_D_single [CharP K p] [Infinite K] (l : ι) (h0 : 0 < dep l) (i : ℕ) (hi : i < dep l) :
    D p K (Finsupp.single (⟨(l, 0), h0⟩ : CoordIndex dep) 1) ^ p ^ i =
      D p K (Finsupp.single (⟨(l, i), hi⟩ : CoordIndex dep) 1) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ih (by omega), deriv_single_pow_p_eq_next l i 1 hi]

theorem exists_last_nonzero_iterate {V : Type} [AddCommGroup V] [Module K V] {T : Module.End K V} {x : V}
    (hx : x ≠ 0) {n : ℕ} (hn : (T ^ n) x = 0) :
    ∃ i < n, (T ^ i) x ≠ 0 ∧ T ((T ^ i) x) = 0 := by
  classical
  have hex : ∃ m, (T ^ m) x = 0 := ⟨n, hn⟩
  have hm : Nat.find hex ≠ 0 := fun h => hx (by simpa [h] using Nat.find_spec hex)
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_one_of_ne_zero hm
  refine ⟨i, by have := Nat.find_min' hex hn; omega, Nat.find_min hex (by omega), ?_⟩
  rw [← Module.End.mul_apply, ← pow_succ', ← hi]
  exact Nat.find_spec hex

theorem exists_block_pderiv_zero_elimination [CharP K p] [Infinite K] (hy : y.1.2 + 1 = dep y.1.1) {γ : ℝ} (hQ : Q ≠ 0)
    (hγ : Q ∈ exactWeight p dep K 1 γ) (hs : Q ∈ supported K {u | u ≠ y}) :
    ∃ (R : CoordPolynomial K dep) (γ' : ℝ), R ≠ 0 ∧ R ∈ exactWeight p dep K 1 γ' ∧ γ' ≤ γ ∧ R ∈ derivativeIdeal p 1 Q ∧
      R ∈ supported K {u | u ≠ y} ∧ ∀ v : CoordIndex dep, v.1.1 = y.1.1 → pderiv v R = 0 := by
  have h0 : 0 < dep y.1.1 := by omega
  have hp := (Fact.out : p.Prime)
  set I : WittMultiIndex dep := Finsupp.single (⟨(y.1.1, 0), h0⟩ : CoordIndex dep) 1 with hI
  obtain ⟨i, hi, hIBound, hz⟩ := exists_last_nonzero_iterate hQ (n := p ^ y.1.2) (T := D p K I) <| by
    rw [hI, D_zero_pow_prime_pow_eq_D_single y.1.1 h0 y.1.2 y.2]
    exact D_terminal_eq_zero_of_supported_ne hy hs
  have hIMulLe : i * indexWeight p 1 I ≤ 1 := by
    have e : indexWeight p 1 I * (p : ℝ) ^ y.1.2 = 1 := by
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have d : indexWeight p 1 I = ((1 : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep y.1.1) :=
        multiIndexWeight_single _ 1
      rw [d, Nat.cast_one, one_mul, ← hy, pow_succ _ y.1.2, zero_add, pow_one, div_mul_eq_mul_div,
        div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hp') hp'), mul_comm]
    nlinarith [unit_index_weight_nonneg (p := p) I, (by exact_mod_cast hi.le : (i : ℝ) ≤ (p : ℝ) ^ y.1.2)]
  refine ⟨(D p K I ^ i) Q, γ - i * indexWeight p 1 I, hIBound, D_pow_mem_exactWeight I i hγ,
    sub_le_self _ (mul_nonneg i.cast_nonneg (unit_index_weight_nonneg I)),
    eliminationSpace_mono hIMulLe Q (D_pow_mem_eliminationSpace I i Q), ?_, ?_⟩
  · clear hi hIBound hz hIMulLe
    induction i with
    | zero => exact hs
    | succ i ih => rw [pow_succ', Module.End.mul_apply]; exact D_single_mem_supported_ne_terminal hy _ ih
  · refine pderiv_eq_zero_of_slot_diff_eq_zero (p := p) fun v hV => ?_
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain rfl : l = y.1.1 := hV
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero j hp.ne_zero)
    rw [← D_zero_pow_prime_pow_eq_D_single y.1.1 h0 j hj, ← hI, hk, pow_succ, Module.End.mul_apply, hz, map_zero]

end AuxiliaryTheory.CoordinateModels.WittPolynomials.PolynomialElimination
