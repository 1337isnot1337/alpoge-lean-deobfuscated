/- Reading edition
Combines polynomial size estimates and matrix trace congruences to derive explicit
entrywise divisibility bounds under the stated hypotheses on a rational matrix subspace.
-/

import P.AdditionalResults.E.EffectivePolynomialDivisibility
import P.AdditionalResults.C.ConjugationInvariantMatrixSpans

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.HasBoundedEqualityExpansion
open Matrix Finset ThetaMatrixArithmetic.N MvPolynomial

theorem exists_least_dvd_solution_mul_pow (q C : ℤ) {k : ℕ} (hk : k ≠ 0) :
    ∃ r : ℤ, r ∣ q ∧ q ∣ C * r ^ k ∧ ∀ t, q ∣ C * t ^ k → r ∣ t := by
  let I : Ideal ℤ :=
    { carrier := {t | q ∣ C * t ^ k}
      add_mem' := fun {a b} ha hb => by
        obtain ⟨g, a', b', hab, rfl, rfl⟩ : ∃ g a' b' : ℤ, IsCoprime a' b' ∧ a = g * a' ∧ b = g * b' := by
          obtain ⟨a', b', h1, h2, h3⟩ := extract_gcd a b
          exact ⟨_, a', b', (gcd_isUnit_iff _ _).1 h3, h1, h2⟩
        obtain ⟨x, y, e⟩ := hab.pow (m := k) (n := k)
        have : q ∣ C * g ^ k := by
          convert dvd_add (Dvd.dvd.mul_left ha x) (Dvd.dvd.mul_left hb y) using 1
          rw [mul_pow, mul_pow]; linear_combination -C * g ^ k * e
        show q ∣ _
        rw [← mul_add, mul_pow, ← mul_assoc]; exact this.mul_right _
      zero_mem' := by simp [hk]
      smul_mem' := fun c a ha => by
        show q ∣ _
        rw [smul_eq_mul, mul_pow, mul_left_comm]; exact Dvd.dvd.mul_left ha _ }
  refine ⟨Submodule.IsPrincipal.generator I, (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ?_,
    Submodule.IsPrincipal.generator_mem I, fun t ht => (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ht⟩
  exact (dvd_pow_self q hk).mul_left C

section Size
variable {σ : Type} {N : ℕ}

def HasPolynomialBound (N k : ℕ) (p : MvPolynomial σ ℤ) : Prop := SizeAtMost2 k ((N + 4) ^ k) p

theorem HasPolynomialBound.mono {a b : ℕ} {p : MvPolynomial σ ℤ} (h : HasPolynomialBound N a p) (hab : a ≤ b) : HasPolynomialBound N b p :=
  SizeAtMost2.mono h hab (Nat.pow_le_pow_right (by omega) hab)
theorem HasPolynomialBound.X (i : σ) : HasPolynomialBound N 1 (X i) := (SizeAtMost2.X i).mono le_rfl (by rw [pow_one]; omega)
theorem HasPolynomialBound.one2 : HasPolynomialBound N 0 (1 : MvPolynomial σ ℤ) := SizeAtMost2.one2
theorem HasPolynomialBound.mul {a b : ℕ} {p q : MvPolynomial σ ℤ} (hp : HasPolynomialBound N a p) (hq : HasPolynomialBound N b q) : HasPolynomialBound N (a + b) (p * q) :=
  (SizeAtMost2.mul hp hq).mono le_rfl (pow_add _ _ _).ge
theorem HasPolynomialBound.sub2 {a : ℕ} {p q : MvPolynomial σ ℤ} (hp : HasPolynomialBound N a p) (hq : HasPolynomialBound N a q) : HasPolynomialBound N (a + 1) (p - q) :=
  (SizeAtMost2.sub2 hp hq).mono (by omega) (by rw [pow_succ]; nlinarith [Nat.zero_le ((N + 4) ^ a)])
theorem HasPolynomialBound.sum2 {ι : Type} [Fintype ι] {a j : ℕ} {p : ι → MvPolynomial σ ℤ} (hj : Fintype.card ι ≤ N ^ j)
    (h : ∀ i, HasPolynomialBound N a (p i)) : HasPolynomialBound N (a + j) (∑ i, p i) :=
  (SizeAtMost2.sum2 univ fun i _ => h i).mono (by omega) (by
    rw [sum_const, smul_eq_mul, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (hj.trans (Nat.pow_le_pow_left (by omega) _)))
theorem HasPolynomialBound.small {k : ℕ} {p : MvPolynomial σ ℤ} (h : HasPolynomialBound N k p) (hk : k ≤ 2 * N + 9) :
    SizeAtMost2 ((N + 4) * (2 * N + 9)) (2 ^ ((N + 4) * (2 * N + 9))) p :=
  SizeAtMost2.mono (h.mono hk) (Nat.le_mul_of_pos_left _ (by omega))
    (by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

variable {n : Type} [Fintype n] [DecidableEq n] {a b : ℕ} {P Q : Matrix n n (MvPolynomial σ ℤ)}

def HasEntrywisePolynomialBound (k : ℕ) (P : Matrix n n (MvPolynomial σ ℤ)) : Prop := ∀ i j, HasPolynomialBound (Fintype.card n) k (P i j)

omit [DecidableEq n] in
theorem HasEntrywisePolynomialBound.mul (hP : HasEntrywisePolynomialBound a P) (hQ : HasEntrywisePolynomialBound b Q) : HasEntrywisePolynomialBound (a + b + 1) (P * Q) := fun i j =>
  HasPolynomialBound.sum2 (pow_one _).ge fun k => (hP i k).mul (hQ k j)
omit [DecidableEq n] in
theorem HasEntrywisePolynomialBound.sub2 (hP : HasEntrywisePolynomialBound a P) (hQ : HasEntrywisePolynomialBound a Q) : HasEntrywisePolynomialBound (a + 1) (P - Q) := fun i j => (hP i j).sub2 (hQ i j)
omit [DecidableEq n] in
theorem HasEntrywisePolynomialBound.trace (hP : HasEntrywisePolynomialBound a P) : HasPolynomialBound (Fintype.card n) (a + 1) P.trace := HasPolynomialBound.sum2 (pow_one _).ge fun k => hP k k
theorem HasEntrywisePolynomialBound.perm_apply_eq_of_fixes_torsion {e : n × n → Matrix n n (MvPolynomial σ ℤ)} (he : ∀ p, HasEntrywisePolynomialBound 1 (e p)) (hP : HasEntrywisePolynomialBound a P) :
    HasEntrywisePolynomialBound (a + 4) (P - matrixLinearCombination e P) := fun i j => by
  refine ((hP i j).mono (by omega : a ≤ a + 1 + 2)).sub2 ?_
  rw [matrixLinearCombination, Matrix.sum_apply]
  exact HasPolynomialBound.sum2 (by simp [sq]) fun p => (hP p.1 p.2).mul (he p i j)
theorem HasEntrywisePolynomialBound.pow (hP : HasEntrywisePolynomialBound 1 P) (k : ℕ) : HasEntrywisePolynomialBound (2 * k) (P ^ k) := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    exacts [HasPolynomialBound.one2, SizeAtMost2.zero13 _ _]
  | succ k ih => rw [pow_succ]; exact ih.mul hP
theorem HasEntrywisePolynomialBound.det (hP : HasEntrywisePolynomialBound 1 P) : HasPolynomialBound (Fintype.card n) (2 * Fintype.card n) P.det :=
  (SizeAtMost2.det hP).mono (by omega) (by
    rw [pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))

end Size

variable {n : Type} [Fintype n] [DecidableEq n]

def matrixDegreeBound (N : ℕ) : ℕ := iteratedDegreeBound ((N * N + (N * N + 3)) * (N * N) + 1) ((N + 4) * (2 * N + 9))

theorem spec {e b : n × n → Matrix n n ℤ} {u x a : Matrix n n ℤ} {q : ℤ} (hu : IsCoprime u.det q)
    (hl : ∀ p p', e p * e p' - e p' * e p = matrixLinearCombination e (e p * e p' - e p' * e p)) (hb : ∀ p, b p = matrixLinearCombination e (b p))
    (hn : ∀ p i j, q ∣ (u * e p - b p * u) i j) (hx : x = matrixLinearCombination e x) (ha : a = matrixLinearCombination e a) :
    ((∀ p, q ∣ (e p * x).trace) →
      q ∣ (2 ^ matrixDegreeBound (Fintype.card n)).factorial * (u * (a * x - x * a)).trace ^ matrixDegreeBound (Fintype.card n)) ∧
    ((∀ p i j, q ∣ (e p * x - x * e p) i j) → (∀ i j, q ∣ (x ^ Fintype.card n) i j) →
      q ∣ (2 ^ matrixDegreeBound (Fintype.card n)).factorial * (u * x).trace ^ matrixDegreeBound (Fintype.card n)) := by
  obtain ⟨v, v', hUvEq⟩ := hu
  let μ := (n × n) ⊕ (n × n) ⊕ Fin 3
  let σ := Option (μ × n × n)
  let D : μ → Matrix n n ℤ := Sum.elim e (Sum.elim b ![u, x, a])
  let V : μ → Matrix n n (MvPolynomial σ ℤ) := fun k => of fun i j => X (some (k, i, j))
  have hV : ∀ k, HasEntrywisePolynomialBound 1 (V k) := fun k i j => HasPolynomialBound.X _
  let pt : σ → ℤ := fun o => o.elim v fun p => D p.1 p.2.1 p.2.2
  let φ : MvPolynomial σ ℤ →+* ℤ := (aeval pt).toRingHom
  have hφ : ∀ k, φ.mapMatrix (V k) = D k := fun k => Matrix.ext fun i j => aeval_X pt _
  have tr : ∀ {A : Type} [CommRing A] (ψ : MvPolynomial σ ℤ →+* A) (P : Matrix n n (MvPolynomial σ ℤ)),
      ψ P.trace = (ψ.mapMatrix P).trace := fun ψ P => by simp [Matrix.trace]
  have main : ∀ f k, HasPolynomialBound (Fintype.card n) k f → k ≤ 2 * Fintype.card n + 9 →
      (∀ (ψ : MvPolynomial σ ℤ →+* ℂ) (N : Submodule ℂ (Matrix n n ℂ)),
        (∀ E k, HasPolynomialBound (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0) →
        (∀ P k, HasEntrywisePolynomialBound k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0) →
        (∀ w ∈ N, w ∈ Submodule.span ℂ (Set.range fun p => ψ.mapMatrix (V (.inl p)))) →
        (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) → IsUnit (ψ.mapMatrix (V (.inr (.inr 0)))).det →
        (∀ a ∈ N, ∃ b ∈ N, ψ.mapMatrix (V (.inr (.inr 0))) * a = b * ψ.mapMatrix (V (.inr (.inr 0)))) →
        ψ.mapMatrix (V (.inr (.inr 1))) ∈ N → ψ.mapMatrix (V (.inr (.inr 2))) ∈ N → ψ f = 0) →
      q ∣ (2 ^ matrixDegreeBound (Fintype.card n)).factorial * φ f ^ matrixDegreeBound (Fintype.card n) := fun f k hf hk H => by
    obtain ⟨c, c0, c1, c2⟩ := effective_vanishing_divisibility _ {E | SizeAtMost2 _ _ E ∧ q ∣ φ E} f (fun E hE => hE.1) (hf.small hk) fun z hz => by
      let ψ : MvPolynomial σ ℤ →+* ℂ := (aeval z).toRingHom
      have t1 : ∀ E k, HasPolynomialBound (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0 :=
        fun E k h1 h2 h3 => hz E ⟨h1.small h2, h3⟩
      have t2 : ∀ P k, HasEntrywisePolynomialBound k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0 :=
        fun P k h1 h2 h3 => Matrix.ext fun i j => t1 _ k (h1 i j) h2 (h3 i j)
      have hDvd24 : ∀ P k, HasEntrywisePolynomialBound k P → k ≤ 4 → φ.mapMatrix P = matrixLinearCombination e (φ.mapMatrix P) →
          ψ.mapMatrix P ∈ Invariant2 fun p => ψ.mapMatrix (V (.inl p)) := fun P k h1 h2 h3 => by
        have := t2 _ _ (HasEntrywisePolynomialBound.perm_apply_eq_of_fixes_torsion (fun p => hV (.inl p)) h1) (by omega) fun i j => by
          rw [map_sub, map_matrix_linear_combination, show (fun p => φ.mapMatrix (V (.inl p))) = e from funext fun p => hφ _, ← h3, sub_self]
          exact dvd_zero q
        rwa [map_sub, map_matrix_linear_combination, sub_eq_zero] at this
      refine H ψ _ t1 t2 (fun w => mem_span_of_mem_fixed) (fun a ha b hb => commutator_mem_of_span ?_ (mem_span_of_mem_fixed ha) (mem_span_of_mem_fixed hb)) ?_
        (fun a ha => exists_conj_of_mem_span _ ?_ (mem_span_of_mem_fixed ha)) (hDvd24 _ 1 (hV _) (by omega) (by rw [hφ]; exact hx))
        (hDvd24 _ 1 (hV _) (by omega) (by rw [hφ]; exact ha))
      · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
        simpa only [map_sub, map_mul] using hDvd24 _ _ (((hV (.inl p)).mul (hV (.inl p'))).sub2 ((hV (.inl p')).mul
          (hV (.inl p)))) le_rfl (by simp only [map_sub, map_mul, hφ]; exact hl p p')
      · have := t1 _ _ (((HasPolynomialBound.X none).mul (hV (.inr (.inr 0))).det).sub2 (HasPolynomialBound.one2.mono (Nat.zero_le _))) (by omega)
          ⟨-v', by
            rw [map_sub, map_mul, map_one, RingHom.map_det, hφ, show φ (X none) = v from aeval_X pt _]
            change v * u.det - 1 = _
            linear_combination hUvEq⟩
        rw [map_sub, map_mul, map_one, RingHom.map_det, sub_eq_zero] at this
        exact IsUnit.of_mul_eq_one_right _ this
      · rintro _ ⟨p, rfl⟩
        refine ⟨_, hDvd24 _ 1 (hV (.inr (.inl p))) (by omega) (by rw [hφ]; exact hb p), ?_⟩
        have := t2 _ _ (((hV (.inr (.inr 0))).mul (hV (.inl p))).sub2 ((hV (.inr (.inl p))).mul
          (hV (.inr (.inr 0))))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact hn p)
        rwa [map_sub, map_mul, map_mul, sub_eq_zero] at this
    have hc : iteratedDegreeBound (Fintype.card σ) ((Fintype.card n + 4) * (2 * Fintype.card n + 9)) = matrixDegreeBound (Fintype.card n) := by
      simp [matrixDegreeBound, σ, μ]
    rw [hc] at c1 c2
    exact (c2 pt q fun E hE => hE.2).trans (mul_dvd_mul_right
      (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1))) _)
  constructor
  · intro h
    have := main _ _ ((hV (.inr (.inr 0))).mul (((hV (.inr (.inr 2))).mul (hV (.inr (.inr 1)))).sub2
      ((hV (.inr (.inr 1))).mul (hV (.inr (.inr 2)))))).trace (by omega) fun ψ N t1 _ sp lie u0 u1 hx' ha' => by
        simp only [tr, map_sub, map_mul]
        refine analytic_inputs lie u0 u1 ha' hx' fun w hw => trace_mul_eq_zero_of_mem_span ?_ (sp w hw)
        rintro _ ⟨p, rfl⟩
        simpa only [tr, map_mul] using t1 _ _ ((hV (.inl p)).mul (hV (.inr (.inr 1)))).trace (by omega)
          (by simp only [tr, map_mul, hφ]; exact h p)
    simp only [tr, map_sub, map_mul, hφ] at this
    exact this
  · intro h h'
    have := main _ _ ((hV (.inr (.inr 0))).mul (hV (.inr (.inr 1)))).trace (by omega)
      fun ψ N _ t2 sp _ u0 u1 hx' _ => by
        simp only [tr, map_mul]
        refine trace_mul_eq_zero_of_central_nilpotent u0 u1 hx' (fun w hw => sub_eq_zero.1 (commutator_mem_of_span (W := ⊥) ?_ (sp w hw)
          (Submodule.mem_span_singleton_self _))) ⟨Fintype.card n, ?_⟩
        · rintro _ ⟨p, rfl⟩ _ rfl
          simpa only [map_sub, map_mul, Submodule.mem_bot] using t2 _ _ (((hV (.inl p)).mul (hV (.inr (.inr 1)))).sub2
            ((hV (.inr (.inr 1))).mul (hV (.inl p)))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact h p)
        · rw [← map_pow]
          exact t2 _ _ ((hV (.inr (.inr 1))).pow _) (by omega) (by simp only [map_pow, hφ]; exact h')
    simp only [tr, map_mul, hφ] at this
    exact this

def traceDivisibilityExponent (N : ℕ) : ℕ := 2 ^ matrixDegreeBound N + N + (matrixDegreeBound N + 2) ^ 2

theorem exists_common_divisor_of_trace_dvd {W : Submodule ℚ (Matrix n n ℚ)} {U δ q} (h : LieCongruenceData W U δ q) (q0 : q ≠ 0) {x} (hx : intCastMatrix2 x ∈ W)
    (ht : ∀ w, intCastMatrix2 w ∈ W → q ∣ (w * x).trace) : ∃ r, r ∣ q ∧ (∀ i j, r ∣ x i j) ∧
      (IsUnit r → q ∣ ((traceDivisibilityExponent (Fintype.card n)).factorial * δ) ^ traceDivisibilityExponent (Fintype.card n)) := by
  obtain ⟨e, e1, e2, hESpec⟩ := exists_int_spanning_family W
  have monoElt : ∀ a b, intCastMatrix2 a ∈ W → intCastMatrix2 b ∈ W → intCastMatrix2 (a * b - b * a) ∈ W := fun a b ha hb => by
    rw [map_sub, map_mul, map_mul]; exact h.lie _ ha _ hb
  choose b hDefinable6 hEntryBound21 using fun u hu p => h.left_combined_of_linear_input u hu _ (e1 p)
  have sp := fun r (hr : r ∣ q) u (hu : u ∈ U) a (ha : intCastMatrix2 a ∈ W) =>
    spec (e := e) (x := x) (a := a) ((h.unit u hu).of_isCoprime_of_dvd_right hr)
      (fun p p' => e2 _ (monoElt _ _ (e1 p) (e1 p'))) (fun p => e2 _ (hDefinable6 u hu p)) (fun p i j => hr.trans (hEntryBound21 u hu p i j))
      (e2 x hx) (e2 a ha)
  clear hDefinable6 hEntryBound21
  have hK : matrixDegreeBound (Fintype.card n) ≠ 0 := Nat.succ_ne_zero _
  have c1 : 2 ^ matrixDegreeBound (Fintype.card n) ≤ traceDivisibilityExponent (Fintype.card n) := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have c2 : Fintype.card n ≤ traceDivisibilityExponent (Fintype.card n) := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hSqLe : (matrixDegreeBound (Fintype.card n) + 2) ^ 2 ≤ traceDivisibilityExponent (Fintype.card n) := Nat.le_add_left _ _
  have d1 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c1)
  have d2 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c2)
  generalize matrixDegreeBound (Fintype.card n) = K at *
  generalize traceDivisibilityExponent (Fintype.card n) = c at *
  obtain ⟨root, a1, a2, a3⟩ := exists_least_dvd_solution_mul_pow q (2 ^ K).factorial hK
  obtain ⟨root2, hDefinable6, hEntryBound21, hRootSpec2⟩ := exists_least_dvd_solution_mul_pow root δ one_ne_zero
  obtain ⟨root4, f1, f2, hRootSpec⟩ := exists_least_dvd_solution_mul_pow root2 (Fintype.card n).factorial one_ne_zero
  obtain ⟨root5, g1, g2, hRootSpec3⟩ := exists_least_dvd_solution_mul_pow root4 (2 ^ K).factorial hK
  obtain ⟨root3, hRootPow, hRootDvdMul, hRootLower⟩ := exists_least_dvd_solution_mul_pow root5 δ one_ne_zero
  simp only [pow_one] at hEntryBound21 hRootSpec2 f2 hRootSpec hRootDvdMul hRootLower
  have s1 : ∀ p i j, root2 ∣ (e p * x - x * e p) i j := fun p i j => hRootSpec2 _ (h.sep root a1 _ (monoElt _ _ (e1 p) hx)
    (fun u hu => a3 _ ((sp q dvd_rfl u hu _ (e1 p)).1 fun p => ht _ (e1 p))) i j)
  obtain ⟨m, cc, m0, hm⟩ := h.monoElt hESpec hx
  have h3 : root4 ∣ q := f1.trans (hDefinable6.trans a1)
  have s2 : ∀ i j, root4 ∣ (x ^ Fintype.card n) i j := fun i j => hRootSpec _ (dvd_factorial_mul_pow_apply (fun p => e2 _ (e1 p))
    (ne_zero_of_dvd_ne_zero q0 (hDefinable6.trans a1)) (fun p => e2 _ (monoElt _ _ hx (e1 p))) s1 m0 hm i j)
  refine ⟨root3, hRootPow.trans (g1.trans h3), fun i j => hRootLower _ (h.sep root5 (g1.trans h3) x hx (fun u hu => hRootSpec3 _
    ((sp root4 h3 u hu x hx).2 (fun p i j => f1.trans (s1 p i j)) s2)) i j), fun hu => ?_⟩
  have hRootDvdDelta : root5 ∣ δ := (hu.dvd_mul_right).1 hRootDvdMul
  have hDvd24 : root4 ∣ c.factorial * δ ^ K := g2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd hRootDvdDelta _))
  have t1 : root ∣ δ * (c.factorial * (c.factorial * δ ^ K)) := hEntryBound21.trans (mul_dvd_mul_left _ (f2.trans (mul_dvd_mul d2 hDvd24)))
  refine (a2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd t1 _))).trans ?_
  rw [show (c.factorial : ℤ) * (δ * (c.factorial * (c.factorial * δ ^ K))) ^ K =
    (c.factorial : ℤ) ^ (2 * K + 1) * δ ^ (K * K + K) by ring, mul_pow]
  exact mul_dvd_mul (pow_dvd_pow _ (by nlinarith)) (pow_dvd_pow _ (by nlinarith))

theorem reduction_main (W : Submodule ℚ (Matrix n n ℚ)) (δ : ℤ) (k : ℕ) : ∀ U q x, q.natAbs = k → LieCongruenceData W U δ q → q ≠ 0 →
    intCastMatrix2 x ∈ W → (∀ w, intCastMatrix2 w ∈ W → q ∣ (w * x).trace) →
    ∀ i j, q ∣ ((traceDivisibilityExponent (Fintype.card n)).factorial * δ) ^ traceDivisibilityExponent (Fintype.card n) * x i j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U q x hk h q0 hx ht i j
    obtain ⟨r, ⟨q', rfl⟩, r2, hRBound⟩ := exists_common_divisor_of_trace_dvd h q0 hx ht
    by_cases hr : IsUnit r
    · exact (hRBound hr).mul_right _
    choose y hy using r2
    obtain rfl : x = r • of y := Matrix.ext hy
    have hRNeZero : r ≠ 0 := left_ne_zero_of_mul q0
    have hQNeZero : q' ≠ 0 := right_ne_zero_of_mul q0
    have lt : q'.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have := mt Int.isUnit_iff_natAbs_eq.2 hr
      have := Int.natAbs_pos.2 hRNeZero
      have := Int.natAbs_pos.2 hQNeZero
      nlinarith [show 2 ≤ r.natAbs by omega]
    have := ih _ lt _ q' (of y) rfl (h.mono (dvd_mul_left q' r)) hQNeZero
      (by rwa [intCast_zsmul, Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 hRNeZero)] at hx)
      (fun w hw => by
        have := ht w hw
        rwa [mul_smul_comm, trace_smul, smul_eq_mul, mul_dvd_mul_iff_left hRNeZero] at this) i j
    rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_dvd_mul_left r this

end GrowthBounds.HasBoundedEqualityExpansion
