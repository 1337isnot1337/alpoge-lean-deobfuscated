/- Reading edition
Tracks growth iterations through finite sums, products and polynomial evaluations to
derive quotient evaluation and determinant bounds from arithmetic estimates.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

variable {E : IndependentParameterField} {G : ℕ → ℕ}

private theorem alg_of_size_mono2 {g g' : ℕ} {x : E.K} (h : g ≤ g') (hx : AlgOfSize2 g E.y x) :
    AlgOfSize2 g' E.y x := by
  obtain ⟨H, hH, hb, hx⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem alg_of_size_int_cast_of_nat_abs_le_pow {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    AlgOfSize2 (g + 1) E.y (m : E.K) := by
  classical
  set H : MvPolynomial (Option E.τ) ℤ := X none - C m
  refine ⟨H, fun h => ?_, ⟨?_, ?_⟩, by simp [H]⟩
  · have := congrArg (fun p => p.coeff (Finsupp.single none 1)) h
    rw [coeff_sub, coeff_X, coeff_C] at this
    simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
  · exact (totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_C]; omega)
  · calc ∑ a ∈ H.support, (H.coeff a).natAbs
        ≤ ∑ a ∈ {Finsupp.single none 1, 0}, (H.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset ((support_sub _ _ _).trans ?_)
          rw [support_X, C_apply]
          exact Finset.union_subset (by simp) (support_monomial_subset.trans (by simp))
      _ = 1 + m.natAbs := by
          rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero)]
          rw [coeff_sub, coeff_sub, coeff_X, coeff_X, coeff_C, coeff_C]
          simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm]
      _ ≤ 2 ^ (g + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := g); omega

section Preliminaries

variable (hG : ∀ b, b ≤ G b) (hA : ArithmeticSizeBounds G) (h : ℕ)
include hG

private theorem alg_of_size_iterate_mono2 {n m : ℕ} {x : E.K} (hnm : n ≤ m)
    (hx : AlgOfSize2 (G^[n] h) E.y x) : AlgOfSize2 (G^[m] h) E.y x :=
  alg_of_size_mono2 (Function.monotone_iterate_of_id_le hG hnm h) hx

include hA

private theorem alg_of_size_add_mul_iterate {n n' m : ℕ} {a b : E.K} (hn : n ≤ m) (hn' : n' ≤ m)
    (ha : AlgOfSize2 (G^[n] h) E.y a) (hb : AlgOfSize2 (G^[n'] h) E.y b) :
    AlgOfSize2 (G^[m + 1] h) E.y (a + b) ∧ AlgOfSize2 (G^[m + 1] h) E.y (a * b) := by
  have := hA E _ a b (alg_of_size_iterate_mono2 hG h hn ha) (alg_of_size_iterate_mono2 hG h hn' hb)
  rw [Function.iterate_succ_apply']
  exact ⟨this.1, this.2.1⟩

private theorem alg_of_size_sum_iterate {ι : Type} (s : Finset ι) (f : ι → E.K) {k : ℕ}
    (h0 : AlgOfSize2 h E.y 0) (hf : ∀ i ∈ s, AlgOfSize2 (G^[k] h) E.y (f i)) :
    AlgOfSize2 (G^[k + s.card] h) E.y (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact alg_of_size_iterate_mono2 hG h (Nat.zero_le _) h0
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
    exact (alg_of_size_add_mul_iterate hG hA h (Nat.le_add_right _ _) le_rfl (hf a (by simp))
      (ih fun i hi => hf i (by simp [hi]))).1

private theorem alg_of_size_prod_iterate {ι : Type} (s : Finset ι) (f : ι → E.K) {k : ℕ}
    (h1 : AlgOfSize2 h E.y 1) (hf : ∀ i ∈ s, AlgOfSize2 (G^[k] h) E.y (f i)) :
    AlgOfSize2 (G^[k + s.card] h) E.y (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact alg_of_size_iterate_mono2 hG h (Nat.zero_le _) h1
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, ← add_assoc]
    exact (alg_of_size_add_mul_iterate hG hA h (Nat.le_add_right _ _) le_rfl (hf a (by simp))
      (ih fun i hi => hf i (by simp [hi]))).2

private theorem alg_of_size_aeval_of_alg_of_size {ι : Type} {g : ℕ} (w : ι → E.K) {P : MvPolynomial ι ℤ}
    (hP : Bounded2 g P) (hw : ∀ l, AlgOfSize2 h E.y (w l))
    (hc : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize2 h E.y (m : E.K)) :
    AlgOfSize2 (G^[2 * g + 1 + 2 ^ g] h) E.y (aeval w P) := by
  have h1 : AlgOfSize2 h E.y 1 := by exact_mod_cast hc 1 (by simp [Nat.one_le_two_pow])
  have hcard : P.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hP.2
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun d hd => Int.natAbs_pos.mpr (mem_support_iff.mp hd)
  rw [aeval_def, eval₂_eq]
  refine alg_of_size_iterate_mono2 hG h (n := 2 * g + 1 + P.support.card) (by omega)
    (alg_of_size_sum_iterate hG hA h _ _ (by exact_mod_cast hc 0 (by simp)) fun d hd => ?_)
  have hdeg : (d.sum fun _ e => e) ≤ g := (le_totalDegree hd).trans hP.1
  have hsupp : d.support.card ≤ g := by
    refine le_trans ?_ hdeg
    rw [Finset.card_eq_sum_ones, Finsupp.sum]
    exact Finset.sum_le_sum fun l hl => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hl)
  have hPowBound8 : ∀ l ∈ d.support, AlgOfSize2 (G^[g] h) E.y (w l ^ d l) := fun l hl => by
    have hl : d l ≤ g := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl).trans hdeg
    simpa using alg_of_size_iterate_mono2 hG h (by simpa using hl)
      (alg_of_size_prod_iterate hG hA h (Finset.range (d l)) (fun _ => w l) (k := 0) h1
        fun _ _ => by simpa using hw l)
  have hcoeff : AlgOfSize2 (G^[0] h) E.y (algebraMap ℤ E.K (P.coeff d)) := by
    simpa using hc _
      ((Finset.single_le_sum (fun a _ => Nat.zero_le (P.coeff a).natAbs) hd).trans hP.2)
  exact (alg_of_size_add_mul_iterate hG hA h (m := 2 * g) (Nat.zero_le _) (by omega) hcoeff
    (alg_of_size_prod_iterate hG hA h _ _ h1 hPowBound8)).2

end Preliminaries

private theorem iterate_le_of_iterated_lift_one {G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') {g n : ℕ}
    (hn : n ≤ (g + 2) ^ (g + 2) + 1) : G^[n] g ≤ G' g := by
  have hlt : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hIndexJ.1.2 b)
  have hG : id ≤ G := fun b => by have := hlt b; simp only [id]; omega
  have hIterate2 : n ≤ G^[99] g := calc
    n ≤ G g + 1 := hn.trans (by have := hIndexJ.1.2 g; omega)
    _ ≤ G^[2] g := by have := hlt (G g); simp only [Function.iterate_succ_apply',
        Function.iterate_zero_apply]; omega
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le hG (by norm_num) g
  exact (Function.monotone_iterate_of_id_le hG hIterate2 g).trans (hIndexJ.2 g)

private theorem evaluation_step_count_le {g n : ℕ} (hn : n ≤ (g + 2) ^ g) :
    2 * g + 3 + n ≤ (g + 2) ^ (g + 2) := by
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  have h2 : (g + 2) ^ g * (2 * g + 4) ≤ (g + 2) ^ g * (g + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (by nlinarith)
  rw [pow_add]
  nlinarith

theorem extended_size_bounds_of_iterated_lift : QuotientDetBoundsOfArithmetic := by
  intro G G' hIndexJ hA E g ι
  have hlt : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hIndexJ.1.2 b)
  have hG : ∀ b, b ≤ G b := fun b => by have := hlt b; omega
  have hc : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize2 (G g) E.y (m : E.K) := fun m hm =>
    alg_of_size_mono2 (by have := hlt g; omega) (alg_of_size_int_cast_of_nat_abs_le_pow hm)
  have hlift : ∀ x : E.K, AlgOfSize2 g E.y x → AlgOfSize2 (G^[0] (G g)) E.y x :=
    fun x hx => alg_of_size_mono2 (hG g) hx
  have hfin : ∀ (n : ℕ) (x : E.K), n + 1 ≤ (g + 2) ^ (g + 2) + 1 →
      AlgOfSize2 (G^[n] (G g)) E.y x → AlgOfSize2 (G' g) E.y x := fun n x hn hx =>
    alg_of_size_mono2 (by rw [← Function.iterate_succ_apply]; exact iterate_le_of_iterated_lift_one hIndexJ hn) hx
  have hp : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  refine ⟨fun w x hw ⟨a, b, ha, hb, hNonneg6, hx⟩ => ?_, fun M hcard hM => ?_⟩
  · have hva := alg_of_size_aeval_of_alg_of_size hG hA (G g) w ha (fun l => hlift _ (hw l)) hc
    have hvb := alg_of_size_aeval_of_alg_of_size hG hA (G g) w hb (fun l => hlift _ (hw l)) hc
    have hinv : AlgOfSize2 (G^[2 * g + 1 + 2 ^ g + 1] (G g)) E.y (aeval w b)⁻¹ := by
      rw [Function.iterate_succ_apply']
      exact (hA E _ _ _ hvb hvb).2.2.2.1
    have hx' : x = aeval w a * (aeval w b)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact eq_div_of_mul_eq hNonneg6 (by rw [mul_comm, hx])
    rw [hx']
    refine hfin _ _ ?_ (alg_of_size_add_mul_iterate hG hA (G g) (Nat.le_succ _) le_rfl hva hinv).2
    have := evaluation_step_count_le (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) g)
    omega
  · have hProdBound : ∀ σ : Equiv.Perm ι, AlgOfSize2 (G^[g] (G g)) E.y (∏ i, M (σ i) i) := fun σ =>
      alg_of_size_iterate_mono2 hG (G g) (by simpa using hcard)
        (alg_of_size_prod_iterate hG hA (G g) _ _ (k := 0) (by exact_mod_cast hc 1 (by simp [hp]))
          fun i _ => hlift _ (hM _ _))
    have hSign : ∀ σ : Equiv.Perm ι, AlgOfSize2 (G^[0] (G g)) E.y ((σ.sign : ℤ) : E.K) :=
      fun σ => hc _ (by simp [hp])
    rw [Matrix.det_apply']
    have hfac : (Fintype.card ι).factorial ≤ (g + 2) ^ g :=
      (Nat.factorial_le hcard).trans
        ((Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left (by omega) g))
    refine hfin (g + 1 + (Fintype.card ι).factorial) _ ?_ ?_
    · have := evaluation_step_count_le hfac
      omega
    · simpa [Fintype.card_perm] using alg_of_size_sum_iterate hG hA (G g) Finset.univ _
        (by exact_mod_cast hc 0 (by simp)) fun σ _ =>
          (alg_of_size_add_mul_iterate hG hA (G g) (Nat.zero_le g) le_rfl (hSign σ) (hProdBound σ)).2

end ArithmeticCore.V.Vojta.Size2
