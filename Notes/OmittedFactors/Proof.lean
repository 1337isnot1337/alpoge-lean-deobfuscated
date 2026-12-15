module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Coprime.Lemmas

/-! # Bounded polynomial decompositions by omitted factors

Alpöge, Anonymous and Claude, project-01, P.M10406, lines 19–90, prove
existence for `q * e ≤ N`. We allow one less degree and prove uniqueness at
the new endpoint. We solve congruences at all indices except `v₀`, then
obtain its coefficient by exact division of the residual polynomial.
-/

open Polynomial Finset

namespace OmittedFactors

variable {K : Type} [Field K] {q : ℕ}

/-- Modulo the factor at `i`, only the summand omitting that factor survives. -/
private theorem isolate (L r : Fin q → K[X]) (p : K[X]) {t : Finset (Fin q)}
    {i : Fin q} (hi : i ∈ t) :
    L i ∣ p - ∑ v ∈ t, r v * ∏ w ∈ univ.erase v, L w ↔
      L i ∣ p - r i * ∏ w ∈ univ.erase i, L w := by
  rw [← add_sum_erase _ _ hi, ← sub_sub]
  apply dvd_sub_left
  refine dvd_sum fun v hv => dvd_mul_of_dvd_right (dvd_prod_of_mem _ ?_) _
  exact mem_erase.mpr ⟨(ne_of_mem_erase hv).symm, mem_univ _⟩

private theorem coprime_omission (L : Fin q → K[X]) (hL : Pairwise (Function.onFun IsCoprime L))
    (i : Fin q) : IsCoprime (L i) (∏ w ∈ univ.erase i, L w) :=
  IsCoprime.prod_right fun _ hw => hL (ne_of_mem_erase hw).symm

private theorem split_degree (v₀ : Fin q) (e : ℕ) : (q - 1) * e + e = q * e := by
  have hq := Fin.pos v₀
  rw [← Nat.succ_mul, show (q - 1).succ = q by omega]

-- Project 01 · P.M10406 · lines 19–90 · adapted
/-- The bound also allows the endpoint `N = q * e - 1` when `q * e > 0`. -/
public theorem decompose (e N : ℕ) (θ : Fin q → K) (v₀ : Fin q)
    (hθ : Function.Injective θ) (hN : q * e ≤ N + 1) (p : K[X]) (hp : p.natDegree ≤ N) :
    ∃ r : Fin q → K[X], (∀ v, (r v).natDegree ≤ N - (q - 1) * e) ∧
      p = ∑ v, r v * ∏ w ∈ univ.erase v, (X - C (θ w)) ^ e := by
  let L := fun i => (X - C (θ i)) ^ e
  let F := fun i => ∏ w ∈ univ.erase i, L w
  have hL : Pairwise (Function.onFun IsCoprime L) :=
    fun _ _ h => (pairwise_coprime_X_sub_C hθ h).pow
  have monicL : ∀ i, (L i).Monic := fun _ => (monic_X_sub_C _).pow _
  have degF (i) : (F i).natDegree = (q - 1) * e := by
    unfold F
    rw [natDegree_prod_of_monic _ _ fun j _ => monicL j]
    simp [L, card_erase_of_mem]
  -- Choose an inverse of each omitted product modulo the missing factor.
  choose a b hab using fun i => coprime_omission L hL i
  let r := fun i => (p * b i) %ₘ L i
  let t := univ.erase v₀
  have divides : F v₀ ∣ p - ∑ i ∈ t, r i * F i := by
    refine prod_dvd_of_coprime (hL.set_pairwise _) fun i hi => (isolate L r p hi).mpr ?_
    have h : p - r i * F i = p * (a i * L i) - (r i - p * b i) * F i := by
      rw [show a i * L i = 1 - b i * F i from eq_sub_of_add_eq (hab i)]
      ring
    rw [h]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
      (dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _)
  obtain ⟨c, hc⟩ := divides
  -- Every nonzero remainder has degree strictly below e.
  have room := split_degree v₀ e
  have base : (q - 1) * e ≤ N := by
    by_cases he : e = 0
    · simp [he]
    omega
  have bound (i) : (r i).natDegree + (q - 1) * e ≤ N := by
    by_cases hz : r i = 0
    · simpa [hz] using base
    have h := natDegree_lt_natDegree hz (degree_modByMonic_lt (p * b i) (monicL i))
    simp [L] at h
    omega
  -- The residual has degree at most N, and division removes (q − 1) * e degrees.
  refine ⟨Function.update r v₀ c, ?_, ?_⟩
  · intro i
    by_cases hi : i = v₀
    · rw [hi, Function.update_self]
      by_cases hz : c = 0
      · simp [hz]
      have h : (F v₀ * c).natDegree ≤ N := by
        rw [← hc]
        refine (natDegree_sub_le _ _).trans (max_le hp ?_)
        refine natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le.trans ?_
        rw [degF]
        exact bound j
      have monicF : (F v₀).Monic := monic_prod_of_monic _ _ fun j _ => monicL j
      rw [natDegree_mul monicF.ne_zero hz, degF] at h
      omega
    · rw [Function.update_of_ne hi]
      have := bound i
      omega
  · rw [← add_sum_erase _ _ (mem_univ v₀), Function.update_self, mul_comm c]
    refine (sub_eq_iff_eq_add.mp hc).trans (congrArg _ ?_)
    exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]

/-- At the endpoint the degree bound rules out nonzero multiples of the missing factor. -/
public theorem unique (e N : ℕ) (θ : Fin q → K)
    (hθ : Function.Injective θ) (hN : q * e = N + 1) (r s : Fin q → K[X])
    (hr : ∀ v, (r v).natDegree ≤ N - (q - 1) * e)
    (hs : ∀ v, (s v).natDegree ≤ N - (q - 1) * e)
    (heq : (∑ v, r v * ∏ w ∈ univ.erase v, (X - C (θ w)) ^ e) =
      ∑ v, s v * ∏ w ∈ univ.erase v, (X - C (θ w)) ^ e) : r = s := by
  let L := fun i => (X - C (θ i)) ^ e
  have hL : Pairwise (Function.onFun IsCoprime L) :=
    fun _ _ h => (pairwise_coprime_X_sub_C hθ h).pow
  funext i
  have hd : L i ∣ r i - s i := by
    apply (coprime_omission L hL i).dvd_of_dvd_mul_right
    let p := ∑ v, r v * ∏ w ∈ univ.erase v, L w
    have a := (isolate L r p (mem_univ i)).mp (by simp [p])
    have b := (isolate L s p (mem_univ i)).mp (by rw [show p = _ from heq]; simp [L])
    rw [sub_mul]
    simpa only [sub_sub_sub_cancel_left] using dvd_sub b a
  by_contra hne
  have h := (natDegree_le_of_dvd hd (sub_ne_zero.mpr hne)).trans
    ((natDegree_sub_le _ _).trans (max_le (hr i) (hs i)))
  simp [L] at h
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have := split_degree i e
  omega

end OmittedFactors
