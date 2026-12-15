/- Reading edition
Uses univariate specialisation to construct polynomial relations with nonzero partial
derivatives and transfer linear relations among derivations to tangent vectors after field
extension.
-/

module
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.GenericRelationsOnTangentsReduction
open MvPolynomial

namespace DerivationRelations

theorem pderiv_rename_of_not_mem {k n : Type} [CommRing k] [DecidableEq n] {s : Finset n}
    (q : MvPolynomial s k) {i : n} (hi : i ∉ s) : pderiv i (rename Subtype.val q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    have hj : (j : n) ≠ i := fun h => hi (h ▸ j.2)
    simp [Derivation.leibniz, hp, pderiv_X_of_ne hj]

def specialise2 {k K n : Type} [CommRing k] [CommRing K] [Algebra k K] [DecidableEq n] (ξ : n → K) (l : n) :
    MvPolynomial n k →ₐ[k] Polynomial K :=
  aeval fun j => if j = l then Polynomial.X else Polynomial.C (ξ j)

theorem specialise_eval_eq_aeval {k K n : Type} [CommRing k] [CommRing K] [Algebra k K] [DecidableEq n] (ξ : n → K)
    (l : n) (f : MvPolynomial n k) : (specialise2 ξ l f).eval (ξ l) = aeval ξ f := by
  have h : ((Polynomial.aeval (ξ l)).restrictScalars k).comp (specialise2 (k := k) ξ l) = aeval ξ := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = l
    · subst hj; simp [specialise2]
    · simp [specialise2, hj]
  simpa using congrArg (fun φ => φ f) h

theorem derivative_specialise {k K n : Type} [CommRing k] [CommRing K] [Algebra k K] [DecidableEq n] (ξ : n → K)
    (l : n) (f : MvPolynomial n k) :
    Polynomial.derivative (specialise2 ξ l f) = specialise2 ξ l (pderiv l f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [specialise2]
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul]
    by_cases hj : j = l
    · subst hj; simp [specialise2, add_comm, mul_comm]
    · simp [specialise2, hj, pderiv_X_of_ne hj, mul_comm]

theorem exists_relation_of_isAlgebraic {k K n : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
    [DecidableEq n] (ξ : n → K) (s : Finset n) {l : n} (hl : l ∉ s)
    (h : IsAlgebraic (Algebra.adjoin k (ξ '' (s : Set n))) (ξ l)) :
    ∃ F : MvPolynomial n k, aeval ξ F = 0 ∧ aeval ξ (pderiv l F) ≠ 0 ∧ ∀ i, i ∉ s → i ≠ l → pderiv i F = 0 := by
  set A := Algebra.adjoin k (ξ '' (s : Set n))
  obtain ⟨P, hP0, hP⟩ := h
  have hinj : Function.Injective (algebraMap A K) := Subtype.val_injective
  set Pm := P.map (algebraMap A K) with hPm
  have hPmNeZero : Pm ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hP0
  have hIsRoot2 : Pm.IsRoot (ξ l) := by
    rw [Polynomial.IsRoot, hPm, Polynomial.eval_map_algebraMap]; exact hP
  set r := Pm.rootMultiplicity (ξ l)
  have hr : 0 < r := (Polynomial.rootMultiplicity_pos hPmNeZero).2 hIsRoot2
  set Q := Polynomial.derivative^[r - 1] P with hQDef
  have hMapEq : Q.map (algebraMap A K) = Polynomial.derivative^[r - 1] Pm := by
    rw [hQDef, hPm, Polynomial.iterate_derivative_map]
  have hDerivRoot : (Q.map (algebraMap A K)).IsRoot (ξ l) := by
    rw [hMapEq]; exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  have hQ' : ¬ (Polynomial.derivative (Q.map (algebraMap A K))).IsRoot (ξ l) := by
    intro h'
    have hlt : r < r := Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative hPmNeZero fun m hm => by
      rcases hm.lt_or_eq with hm | hm
      · exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity hm
      · rw [hMapEq, ← Function.iterate_succ_apply' Polynomial.derivative] at h'
        rwa [hm, show r = r - 1 + 1 by omega]
    exact lt_irrefl _ hlt
  have himage : ξ '' (s : Set n) = Set.range fun i : s => ξ i := by
    ext x; simp
  have hlift : ∀ a : A, ∃ q : MvPolynomial s k, aeval (fun i : s => ξ i) q = a := by
    intro a
    have ha : (a : K) ∈ Algebra.adjoin k (Set.range fun i : s => ξ i) := himage ▸ a.2
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨q, hq⟩ := ha
    exact ⟨q, hq⟩
  choose q hq using hlift
  let F : MvPolynomial n k :=
    ∑ i ∈ Finset.range (Q.natDegree + 1), rename Subtype.val (q (Q.coeff i)) * X l ^ i
  have hRenameEval : ∀ p : MvPolynomial s k,
      specialise2 ξ l (rename Subtype.val p) = Polynomial.C (aeval (fun i : s => ξ i) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [specialise2]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      have hj : (j : n) ≠ l := fun h => hl (h ▸ j.2)
      simp only [map_mul, hp, rename_X, Polynomial.C_mul]
      simp [specialise2, hj]
  have hspec : specialise2 ξ l F = Q.map (algebraMap A K) := by
    conv_rhs => rw [(Q.map (algebraMap A K)).as_sum_range_C_mul_X_pow,
      Polynomial.natDegree_map_eq_of_injective hinj]
    simp only [F, map_sum, map_mul, map_pow, hRenameEval, hq, Polynomial.coeff_map]
    simp [specialise2]
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [← specialise_eval_eq_aeval ξ l F, hspec]; exact hDerivRoot
  · rw [← specialise_eval_eq_aeval ξ l, ← derivative_specialise, hspec]; exact hQ'
  · intro i hi hIndex
    simp only [F, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Derivation.leibniz, pderiv_rename_of_not_mem _ hi]
    simp [Derivation.leibniz_pow, pderiv_X_of_ne (Ne.symm hIndex)]

end DerivationRelations

open DerivationRelations in
theorem tangent_relation_of_derivation {k K M : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Field M] [Algebra k M]
    {n : Type} [Fintype n] [DecidableEq n] {ξ : n → K} (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤)
    (κ : K →ₐ[k] M) (c : n → MvPolynomial n k) (hc : ∀ D : Derivation k K K, ∑ l, aeval ξ (c l) * D (ξ l) = 0)
    (Y : n → M)
    (hY : ∀ f : MvPolynomial n k, aeval ξ f = 0 → ∑ l, aeval (fun j => κ (ξ j)) (pderiv l f) * Y l = 0) :
    ∑ l, aeval (fun j => κ (ξ j)) (c l) * Y l = 0 := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨s, hIndep, hMaxCard⟩ := Finset.exists_max_image
    (Finset.univ.filter fun s : Finset n => AlgebraicIndepOn k ξ (s : Set n)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hs : AlgebraicIndepOn k ξ (s : Set n) := (Finset.mem_filter.1 hIndep).2
  have halg : ∀ l ∉ s, IsAlgebraic (Algebra.adjoin k (ξ '' (s : Set n))) (ξ l) := by
    intro l hl
    by_contra hStepError
    have hIndepInsert : AlgebraicIndepOn k ξ (insert l (s : Set n)) :=
      (AlgebraicIndepOn.insert_iff (by simpa using hl)).2 ⟨hs, hStepError⟩
    have hle := hMaxCard (insert l s) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [Finset.coe_insert]⟩)
    rw [Finset.card_insert_of_notMem hl] at hle
    omega
  choose b hb using fun j : s =>
    FieldDerivations.exists_derivation_of_independent (C := K) (K := K) (y := fun i : s => ξ i) hs
      fun i : s => if i = j then (1 : K) else 0
  have hκ : ∀ p : MvPolynomial n k, aeval (fun j => κ (ξ j)) p = κ (aeval ξ p) := fun p => by
    induction p using MvPolynomial.induction_on <;> simp_all
  set Z : n → M := fun i => Y i - ∑ j : s, κ (b j (ξ i)) * Y j with hZDef
  have hDerivRel : ∀ f : MvPolynomial n k, aeval ξ f = 0 → ∑ i, κ (aeval ξ (pderiv i f)) * Z i = 0 := by
    intro f hf
    have h1 : ∑ i, κ (aeval ξ (pderiv i f)) * Y i = 0 := by simpa [hκ] using hY f hf
    have h2 : ∀ j : s, ∑ i, κ (aeval ξ (pderiv i f)) * κ (b j (ξ i)) = 0 := by
      intro j
      have hd := FieldDerivations.map_aeval_of_intertwining (b j) ξ f
      rw [hf, map_zero] at hd
      have hd' : ∑ i, aeval ξ (pderiv i f) * b j (ξ i) = 0 := by simpa [smul_eq_mul] using hd.symm
      calc ∑ i, κ (aeval ξ (pderiv i f)) * κ (b j (ξ i))
          = κ (∑ i, aeval ξ (pderiv i f) * b j (ξ i)) := by simp [map_sum, map_mul]
        _ = 0 := by rw [hd', map_zero]
    calc ∑ i, κ (aeval ξ (pderiv i f)) * Z i
        = ∑ i, κ (aeval ξ (pderiv i f)) * Y i -
            ∑ j : s, (∑ i, κ (aeval ξ (pderiv i f)) * κ (b j (ξ i))) * Y j := by
          simp only [Z, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          congr 1
          exact Finset.sum_comm
      _ = 0 := by simp [h1, h2]
  have hZeroOnS : ∀ i : s, Z i = 0 := by
    intro i
    simp [Z, hb]
  have hZeroAll : ∀ l, Z l = 0 := by
    intro l
    by_cases hl : l ∈ s
    · exact hZeroOnS ⟨l, hl⟩
    obtain ⟨F, hF, hDerivAlg, hFi⟩ := exists_relation_of_isAlgebraic (k := k) ξ s hl (halg l hl)
    have h := hDerivRel F hF
    rw [Fintype.sum_eq_single l] at h
    · exact (mul_eq_zero.1 h).resolve_left (by simpa using hDerivAlg)
    · intro i hi
      by_cases his : i ∈ s
      · rw [(hZeroOnS ⟨i, his⟩ : Z i = 0), mul_zero]
      · rw [hFi i his hi, map_zero, map_zero, zero_mul]
  have hLinComb : ∀ l, Y l = ∑ j : s, κ (b j (ξ l)) * Y j := fun l => sub_eq_zero.1 (hZeroAll l)
  have hsum : ∑ l, aeval (fun j => κ (ξ j)) (c l) * Y l =
      ∑ l, κ (aeval ξ (c l)) * ∑ j : s, κ (b j (ξ l)) * Y j :=
    Finset.sum_congr rfl fun l _ => by rw [hκ, ← hLinComb l]
  rw [hsum]
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [hc (b j), map_zero, zero_mul]

end ArithmeticResults.LogCotangent2.GenericRelationsOnTangentsReduction
