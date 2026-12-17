/- Reading edition
Splits Witt coordinate indices into a base index and the rest, introduces tilted weights, and
counts exponent vectors of exact weight to compare set sizes needed for auxiliary polynomial
existence. Names left unchanged: `firstSlotWeight_one` states that an indicator at `1` equals
`0`, not a weight equal to one. `hEpos` binds `0 < E`, while the renamed `hePos` binds `0 < e`.
-/

import P.ExplicitBounds.A.AuxiliaryPolynomialByDimensionCount
import P.CoordinateModels.W.WeightedMonomialCountsAndDualDimensions

noncomputable section
namespace ArithBounds.RothTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Count
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def nonbaseIndex : Fin n ⊕ Fin (n - 1) → CoordIndex (constDepth n)
  | .inl j => ⟨(0, j.1), j.2⟩
  | .inr j => ⟨(1, j.1 + 1), by have := j.2; show j.1 + 1 < n; omega⟩

def baseIndex2 (hn : 1 ≤ n) : CoordIndex (constDepth n) := ⟨(1, 0), hn⟩

theorem nonbaseIndex_injective : Function.Injective (nonbaseIndex (n := n)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun v : CoordIndex (constDepth n) => v.1.2) h))
  · exact absurd (congrArg (fun v : CoordIndex (constDepth n) => v.1.1) h) (by simp [nonbaseIndex])
  · exact absurd (congrArg (fun v : CoordIndex (constDepth n) => v.1.1) h) (by simp [nonbaseIndex])
  · have h' : i.1 + 1 = j.1 + 1 := congrArg (fun v : CoordIndex (constDepth n) => v.1.2) h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem nonbaseIndex_ne_base (hn : 1 ≤ n) (s : Fin n ⊕ Fin (n - 1)) : nonbaseIndex s ≠ baseIndex2 hn := by
  intro h
  rcases s with j | j
  · have h' : (0 : Fin 2) = 1 := congrArg (fun v : CoordIndex (constDepth n) => v.1.1) h
    exact absurd h' (by decide)
  · have h' : j.1 + 1 = 0 := congrArg (fun v : CoordIndex (constDepth n) => v.1.2) h
    omega

theorem exists_nonbaseIndex_of_ne (hn : 1 ≤ n) (v : CoordIndex (constDepth n)) (hWitness : v ≠ baseIndex2 hn) : ∃ s,
    nonbaseIndex s = v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hj' : j < n := hj
  fin_cases l
  · exact ⟨.inl ⟨j, hj'⟩, rfl⟩
  · rcases j with _ | j
    · exact absurd rfl hWitness
    · exact ⟨.inr ⟨j, by omega⟩, rfl⟩

theorem sum_split_base (hn : 1 ≤ n) (f : CoordIndex (constDepth n) → ℝ) :
    ∑ v, f v = f (baseIndex2 hn) + ∑ s, f (nonbaseIndex s) := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (baseIndex2 hn))]
  congr 1
  have h : Finset.univ.erase (baseIndex2 hn) = Finset.univ.image nonbaseIndex := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨exists_nonbaseIndex_of_ne hn v, by rintro ⟨s, rfl⟩; exact nonbaseIndex_ne_base hn s⟩
  rw [h, Finset.sum_image fun a _ b _ hab => nonbaseIndex_injective hab]

theorem finsupp_weight_eq_sum_mul {σ : Type} [Fintype σ] (w : σ → ℝ) (a : σ →₀ ℕ) :
    Finsupp.weight w a = ∑ v, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_smul ℕ (w i)]
  simp [nsmul_eq_mul]

omit [Fact p.Prime] in
theorem indexWeight_split (hn : 1 ≤ n) (ω : Fin 2 → ℝ) (a : WittMultiIndex (constDepth n)) :
    indexWeight p ω a = a (baseIndex2 hn) * (ω 1 * coordWeight p (baseIndex2 hn)) +
      ∑ s, (a (nonbaseIndex s) : ℝ) * (ω (nonbaseIndex s).1.1 * coordWeight p (nonbaseIndex s)) := by
  unfold indexWeight
  rw [finsupp_weight_eq_sum_mul, sum_split_base hn]
  rfl

theorem firstSlotWeight_one : firstSlotIndicator 1 = 0 := by simp [firstSlotIndicator]

omit [Fact p.Prime] in
theorem coordWeight_base (hn : 1 ≤ n) : coordWeight p (baseIndex2 hn) = (p : ℝ) / (p : ℝ) ^ n := by
  show (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n = _
  rw [zero_add, pow_one]

def tiltedWeight (p n : ℕ) (lam : ℝ) (s : Fin n ⊕ Fin (n - 1)) : ℝ :=
  (1 + lam * firstSlotIndicator (nonbaseIndex s).1.1) * coordWeight p (nonbaseIndex s)

theorem tiltedWeight_pos {lam : ℝ} (hLamLowerBound : 0 ≤ lam)
    (s : Fin n ⊕ Fin (n - 1)) : 0 < tiltedWeight p n lam s := by
  have hx : 0 ≤ firstSlotIndicator (nonbaseIndex s).1.1 := by unfold firstSlotIndicator; split_ifs <;> norm_num
  exact mul_pos (by nlinarith) (coord_weight_pos (p := p) _)

def restrictNonbase (a : WittMultiIndex (constDepth n)) : (Fin n ⊕ Fin (n - 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => a (nonbaseIndex s)

theorem restrictNonbase_apply (a : WittMultiIndex (constDepth n)) (s : Fin n ⊕ Fin (n - 1)) :
    restrictNonbase a s = a (nonbaseIndex s) := rfl

omit [Fact p.Prime] in
theorem weight_restrictNonbase (hn : 1 ≤ n) (lam : ℝ) (a : WittMultiIndex (constDepth n)) :
    Finsupp.weight (tiltedWeight p n lam) (restrictNonbase a) =
      indexWeight p 1 a - a (baseIndex2 hn) * coordWeight p (baseIndex2 hn) + lam * indexWeight p firstSlotIndicator a := by
  rw [finsupp_weight_eq_sum_mul, indexWeight_split hn 1 a, indexWeight_split hn firstSlotIndicator a]
  simp only
      [restrictNonbase_apply, tiltedWeight, Pi.one_apply, one_mul, firstSlotWeight_one, zero_mul, mul_zero,
      zero_add]
  have h : ∀ s, (a (nonbaseIndex s) : ℝ) *
      ((1 + lam * firstSlotIndicator (nonbaseIndex s).1.1) * coordWeight p (nonbaseIndex s)) =
      a (nonbaseIndex s) * coordWeight p (nonbaseIndex s) +
        lam * (a (nonbaseIndex s) * (firstSlotIndicator (nonbaseIndex s).1.1 * coordWeight p (nonbaseIndex s))) :=
            fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Fact p.Prime] in
theorem prod_tiltedWeight (lam : ℝ) :
    ∏ s, tiltedWeight p n lam s = (1 + lam) ^ n * ∏ s, coordWeight p (nonbaseIndex (n := n) s) := by
  simp only [tiltedWeight, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [nonbaseIndex, firstSlotIndicator]

theorem card_nonbase_index (hn : 1 ≤ n) : Fintype.card (Fin n ⊕ Fin (n - 1)) = 2 * n - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem sum_pow_succ_le_two_mul_pow {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ (j + 1) ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ q m]
    have h0 : 0 ≤ q ^ m := pow_nonneg (by linarith) m
    nlinarith

theorem sum_tiltedWeight_le (hn : 1 ≤ n) {lam : ℝ} (hLamLowerBound : 0 ≤ lam) :
    ∑ s, tiltedWeight p n lam s ≤ 2 * (2 + lam) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : 0 < (p : ℝ) ^ n := pow_pos (by linarith) n
  have hA : ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ (j + 1)) n]
    exact sum_pow_succ_le_two_mul_pow hp2 n
  have hB : ∑ j : Fin (n - 1), (p : ℝ) ^ (j.1 + 1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range
        (fun j => (p : ℝ) ^ (j + 1 + 1)) (n - 1)]
    have h1 : ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1 + 1) =
        p * ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1, h2]
    nlinarith [sum_pow_succ_le_two_mul_pow hp2 (n - 1)]
  rw [Fintype.sum_sum_type]
  have eA : ∑ j : Fin n, tiltedWeight p n lam (.inl j) = (1 + lam) * ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) /
      (p : ℝ) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [tiltedWeight, nonbaseIndex, firstSlotIndicator, coordWeight]
  have eB : ∑ j : Fin (n - 1), tiltedWeight p n lam (.inr j) = ∑ j : Fin (n - 1), (p : ℝ) ^
      (j.1 + 1 + 1) / (p : ℝ) ^ n :=
    Finset.sum_congr rfl fun j _ => by simp [tiltedWeight, nonbaseIndex, firstSlotIndicator, coordWeight]
  rw [eA, eB]
  nlinarith


theorem eq_of_restrict_eq_of_weight_eq (hn : 1 ≤ n) {a b : WittMultiIndex (constDepth n)} {γ : ℝ} (ha : indexWeight p 1 a = γ)
    (hb : indexWeight p 1 b = γ) (h : restrictNonbase a = restrictNonbase b) : a = b := by
  have hs : ∀ s, a (nonbaseIndex s) = b (nonbaseIndex s) := fun s => DFunLike.congr_fun h s
  ext v
  by_cases hWitness : v = baseIndex2 hn
  · subst hWitness
    have e1 := indexWeight_split (p := p) hn 1 a
    have e2 := indexWeight_split (p := p) hn 1 b
    simp only [hs, Pi.one_apply, one_mul] at e1 e2
    have hd := coord_weight_pos (p := p) (baseIndex2 hn)
    have h' : (a (baseIndex2 hn) : ℝ) * coordWeight p (baseIndex2 hn) = b (baseIndex2 hn) * coordWeight p (baseIndex2 hn) := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' h'
  · obtain ⟨s, rfl⟩ := exists_nonbaseIndex_of_ne hn v hWitness
    exact hs s

theorem ncard_lowSlot_le (hn : 1 ≤ n) {lam : ℝ} (hLamLowerBound : 0 ≤ lam) (e ν : ℕ) :
    ((exactWeightIndicesFirstSlotLt p n e ν).ncard : ℝ) ≤ ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, coordWeight p (nonbaseIndex (n := n) s))) := by
  have hw := tiltedWeight_pos (p := p) (n := n) hLamLowerBound
  have hT : 0 ≤ (e : ℝ) + lam * ν := by
    have := mul_nonneg hLamLowerBound (Nat.cast_nonneg (α := ℝ) ν)
    have := Nat.cast_nonneg (α := ℝ) e
    linarith
  have h1 :
      (exactWeightIndicesFirstSlotLt p n e ν).ncard ≤
      {b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ | Finsupp.weight (tiltedWeight p n lam) b ≤ (e : ℝ) + lam
      * ν}.ncard := by
    refine Set.ncard_le_ncard_of_injOn restrictNonbase ?_ ?_ (finite_weight_le_of_pos hw _)
    · rintro a ⟨hExactWeight, hSecondWeightBound⟩
      change Finsupp.weight (tiltedWeight p n lam) (restrictNonbase a) ≤ (e : ℝ) + lam * ν
      rw [weight_restrictNonbase hn, hExactWeight]
      have h0 : 0 ≤ (a (baseIndex2 hn) : ℝ) * coordWeight p (baseIndex2 hn) :=
        mul_nonneg (Nat.cast_nonneg _) (coord_weight_pos (p := p) _).le
      have h2 : lam * indexWeight p firstSlotIndicator a ≤ lam * ν := mul_le_mul_of_nonneg_left hSecondWeightBound.le hLamLowerBound
      linarith
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
      exact eq_of_restrict_eq_of_weight_eq hn ha hb hab
  have h2 := extended_state_factor_count_le hw hT
  rw [card_nonbase_index hn, prod_tiltedWeight] at h2
  refine (Nat.cast_le.2 h1).trans (h2.trans ?_)
  have hS : 0 ≤ ∑ s, tiltedWeight p n lam s := Finset.sum_nonneg fun s _ => (hw s).le
  have hOneAddLamPos : 0 < 1 + lam := by linarith
  have hP : 0 < ∏ s, coordWeight p (nonbaseIndex (n := n) s) := Finset.prod_pos fun s _ => coord_weight_pos (p := p) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith [sum_tiltedWeight_le (p := p) hn hLamLowerBound]) _

def completeIndex (p : ℕ) (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) : WittMultiIndex (constDepth n) :=
  Finsupp.single (baseIndex2 hn) (e * p ^ (n - 1) - ∑ s, b s * p ^ (nonbaseIndex s).1.2)
      + Finsupp.mapDomain nonbaseIndex b

omit [Fact p.Prime] in
theorem completeIndex_nonbase (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (s : Fin n ⊕ Fin (n - 1)) : completeIndex p hn e b (nonbaseIndex s) = b s := by
  rw [completeIndex, Finsupp.add_apply, Finsupp.single_eq_of_ne (nonbaseIndex_ne_base hn s), zero_add]
  exact Finsupp.mapDomain_apply_of_injective nonbaseIndex_injective b s

omit [Fact p.Prime] in
theorem completeIndex_base (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) :
    completeIndex p hn e b (baseIndex2 hn) = e * p ^ (n - 1) - ∑ s, b s * p ^ (nonbaseIndex s).1.2 := by
  rw [completeIndex, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, hs⟩; exact nonbaseIndex_ne_base hn s hs),
        add_zero]

theorem indexWeight_completeIndex (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (hb : Finsupp.weight (fun s => coordWeight p (nonbaseIndex s)) b < e) : indexWeight p 1
        (completeIndex p hn e b) = e := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ∑ s, (b s : ℝ) * coordWeight p (nonbaseIndex s) =
      p * ((∑ s, b s * p ^ (nonbaseIndex s).1.2 : ℕ) : ℝ) / (p : ℝ) ^ n := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    show (b s : ℝ) * ((p : ℝ) ^ ((nonbaseIndex s).1.2 + 1) / (p : ℝ) ^ n) = _
    rw [pow_succ]
    ring
  rw [finsupp_weight_eq_sum_mul, key] at hb
  have hM : ∑ s, b s * p ^ (nonbaseIndex s).1.2 ≤ e * p ^ (n - 1) := by
    have h1 := (div_lt_iff₀ (pow_pos hp n)).1 hb
    rw [hpn] at h1
    have h2 : (p : ℝ) * ((∑ s, b s * p ^ (nonbaseIndex s).1.2 : ℕ) : ℝ) < p *
        ((e : ℝ) * (p : ℝ) ^ (n - 1)) := by
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_left h2 hp.le).le
  rw [indexWeight_split hn 1, completeIndex_base]
  simp only [completeIndex_nonbase, Pi.one_apply, one_mul]
  rw [key, Nat.cast_sub hM, coordWeight_base, hpn]
  push_cast
  field_simp
  ring

theorem ncard_exactWeight_ge (hn : 1 ≤ n) (e : ℕ) (he : 0 < e) :
    (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, coordWeight p (nonbaseIndex (n := n) s)) ≤
      (indicesOfExactWeight p n e).ncard := by
  have hw : ∀ s, 0 < coordWeight p (nonbaseIndex (n := n) s) := fun s => coord_weight_pos (p := p) _
  have h1 := volume_le_ncard_weight_lt hw (T := (e : ℝ)) (by exact_mod_cast he)
  rw [card_nonbase_index hn] at h1
  refine h1.trans (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard_of_injOn (completeIndex p hn e) (fun b hb => indexWeight_completeIndex hn e b hb) ?_
    ((finite_index_weight_le (p := p) (dep := constDepth n) (e : ℝ)).subset fun a (ha : indexWeight p 1 a = e) => ha.le)
  intro b _ b' _ h
  ext s
  rw [← completeIndex_nonbase (p := p) hn e b s, h, completeIndex_nonbase]

theorem count_comparison_of_params (hn : 1 ≤ n) {d e ν : ℕ} {lam : ℝ} (he : 0 < e) (hLamLowerBound : 0 ≤ lam)
    (h : (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^
        (2 * n)) :
    d * (exactWeightIndicesFirstSlotLt p n e ν).ncard < (indicesOfExactWeight p n e).ncard := by
  have hLowSlotNcardUpper := ncard_lowSlot_le (p := p) hn hLamLowerBound e ν
  have hExactWeightNcardLower := ncard_exactWeight_ge (p := p) hn e he
  obtain ⟨E, hE⟩ : ∃ E, E = (e : ℝ) + lam * ν + 2 * (2 + lam) := ⟨_, rfl⟩
  rw [← hE] at h hLowSlotNcardUpper
  have hePos : (0 : ℝ) < e := by exact_mod_cast he
  have heE : (e : ℝ) ≤ E := by
    have := mul_nonneg hLamLowerBound (Nat.cast_nonneg (α := ℝ) ν)
    linarith
  have hEpos : 0 < E := hePos.trans_le heE
  have hOneAddLamPos : 0 < 1 + lam := by linarith
  have hN : 2 * n = (2 * n - 1) + 1 := by omega
  have h' : (d : ℝ) * E ^ (2 * n - 1) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) := by
    rw [hN, pow_succ, pow_succ] at h
    have h2 : (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e ≤ (1 + lam) ^ n * (e : ℝ) ^
        (2 * n - 1) * E :=
      mul_le_mul_of_nonneg_left heE (mul_nonneg (pow_pos hOneAddLamPos n).le (pow_nonneg hePos.le _))
    have h3 : (d : ℝ) * E ^ (2 * n - 1) * E < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * E :=
      calc (d : ℝ) * E ^ (2 * n - 1) * E = d * (E ^ (2 * n - 1) * E) := by ring
        _ < (1 + lam) ^ n * ((e : ℝ) ^ (2 * n - 1) * e) := h
        _ = (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e := by ring
        _ ≤ _ := h2
    exact lt_of_mul_lt_mul_right h3 hEpos.le
  have hP : 0 < ∏ s, coordWeight p (nonbaseIndex (n := n) s) := Finset.prod_pos fun s _ => coord_weight_pos (p := p) _
  have hF : (0 : ℝ) < (2 * n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmid : (d : ℝ) *
      (E ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, coordWeight p (nonbaseIndex (n := n) s)))) <
      (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, coordWeight p (nonbaseIndex (n := n) s)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_lt_mul_of_pos_right h' (mul_pos hF hP)
    nlinarith
  have hfin : ((d * (exactWeightIndicesFirstSlotLt p n e ν).ncard : ℕ) : ℝ) < (indicesOfExactWeight p n e).ncard := by
    push_cast
    exact (mul_le_mul_of_nonneg_left hLowSlotNcardUpper (Nat.cast_nonneg d)).trans_lt (hmid.trans_le hExactWeightNcardLower)
  exact_mod_cast hfin

end Count

theorem aux_existence_counting_holds : auxExistenceCountingStatement := by
  intro n d e ν lam hn he hLamLowerBound h
  exact aux_exists_of_count n d e ν fun p _ => count_comparison_of_params (p := p) hn he hLamLowerBound h

end ArithBounds.RothTheorem2

end
