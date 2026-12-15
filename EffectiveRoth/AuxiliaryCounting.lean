import EffectiveRoth.WittLinearEmbedding
import EffectiveRoth.WitnessSpecs

/-!
# Auxiliary Witt polynomials by dimension counting

Reading edition of project 11:
- `P.M75506` (lines 52–56): existence of a nonzero exact-weight auxiliary polynomial in the
  approximation ideals of `d` primitive linear Witt forms
- `P.M48899` (lines 10–173): finrank of `restrictSupport`, embedding of single-variable Witt
  indices into the first slot, and the finite-dimensional intersection argument yielding a nonzero
  auxiliary polynomial whenever the counting inequality holds
-/

open MvPolynomial
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace EffectiveRothReading

-- Project 11 · P.M48899 · lines 10–92
/-- The `K`-dimension of polynomials supported on `s` equals the cardinality of `s`. -/
theorem finrank_restrictSupport {K : Type} [Field K] {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

/-- Embed a one-variable Witt coordinate index into the first slot of two-variable coordinates. -/
def firstSlotCoord (n : ℕ) (u : WittCoordIdx (fun _ : Unit => n)) :
    WittCoordIdx (constantDepth 2 n) :=
  ⟨(0, u.1.2), u.2⟩

theorem firstSlotCoord_injective (n : ℕ) : Function.Injective (firstSlotCoord n) := by
  rintro ⟨⟨⟨⟩, j⟩, hj⟩ ⟨⟨⟨⟩, j'⟩, hj'⟩ h
  have : j = j' := congrArg (fun v : WittCoordIdx (constantDepth 2 n) => v.1.2) h
  subst this
  rfl

theorem wittVariables_zero_coeff {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K]
    (u : WittCoordIdx (fun _ : Unit => n)) :
    (wittVariables p (constantDepth 2 n) K 0).coeff u.1.2 = X (firstSlotCoord n u) := by
  show (if h : u.1.2 < n then (X ⟨(0, u.1.2), h⟩ : WittCoordinatePolynomial K (constantDepth 2 n)) else 0) = _
  exact dite_eq_left u.2

theorem monomial_mem_firstSlot_approximationIdeal {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K]
    {t : ℝ} (a : WittMultiIndex (constantDepth 2 n)) (ha : t ≤ indexWeight p firstSlotIndicator a) :
    monomial a (1 : K) ∈ approximationIdeal p K (constantDepth 2 n) n
      (wittVariables p (constantDepth 2 n) K 0) t := by
  classical
  set b : WittMultiIndex (fun _ : Unit => n) :=
    Finsupp.comapDomain (firstSlotCoord n) a (fun _ _ _ _ h => firstSlotCoord_injective n h) with hbDef
  set m : WittMultiIndex (constantDepth 2 n) := Finsupp.mapDomain (firstSlotCoord n) b with hmDef
  have hm : ∀ u, m (firstSlotCoord n u) = a (firstSlotCoord n u) := fun u => by
    rw [hmDef]
    have h1 : Finsupp.mapDomain (firstSlotCoord n) b (firstSlotCoord n u) = b u :=
      Finsupp.mapDomain_apply_of_injective (firstSlotCoord_injective n) b u
    rw [h1, hbDef]
    rfl
  have hrange : ∀ v : WittCoordIdx (constantDepth 2 n), v.1.1 = 0 →
      ∃ u, firstSlotCoord n u = v := fun v hZero =>
    ⟨⟨((), v.1.2), v.2⟩, Subtype.ext (Prod.ext hZero.symm rfl)⟩
  have hle : m ≤ a := by
    intro v
    by_cases hZero : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v hZero
      exact (hm u).le
    · have h0 : Finsupp.mapDomain (firstSlotCoord n) b v = 0 :=
        Finsupp.mapDomain_of_notMem_range b v (by rintro ⟨u, rfl⟩; exact hZero rfl)
      rw [hmDef, h0]
      exact Nat.zero_le _
  have hWeightEq : indexWeight p firstSlotIndicator m = indexWeight p 1 b := by
    rw [hmDef]
    simp only [indexWeight, Finsupp.weight_apply]
    exact (Finsupp.sum_mapDomain_index
        (h := fun (i : WittCoordIdx (constantDepth 2 n)) (c : ℕ) =>
          c • (firstSlotIndicator i.1.1 * coordWeight p i))
        (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans
      (Finsupp.sum_congr fun u _ => by
        simp [firstSlotIndicator, firstSlotCoord, coordWeight, constantDepth])
  have hWeightZero : indexWeight p firstSlotIndicator (a - m) = 0 := by
    simp only [indexWeight, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hZero : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v hZero
      simp [hm u]
    · simp [firstSlotIndicator, hZero]
  have hb : t ≤ indexWeight p 1 b := by
    have hWeightAdd :
        indexWeight p firstSlotIndicator ((a - m) + m) =
          indexWeight p firstSlotIndicator (a - m) + indexWeight p firstSlotIndicator m := by
      simp only [indexWeight, map_add]
    rw [tsub_add_cancel_of_le hle] at hWeightAdd
    linarith
  have hgen : monomial m (1 : K) ∈ approximationIdeal p K (constantDepth 2 n) n
      (wittVariables p (constantDepth 2 n) K 0) t := by
    apply Ideal.subset_span
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨monomial b 1, ?_, ?_⟩
    · rw [weightAtLeast, mem_restrictSupport_iff, support_monomial, ite_eq_right one_ne_zero]
      simpa using hb
    · rw [AlgHom.toLinearMap_apply, evalWitt, aeval_monomial, map_one, one_mul, hmDef, monomial_eq,
        C_1, one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact Finsupp.prod_congr fun u _ => congrArg (· ^ b u) (wittVariables_zero_coeff u)
  have h := Ideal.mul_mem_left _ (monomial (a - m) (1 : K)) hgen
  rwa [monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle] at h

theorem mem_firstSlot_approximationIdeal_of_support_weight {p : ℕ} [Fact p.Prime] {n : ℕ}
    {K : Type} [Field K] {t : ℝ} (Q : WittCoordinatePolynomial K (constantDepth 2 n))
    (hQ : ∀ a ∈ Q.support, t ≤ indexWeight p firstSlotIndicator a) :
    Q ∈ approximationIdeal p K (constantDepth 2 n) n (wittVariables p (constantDepth 2 n) K 0) t := by
  rw [Q.as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have h := Ideal.mul_mem_left _ (C (Q.coeff a))
    (monomial_mem_firstSlot_approximationIdeal (K := K) a (hQ a ha))
  rwa [C_mul_monomial, mul_one] at h

-- Project 11 · P.M48899 · lines 94–163
/-- Given `d` injective weight-preserving coordinate embeddings sending the first-slot ideal into
the ideals of `l i`, the counting inequality produces a nonzero exact-weight common member. -/
theorem exists_common_auxiliary_polynomial {p : ℕ} [Fact p.Prime] {n d e ν : ℕ} {K : Type} [Field K]
    (σ : Fin d → WittCoordinatePolynomial K (constantDepth 2 n) →ₐ[K]
      WittCoordinatePolynomial K (constantDepth 2 n))
    (l : Fin d → WittVector p (WittCoordinatePolynomial K (constantDepth 2 n)))
    (hinj : ∀ i, Function.Injective (σ i))
    (hWeight : ∀ i (Q : WittCoordinatePolynomial K (constantDepth 2 n)),
      Q ∈ exactWeight p (constantDepth 2 n) K 1 e →
      σ i Q ∈ exactWeight p (constantDepth 2 n) K 1 e)
    (hIdeal : ∀ i (Q : WittCoordinatePolynomial K (constantDepth 2 n)),
      Q ∈ approximationIdeal p K (constantDepth 2 n) n (wittVariables p (constantDepth 2 n) K 0) ν →
      σ i Q ∈ approximationIdeal p K (constantDepth 2 n) n (l i) ν)
    (h : d * (exactWeightFirstSlotLt p n e ν).ncard < (exactWeightIndices p n e).ncard) :
    ∃ Q : WittCoordinatePolynomial K (constantDepth 2 n),
      Q ≠ 0 ∧ Q ∈ exactWeight p (constantDepth 2 n) K 1 e ∧
      ∀ i, Q ∈ approximationIdeal p K (constantDepth 2 n) n (l i) ν := by
  classical
  have hfin : (exactWeightIndices p n e).Finite := Set.finite_of_ncard_pos (by omega)
  have : Finite ↥(exactWeightIndices p n e) := hfin.to_subtype
  have : FiniteDimensional K ↥(exactWeight p (constantDepth 2 n) K 1 e) :=
    Module.Finite.of_basis (basisRestrictSupport K (exactWeightIndices p n e))
  have hWr : Module.finrank K ↥(exactWeight p (constantDepth 2 n) K 1 e) =
      (exactWeightIndices p n e).ncard :=
    finrank_restrictSupport (exactWeightIndices p n e)
  have hcard :
      (exactWeightIndices p n e \ exactWeightFirstSlotLt p n e ν).ncard +
        (exactWeightFirstSlotLt p n e ν).ncard =
      (exactWeightIndices p n e).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (fun a ha => ha.1) hfin
  have hRestrictLe :
      restrictSupport K (exactWeightIndices p n e \ exactWeightFirstSlotLt p n e ν) ≤
        exactWeight p (constantDepth 2 n) K 1 e := by
    intro Q hQ
    have hs : (↑Q.support : Set (WittMultiIndex (constantDepth 2 n))) ⊆
        exactWeightIndices p n e \ exactWeightFirstSlotLt p n e ν := hQ
    exact (show (↑Q.support : Set (WittMultiIndex (constantDepth 2 n))) ⊆ exactWeightIndices p n e from
      hs.trans fun a ha => ha.1)
  let U : Fin d → Submodule K (WittCoordinatePolynomial K (constantDepth 2 n)) := fun i =>
    (restrictSupport K (exactWeightIndices p n e \ exactWeightFirstSlotLt p n e ν)).map
      (σ i).toLinearMap
  have hUW : ∀ i, U i ≤ exactWeight p (constantDepth 2 n) K 1 e := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact hWeight i Q (hRestrictLe hQ)
  have hFinrank : ∀ i, Module.finrank K ↥(U i) =
      (exactWeightIndices p n e \ exactWeightFirstSlotLt p n e ν).ncard := fun i =>
    (Submodule.equivMapOfInjective _ (hinj i) _).finrank_eq.symm.trans (finrank_restrictSupport _)
  have hUMem : ∀ i, ∀ Q ∈ U i, Q ∈ approximationIdeal p K (constantDepth 2 n) n (l i) ν := by
    rintro i _ ⟨Q, hQ, rfl⟩
    refine hIdeal i Q (mem_firstSlot_approximationIdeal_of_support_weight Q fun a ha => ?_)
    have hs : (↑Q.support : Set (WittMultiIndex (constantDepth 2 n))) ⊆
        exactWeightIndices p n e \ exactWeightFirstSlotLt p n e ν := hQ
    have ha' := hs (Finset.mem_coe.mpr ha)
    exact not_lt.mp fun hlt => ha'.2 ⟨ha'.1, hlt⟩
  have key : ∀ s : Finset (Fin d),
      Module.finrank K ↥(exactWeight p (constantDepth 2 n) K 1 e) ≤
        Module.finrank K ↥(exactWeight p (constantDepth 2 n) K 1 e ⊓ ⨅ i ∈ s, U i) +
          s.card * (exactWeightFirstSlotLt p n e ν).ncard := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0 :
          exactWeight p (constantDepth 2 n) K 1 e ⊓ ⨅ i ∈ (∅ : Finset (Fin d)), U i =
            exactWeight p (constantDepth 2 n) K 1 e := by
        simp
      rw [h0, Finset.card_empty, zero_mul, add_zero]
    intro i s hi ih
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, add_one_mul]
    have hA :
        exactWeight p (constantDepth 2 n) K 1 e ⊓ (U i ⊓ ⨅ j ∈ s, U j) =
          (exactWeight p (constantDepth 2 n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊓ U i := by
      rw [inf_comm (U i), inf_assoc]
    rw [hA]
    have : FiniteDimensional K ↥(exactWeight p (constantDepth 2 n) K 1 e ⊓ ⨅ j ∈ s, U j) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have : FiniteDimensional K ↥(U i) := Submodule.finiteDimensional_of_le (hUW i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (exactWeight p (constantDepth 2 n) K 1 e ⊓ ⨅ j ∈ s, U j) (U i)
    have h2 :
        Module.finrank K ↥((exactWeight p (constantDepth 2 n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊔ U i) ≤
          Module.finrank K ↥(exactWeight p (constantDepth 2 n) K 1 e) :=
      Submodule.finrank_mono (sup_le inf_le_left (hUW i))
    have h3 := hFinrank i
    generalize s.card * (exactWeightFirstSlotLt p n e ν).ncard = k at *
    omega
  have hk := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have hInfNeBot :
      (exactWeight p (constantDepth 2 n) K 1 e ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin d)), U i) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hk
    generalize d * (exactWeightFirstSlotLt p n e ν).ncard = k at *
    omega
  obtain ⟨Q, hQ, hQNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hInfNeBot
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_const] at hQ
  exact ⟨Q, hQNe, hQ.1, fun i => hUMem i Q (hQ.2 i)⟩

-- Project 11 · P.M48899 · lines 165–172
/-- Reduce auxiliary polynomial existence to the cardinality comparison on Witt multi-indices. -/
theorem auxiliary_witt_polynomial_at_of_count (n d e ν : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime],
      d * (exactWeightFirstSlotLt p n e ν).ncard < (exactWeightIndices p n e).ncard) :
    AuxiliaryWittPolynomialAt n d e ν := by
  intro p _ α β hprim
  choose σ hinj hWeight hIdeal using
    fun i => exists_injective_coordinate_change p n (α i) (β i) (hprim i)
  exact exists_common_auxiliary_polynomial σ (fun i => linearWittForm p n (α i) (β i)) hinj
    (fun i Q hQ => hWeight i e Q hQ) (fun i Q hQ => hIdeal i ν Q hQ) (h p)

end EffectiveRothReading
