/- Reading edition
Defines reduction of polynomials and systems modulo a valuation on ℚ̄, proves the residue
field is algebraically closed, and shows residue orbits are finite and backward residue
sequences periodic.
-/

import Mathlib
import P.AdditionalResults.P.PolarizedDynamicalSystemDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial ArithmeticBackground
noncomputable section

abbrev ResidueField6 (V : ValuationSubring Qbar) : Type := IsLocalRing.ResidueField V

open Classical in
def residueOf (V : ValuationSubring Qbar) (a : Qbar) : ResidueField6 V :=
  if h : a ∈ V then IsLocalRing.residue V ⟨a, h⟩ else 0

def reducePoly {ι : Type} (V : ValuationSubring Qbar) (P : MvPolynomial ι Qbar) : MvPolynomial ι (ResidueField6 V) :=
  ∑ m ∈ P.support, monomial m (residueOf V (P.coeff m))

def reducedDefiningIdeal (S : Scheme2 Qbar) (V : ValuationSubring Qbar) : Ideal (MvPolynomial S.ι (ResidueField6 V)) :=
  Ideal.span (reducePoly V '' {P | P ∈ S.I ∧ ∀ m, P.coeff m ∈ V})

def reducedCoordinate (S : Scheme2 Qbar) (V : ValuationSubring Qbar) (i : S.ι) : MvPolynomial S.ι (ResidueField6 V) := reducePoly V (S.F i)

structure GoodReduction5 (S : Scheme2 Qbar) (V : ValuationSubring Qbar) : Prop where
  coef : ∀ i m, (S.F i).coeff m ∈ V
  prime : (reducedDefiningIdeal S V).IsPrime
  normal : IsIntegrallyClosed (MvPolynomial S.ι (ResidueField6 V) ⧸ reducedDefiningIdeal S V)
  indep : ∀ P : MvPolynomial (Fin S.n) (ResidueField6 V), rename Sum.inl P ∈ reducedDefiningIdeal S V → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin S.n) (ResidueField6 V)), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[ResidueField6 V] MvPolynomial S.ι (ResidueField6 V)).toRingHom (X (Sum.inr j)) ∈ reducedDefiningIdeal S V
  maps : ∀ P ∈ reducedDefiningIdeal S V, bind₁ (reducedCoordinate S V) P ∈ reducedDefiningIdeal S V
  pole : ∀ (Ω : Type) [Field Ω] [Algebra (ResidueField6 V) Ω] (y : S.ι → Ω) (O : ValuationSubring Ω), Over (ResidueField6 V) O →
    reducedDefiningIdeal S V ≤ defectIdeal (ResidueField6 V) y →
    max 1 (maxValuation2 O fun i => aeval y (reducedCoordinate S V (.inl i))) = max 1 (maxValuation2 O fun i => y (.inl i)) ^ S.d

def reducedSystem (S : Scheme2 Qbar) (V : ValuationSubring Qbar) (h : GoodReduction5 S V) : PolarizedDynamicalSystem (ResidueField6 V) where
  n := S.n
  M := S.M
  d := S.d
  two_le := S.two_le
  I := reducedDefiningIdeal S V
  prime := h.prime
  normal := h.normal
  indep := h.indep
  integral := h.integral
  F := reducedCoordinate S V
  maps := h.maps
  pole := h.pole

theorem residueField_isAlgClosed (V : ValuationSubring Qbar) : IsAlgClosed (ResidueField6 V) := by
  open Polynomial in
  refine IsAlgClosed.of_exists_root _ (fun p hpDeg hirr => ?_)
  obtain ⟨q, hqLifts, hqDeg, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective p) hpDeg
  have hDegNe : (q.map (algebraMap V Qbar)).degree ≠ 0 := by
    rw [hqm.degree_map, hqDeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hDegNe
  have hint : IsIntegral V a := ⟨q, hqm, by rw [← Polynomial.eval_map]; exact ha⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := Qbar)).1 hint
  have hy : q.eval y = 0 := by
    have h0 : algebraMap V Qbar (q.eval y) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact ha
    exact (map_eq_zero_iff _ (IsFractionRing.injective V Qbar)).1 h0
  refine ⟨IsLocalRing.residue V y, ?_⟩
  rw [← hqLifts, Polynomial.eval_map, Polynomial.eval₂_at_apply, hy, map_zero]

theorem comap_valuation_natCast_lt_one (Ω : Type) [Field Ω] [Algebra Qbar Ω] (O : ValuationSubring Ω) (p : ℕ)
    (h : O.valuation (p : Ω) < 1) : (O.comap (algebraMap Qbar Ω)).valuation (p : Qbar) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have hmem : ((p : Qbar)) ∈ O.comap (algebraMap Qbar Ω) := by
    rw [ValuationSubring.mem_comap, map_natCast]
    exact natCast_mem O p
  have h1 : (O.comap (algebraMap Qbar Ω)).valuation (p : Qbar) = 1 :=
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 hmem) hc
  have hinv : ((p : Qbar))⁻¹ ∈ O.comap (algebraMap Qbar Ω) := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  rw [ValuationSubring.mem_comap, map_inv₀, map_natCast, ← ValuationSubring.valuation_le_one_iff,
    map_inv₀] at hinv
  have hp0 : O.valuation (p : Ω) ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hinv
    have : (p : Qbar) = 0 := by
      rw [← map_eq_zero_iff _ (algebraMap Qbar Ω).injective, map_natCast]
      exact (Valuation.zero_iff _).1 h0
    rw [this, map_zero] at h1
    exact zero_ne_one h1
  have := (inv_le_one₀ (pos_iff_ne_zero.2 hp0)).1 hinv
  exact absurd h (not_lt.2 this)

theorem residueOf_coe (V : ValuationSubring Qbar) (a : V) : residueOf V (a : Qbar) = IsLocalRing.residue V a := by
  simp [residueOf, a.2]

theorem exists_integral_lift_poly {ι : Type} (V : ValuationSubring Qbar) (P : MvPolynomial ι Qbar)
    (hP : ∀ m, P.coeff m ∈ V) :
    ∃ Q : MvPolynomial ι V, map V.subtype Q = P ∧ map (IsLocalRing.residue V) Q = reducePoly V P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_monomial]
    exact (MvPolynomial.as_sum P).symm
  · rw [map_sum]
    simp only [map_monomial]
    unfold reducePoly
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← residueOf_coe V ⟨P.coeff m, hP m⟩]

theorem aeval_reducePoly_eq_residue {ι : Type} (V : ValuationSubring Qbar) (P : MvPolynomial ι Qbar)
    (hP : ∀ m, P.coeff m ∈ V) (w : ι → Qbar) (hw : ∀ i, w i ∈ V) :
    aeval (fun i => residueOf V (w i)) (reducePoly V P) = residueOf V (aeval w P) := by
  obtain ⟨Q, h1, h2⟩ := exists_integral_lift_poly V P hP
  set w' : ι → V := fun i => ⟨w i, hw i⟩
  have hw1 : (fun i => residueOf V (w i)) = fun i => IsLocalRing.residue V (w' i) := by
    funext i; exact residueOf_coe V (w' i)
  have hwEq : w = fun i => V.subtype (w' i) := by funext i; rfl
  rw [← h2, ← h1, hw1, hwEq, aeval_def, eval₂_map, aeval_def, eval₂_map]
  have e1 : eval₂ ((algebraMap (ResidueField6 V) (ResidueField6 V)).comp (IsLocalRing.residue V))
      (fun i => IsLocalRing.residue V (w' i)) Q = IsLocalRing.residue V (eval w' Q) := by
    rw [eval_eq, eval₂_eq, map_sum]
    simp [map_prod, map_pow]
  have e2 : eval₂ ((algebraMap Qbar Qbar).comp V.subtype) (fun i => V.subtype (w' i)) Q =
      ((eval w' Q : V) : Qbar) := by
    rw [eval_eq, eval₂_eq]
    simp
  rw [e1, e2, residueOf_coe]

theorem reducedSystem_map_residue (S : Scheme2 Qbar) (V : ValuationSubring Qbar) (h : GoodReduction5 S V) (w : S.ι → Qbar) (hw : ∀ i, w i ∈ V) :
    (reducedSystem S V h).map_mem2 (fun i => residueOf V (w i)) = fun i => residueOf V (S.map_mem2 w i) := by
  funext j
  show aeval (fun i => residueOf V (w i)) (reducedCoordinate S V j) = residueOf V (aeval w (S.F j))
  exact aeval_reducePoly_eq_residue V (S.F j) (h.coef j) w hw

theorem map_mem_of_goodReduction (S : Scheme2 Qbar) (V : ValuationSubring Qbar) (h : GoodReduction5 S V) (w : S.ι → Qbar)
    (hw : ∀ i, w i ∈ V) (i : S.ι) : S.map_mem2 w i ∈ V := by
  show aeval w (S.F i) ∈ V
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine V.toSubring.sum_mem fun m _ => V.toSubring.mul_mem ?_ ?_
  · simpa using h.coef i m
  · exact V.toSubring.prod_mem fun j _ => V.toSubring.pow_mem (hw j) _

theorem iterate_mem_of_goodReduction (S : Scheme2 Qbar) (V : ValuationSubring Qbar) (h : GoodReduction5 S V) (x : S.ι → Qbar) (hx : ∀ i, x i ∈ V) :
    ∀ n i, S.map_mem2^[n] x i ∈ V := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact map_mem_of_goodReduction S V h _ ih i

theorem numberField_residues_finite (K : IntermediateField ℚ Qbar) (hK : FiniteDimensional ℚ K)
    (V : ValuationSubring Qbar) (p : ℕ) (hp : p.Prime) (hV : V.valuation (p : Qbar) < 1) :
    {r : ResidueField6 V | ∃ a : V, (a : Qbar) ∈ K ∧ IsLocalRing.residue V a = r}.Finite := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpk : ((p : ℕ) : ResidueField6 V) = 0 := by
    have hm : (p : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [ValuationSubring.valuation_lt_one_iff]; simpa using hV
    rw [← map_natCast (IsLocalRing.residue V)]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hm
  have : CharP (ResidueField6 V) p := (CharP.charP_iff_prime_eq_zero hp).2 hpk
  let _ : Algebra (ZMod p) (ResidueField6 V) := ZMod.algebra (ResidueField6 V) p
  set S0 := {r : ResidueField6 V | ∃ a : V, (a : Qbar) ∈ K ∧ IsLocalRing.residue V a = r} with hS0
  have key : ∀ t : Finset (ResidueField6 V), (LinearIndependent (ZMod p) fun i : t => (i : ResidueField6 V)) →
      (t : Set (ResidueField6 V)) ⊆ S0 → t.card ≤ Module.finrank ℚ K := by
    intro t ht hResidue
    have hlift : ∀ i : t, ∃ a : V, (a : Qbar) ∈ K ∧ IsLocalRing.residue V a = i := fun i => hResidue i.2
    choose a haK har using hlift
    let f : t → K := fun i => ⟨a i, haK i⟩
    have hfLinIndep : LinearIndependent ℤ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hNonzero
      push Not at hNonzero
      obtain ⟨i0, hgI0⟩ := hNonzero
      obtain ⟨h, hgh, hgcd⟩ := Finset.extract_gcd g (Finset.univ_nonempty_iff.2 ⟨i0⟩)
      have hd : Finset.univ.gcd g ≠ 0 := by
        intro hGcdZero; apply hgI0; rw [Finset.gcd_eq_zero_iff] at hGcdZero; exact hGcdZero i0 (Finset.mem_univ _)
      have hh : ∑ i, h i • f i = 0 := by
        have h2 : (Finset.univ.gcd g) • ∑ i, h i • f i = 0 := by
          rw [Finset.smul_sum, ← hg]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [hgh i (Finset.mem_univ _), mul_smul]
        exact (smul_eq_zero.1 h2).resolve_left hd
      have hV0 : ∑ i, (h i : V) * a i = 0 := by
        apply Subtype.ext
        have h3 := congrArg (fun z : K => (z : Qbar)) hh
        simpa [f, zsmul_eq_mul] using h3
      have hk : ∑ i, ((h i : ZMod p)) • (i : ResidueField6 V) = 0 := by
        have h4 := congrArg (IsLocalRing.residue V) hV0
        rw [map_sum, map_zero] at h4
        rw [← h4]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_intCast, har i, Algebra.smul_def, map_intCast]
      have hpDvd : ∀ i, (p : ℤ) ∣ h i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((Fintype.linearIndependent_iff.1 ht) (fun i => (h i : ZMod p)) hk i)
      have h5 : (p : ℤ) ∣ Finset.univ.gcd h := Finset.dvd_gcd fun i _ => hpDvd i
      rw [hgcd] at h5
      have hpOne : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h5
      exact hp.ne_one (by exact_mod_cast hpOne)
    have hRatIndep : LinearIndependent ℚ f := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hfLinIndep
    have h7 := hRatIndep.fintype_card_le_finrank
    simpa using h7
  obtain ⟨b, hSub, hSpan, hLinIndep⟩ := exists_linearIndependent (ZMod p) S0
  have hbFinite : b.Finite := by
    by_contra hinf
    obtain ⟨t, htSub, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℚ K + 1)
    have htIndep : LinearIndependent (ZMod p) fun i : t => (i : ResidueField6 V) := hLinIndep.comp (fun i : t => (⟨i.1, htSub i.2⟩ : b)) (fun i j hij => by simp only [Subtype.mk.injEq] at hij; exact Subtype.ext hij)
    have := key t htIndep (htSub.trans hSub)
    omega
  have : FiniteDimensional (ZMod p) (Submodule.span (ZMod p) S0) := by
    rw [← hSpan]; exact FiniteDimensional.span_of_finite (ZMod p) hbFinite
  have : Finite (Submodule.span (ZMod p) S0) := Module.finite_of_finite (ZMod p)
  exact (Set.toFinite ((Submodule.span (ZMod p) S0 : Set (ResidueField6 V)))).subset Submodule.subset_span

theorem orbit_residues_finite (S : Scheme2 Qbar) (x : S.ι → Qbar) (V : ValuationSubring Qbar) (p : ℕ) (hp : p.Prime)
    (hV : V.valuation (p : Qbar) < 1) : {u : S.ι → ResidueField6 V | ∃ n, u = fun i => residueOf V (S.map_mem2^[n] x i)}.Finite := by
  classical
  set G : Set Qbar := Set.range x ∪ ⋃ i, (fun m => (S.F i).coeff m) '' ((S.F i).support : Set _) with hG
  have hGf : G.Finite :=
    (Set.finite_range x).union (Set.finite_iUnion fun i => (Finset.finite_toSet _).image _)
  have : Finite G := hGf.to_subtype
  have hK : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have hCoeffMem : ∀ i m, (S.F i).coeff m ∈ IntermediateField.adjoin ℚ G := by
    intro i m
    by_cases hm : m ∈ (S.F i).support
    · exact IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_iUnion.2 ⟨i, m, hm, rfl⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]; exact zero_mem _
  have hIterMem : ∀ n i, S.map_mem2^[n] x i ∈ IntermediateField.adjoin ℚ G := by
    intro n
    induction n with
    | zero => intro i; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      simp only [PolarizedDynamicalSystem.map_mem2]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      exact sum_mem fun m _ => mul_mem (by simpa using hCoeffMem i m) (prod_mem fun j _ => pow_mem (ih j) _)
  have hT := (numberField_residues_finite (IntermediateField.adjoin ℚ G) hK V p hp hV).insert 0
  refine (Set.Finite.pi (t := fun _ : S.ι => insert (0 : ResidueField6 V)
    {r : ResidueField6 V | ∃ a : V, (a : Qbar) ∈ IntermediateField.adjoin ℚ G ∧ IsLocalRing.residue V a = r})
    fun _ => hT).subset ?_
  rintro u ⟨n, rfl⟩
  rw [Set.mem_univ_pi]
  intro i
  simp only [residueOf]
  split_ifs with h
  · exact Or.inr ⟨⟨_, h⟩, hIterMem n i, rfl⟩
  · exact Or.inl rfl

theorem residueOf_eq_of_close (Ω : Type) [Field Ω] [Algebra Qbar Ω] (O : ValuationSubring Ω) (a c : Qbar)
    (ha : a ∈ O.comap (algebraMap Qbar Ω)) (hc : c ∈ O.comap (algebraMap Qbar Ω))
    (h : O.valuation (algebraMap Qbar Ω a - algebraMap Qbar Ω c) < 1) :
    residueOf (O.comap (algebraMap Qbar Ω)) a = residueOf (O.comap (algebraMap Qbar Ω)) c := by
  unfold residueOf
  simp only [ha, hc, ↓reduceDIte]
  apply (Ideal.Quotient.eq).2
  by_contra hn
  have hu : IsUnit ((⟨a, ha⟩ : O.comap (algebraMap Qbar Ω)) - ⟨c, hc⟩) := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
  obtain ⟨u, hu⟩ := hu
  have huEq : ((u : O.comap (algebraMap Qbar Ω)) : Qbar) = a - c := by rw [hu]; rfl
  have hinv : ((u : O.comap (algebraMap Qbar Ω)) : Qbar) * (((u⁻¹ : (O.comap (algebraMap Qbar Ω))ˣ) :
      O.comap (algebraMap Qbar Ω)) : Qbar) = 1 := by
    have := congrArg Subtype.val u.mul_inv
    exact this
  have hmem : algebraMap Qbar Ω (((u⁻¹ : (O.comap (algebraMap Qbar Ω))ˣ) : O.comap (algebraMap Qbar Ω)) : Qbar) ∈ O :=
    ValuationSubring.mem_comap.1 (((u⁻¹ : (O.comap (algebraMap Qbar Ω))ˣ) : O.comap (algebraMap Qbar Ω)).2)
  have hle := (ValuationSubring.valuation_le_one_iff O _).2 hmem
  have h1 := congrArg (fun z => O.valuation (algebraMap Qbar Ω z)) hinv
  simp only [map_mul, map_one, huEq, map_sub] at h1
  have : O.valuation (algebraMap Qbar Ω a - algebraMap Qbar Ω c) *
      O.valuation (algebraMap Qbar Ω (((u⁻¹ : (O.comap (algebraMap Qbar Ω))ˣ) : O.comap (algebraMap Qbar Ω)) : Qbar))
      < 1 :=
    lt_of_le_of_lt (by
      calc _ ≤ O.valuation (algebraMap Qbar Ω a - algebraMap Qbar Ω c) * 1 := by gcongr
        _ = _ := mul_one _) h
  rw [h1] at this
  exact lt_irrefl _ this

theorem valuation_aeval_sub_lt_one3 (ι : Type) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (O : ValuationSubring Ω)
    (P : MvPolynomial ι Qbar) (hP : ∀ m, P.coeff m ∈ O.comap (algebraMap Qbar Ω)) (u v : ι → Ω)
    (hu : ∀ i, u i ∈ O) (hWitness : ∀ i, v i ∈ O) (huv : ∀ i, O.valuation (u i - v i) < 1) :
    O.valuation (aeval u P - aeval v P) < 1 := by
  obtain ⟨Q, rfl⟩ : P ∈ Set.range (MvPolynomial.map (O.comap (algebraMap Qbar Ω)).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.1 hx
    exact ⟨⟨_, hP m⟩, rfl⟩
  let g : O.comap (algebraMap Qbar Ω) →+* O :=
    ((algebraMap Qbar Ω).comp (O.comap (algebraMap Qbar Ω)).subtype).codRestrict O (fun x => x.2)
  have key : ∀ (w : ι → Ω) (w' : ι → O), (∀ i, (w' i : Ω) = w i) →
      aeval w (MvPolynomial.map (O.comap (algebraMap Qbar Ω)).subtype Q) = ((eval₂ g w' Q : O) : Ω) := by
    intro w w' hw
    have e1 : ((eval₂ g w' Q : O) : Ω) = eval₂ (O.subtype.comp g) (O.subtype ∘ w') Q :=
      eval₂_comp_left O.subtype g w' Q
    rw [e1, aeval_def, eval₂_map]
    congr 1
    funext i
    exact (hw i).symm
  rw [key u (fun i => ⟨u i, hu i⟩) (fun _ => rfl), key v (fun i => ⟨v i, hWitness i⟩) (fun _ => rfl)]
  show O.valuation ((eval₂ g (fun i => ⟨u i, hu i⟩) Q - eval₂ g (fun i => ⟨v i, hWitness i⟩) Q : O) : Ω) < 1
  rw [← ValuationSubring.valuation_lt_one_iff, ← Ideal.Quotient.eq, eval₂_comp_left, eval₂_comp_left]
  congr 1
  funext i
  exact Ideal.Quotient.eq.2 ((ValuationSubring.valuation_lt_one_iff O _).2 (huv i))

theorem residue_backward_orbit_step (S : Scheme2 Qbar) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (O : ValuationSubring Ω)
    (h : GoodReduction5 S (O.comap (algebraMap Qbar Ω))) (y : ℤ → S.ι → Ω) (w : ℤ → S.ι → Qbar)
    (hy : ∀ b, S.map_mem2 (y (b + 1)) = y b)
    (hw : ∀ b i, w b i ∈ O.comap (algebraMap Qbar Ω) ∧ O.valuation (y b i - algebraMap Qbar Ω (w b i)) < 1) (b : ℤ) :
    (fun i => residueOf (O.comap (algebraMap Qbar Ω)) (S.map_mem2 (w (b + 1)) i)) =
      fun i => residueOf (O.comap (algebraMap Qbar Ω)) (w b i) := by
  funext i
  have hyMem : ∀ c j, y c j ∈ O := fun c j => by
    have h1 := (hw c j).2
    have h2 := ValuationSubring.mem_comap.1 (hw c j).1
    have e : y c j = (y c j - algebraMap Qbar Ω (w c j)) + algebraMap Qbar Ω (w c j) := by ring
    rw [e]
    exact O.add_mem _ _ ((ValuationSubring.valuation_le_one_iff O _).1 (le_of_lt h1)) h2
  have happ : ∀ c j, S.map_mem2 (w c) j = aeval (w c) (S.F j) := fun _ _ => rfl
  apply residueOf_eq_of_close Ω O
  · rw [happ]
    show eval (w (b + 1)) (S.F i) ∈ _
    exact eval_mem (fun m _ => h.coef i m) (fun j => (hw (b + 1) j).1)
  · exact (hw b i).1
  · have e1 : algebraMap Qbar Ω (S.map_mem2 (w (b + 1)) i) =
        aeval (fun j => algebraMap Qbar Ω (w (b + 1) j)) (S.F i) := by
      rw [happ]
      exact (aeval_algebraMap_apply Ω (w (b + 1)) (S.F i)).symm
    have e2 : y b i = aeval (y (b + 1)) (S.F i) := by rw [← hy b]; rfl
    have hDiffEq : algebraMap Qbar Ω (S.map_mem2 (w (b + 1)) i) - algebraMap Qbar Ω (w b i) =
        (aeval (fun j => algebraMap Qbar Ω (w (b + 1) j)) (S.F i) - aeval (y (b + 1)) (S.F i)) +
          (y b i - algebraMap Qbar Ω (w b i)) := by
      rw [e1, ← e2]; ring
    rw [hDiffEq]
    apply Valuation.map_add_lt _ _ (hw b i).2
    apply valuation_aeval_sub_lt_one3 _ Ω O (S.F i) (fun m => h.coef i m)
    · exact fun j => ValuationSubring.mem_comap.1 (hw (b + 1) j).1
    · exact hyMem (b + 1)
    · intro j
      rw [Valuation.map_sub_swap]
      exact (hw (b + 1) j).2

theorem iterate_backward_seq_eq {α : Type} (f : α → α) (z : ℤ → α) (h : ∀ b, f (z (b + 1)) = z b)
    (b : ℤ) (k : ℕ) : f^[k] (z (b + k)) = z b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show b + ((k + 1 : ℕ) : ℤ) = (b + k) + 1 by push_cast; ring, h, ih]

theorem exists_period_of_finite_range {α : Type} (f : α → α) (z : ℤ → α) (T : Set α) (hT : T.Finite) (hz : ∀ b, z b ∈ T)
    (h : ∀ b, f (z (b + 1)) = z b) : ∃ π : ℕ, 0 < π ∧ ∀ b, z (b + π) = z b := by
  classical
  set n := hT.toFinset.card with hn
  refine ⟨n.factorial, Nat.factorial_pos _, fun b => ?_⟩
  have key : ∀ i j : ℕ, i < j → j ≤ n →
      z (b + n.factorial + i) = z (b + n.factorial + j) → z (b + n.factorial) = z b := by
    intro i j hij hjn he
    set y := z (b + n.factorial + i) with hy
    have hp : f^[j - i] y = y := by
      have h1 := iterate_backward_seq_eq f z h (b + n.factorial + i) (j - i)
      rw [show b + (n.factorial : ℤ) + i + ((j - i : ℕ) : ℤ) = b + n.factorial + j by
        push_cast [hij.le]; ring, ← he] at h1
      exact h1
    have hper : Function.IsPeriodicPt f (j - i) y := hp
    have hdvd : j - i ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have hfix : f^[n.factorial] y = y := by
      rw [hm]; exact (hper.mul_const m).eq
    have e1 := iterate_backward_seq_eq f z h (b + n.factorial) i
    have e2 := iterate_backward_seq_eq f z h b (i + n.factorial)
    rw [show b + ((i + n.factorial : ℕ) : ℤ) = b + n.factorial + i by push_cast; ring,
      Function.iterate_add_apply, ← hy, hfix] at e2
    rw [← e1, ← e2]
  have hmaps : ∀ j ∈ Finset.range (n + 1), z (b + n.factorial + j) ∈ hT.toFinset :=
    fun j _ => by simpa using hz _
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp [hn]) hmaps
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt (by omega) heq
  · exact key j i hlt (by omega) heq.symm

end
end BoundContext
