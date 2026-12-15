/- Reading edition
Relates polynomial evaluation to reduction mod p and shows residues of constants are
algebraic over 𝔽ₚ, combining these to prove that a residue map with p-independent
coordinates has kernel exactly the reduction ideal.
-/

import Mathlib
import P.PureShimura.V.ValuedFieldChartsAndDerivationBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModPFrobenius
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds

theorem ringHom_mvAeval {σ X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : σ → X)
    (P : MvPolynomial σ ℤ) : g (MvPolynomial.aeval x P) = MvPolynomial.aeval (g ∘ x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem ringHom_aeval3 {X Y : Type} [CommRing X] [CommRing Y] (g : X →+* Y) (x : X)
    (P : Polynomial ℤ) : g (Polynomial.aeval x P) = Polynomial.aeval (g x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
    Subsingleton.elim (g.comp (algebraMap ℤ X)) (algebraMap ℤ Y)]

theorem mvAeval_map_zmod {σ B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : σ → B)
    (P : MvPolynomial σ ℤ) :
    MvPolynomial.aeval v (MvPolynomial.map (Int.castRingHom (ZMod p)) P) = MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem aeval_map_zmod {B : Type} [CommRing B] (p : ℕ) [Algebra (ZMod p) B] (v : B)
    (P : Polynomial ℤ) :
    Polynomial.aeval v (Polynomial.map (Int.castRingHom (ZMod p)) P) = Polynomial.aeval v P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
    Subsingleton.elim ((algebraMap (ZMod p) B).comp (Int.castRingHom (ZMod p))) (algebraMap ℤ B)]

theorem isAlgebraic_of_coeff_not_dvd {B : Type} [CommRing B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B] (c : B)
    (P : Polynomial ℤ) (hP : Polynomial.aeval c P = 0) (hc : ∃ n, ¬ (p : ℤ) ∣ P.coeff n) :
    IsAlgebraic (ZMod p) c := by
  refine ⟨P.map (Int.castRingHom (ZMod p)), ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hc
    intro h0
    apply hn
    have h1 := congrArg (fun q => Polynomial.coeff q n) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  · rw [aeval_map_zmod]; exact hP

theorem exists_coeff_not_dvd_of_primitive (p : ℕ) [Fact p.Prime] (P : Polynomial ℤ) (hP : P.IsPrimitive) :
    ∃ n, ¬ (p : ℤ) ∣ P.coeff n := by
  by_contra imported_bound_spec
  push Not at imported_bound_spec
  have hd : Polynomial.C (p : ℤ) ∣ P := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 imported_bound_spec
  have hu := hP _ hd
  have h2 := Int.isUnit_iff.1 hu
  have h3 := (Fact.out : p.Prime).two_le
  omega

theorem map_closure_mem_subring {R B : Type} [CommRing R] [CommRing B] (G : Set R) (f : Subring.closure G →+* B)
    (ShiftedBaseIndex : Subring B) (h : ∀ g (hg : g ∈ G), f ⟨g, Subring.subset_closure hg⟩ ∈ ShiftedBaseIndex)
    (a : Subring.closure G) : f a ∈ ShiftedBaseIndex := by
  have hle : Subring.closure G ≤ (ShiftedBaseIndex.comap f).map (Subring.closure G).subtype := by
    rw [Subring.closure_le]
    intro g hg
    exact ⟨⟨g, Subring.subset_closure hg⟩, h g hg, rfl⟩
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]; exact ha'

theorem eq_zero_of_kernel_independent {B : Type} [CommRing B] [IsDomain B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]
    {L : Type} [Field L] (χ : B →+* L) {N : ℕ} (x y : Fin N → B)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range x)) B)
    (hind : ∀ Q : MvPolynomial (Fin N) (ZMod p), χ (MvPolynomial.aeval y Q) = 0 → Q = 0)
    (b : B) (hb : χ b = 0) : b = 0 := by
  have := halg
  by_contra hNonzero
  have hAlgIndep : AlgebraicIndependent (ZMod p) y := by
    show Function.Injective (MvPolynomial.aeval (R := ZMod p) y)
    refine (injective_iff_map_eq_zero (MvPolynomial.aeval (R := ZMod p) y).toRingHom).2 ?_
    intro Q hQ
    exact hind Q (by rw [show MvPolynomial.aeval y Q = 0 from hQ, map_zero])
  have hTrdeg : Algebra.trdeg (ZMod p) B ≤ Cardinal.mk (Fin N) :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk (ZMod p) (Set.range x)).trans Cardinal.mk_range_le
  have hB := hAlgIndep.isTranscendenceBasis_of_trdeg_le_of_finite hTrdeg
  have := hB.isAlgebraic
  have hAlgebraic : IsAlgebraic (Algebra.adjoin (ZMod p) (Set.range y)) b :=
    Algebra.IsAlgebraic.isAlgebraic b
  obtain ⟨r, hr0, t, ht⟩ := hAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hNonzero)
  have hr : (r : B) ∈ (MvPolynomial.aeval (R := ZMod p) y).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact r.2
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hr
  have hχ : χ (MvPolynomial.aeval y Q) = 0 := by
    have e : MvPolynomial.aeval y Q = b * t := by rw [hQ]; exact ht
    rw [e, map_mul, hb, zero_mul]
  have hInd2 := hind Q hχ
  apply hr0
  apply Subtype.ext
  simp [← hQ, hInd2]

theorem isAlgebraic_int_algebraic (b : AlgNumbers) : IsAlgebraic ℤ b := by
  have h : IsAlgebraic ℚ b := Algebra.IsAlgebraic.isAlgebraic b
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgNumbers).2 h

section expTower
variable {T : AuxiliaryBounds} (m : T.termModel) (V : ValuationSubring ℂ)

theorem natCast_mem_ideal (p : ℕ) (hp : V.valuation (p : ℂ) < 1) : (p : m.A V ⊤) ∈ m.toFamily2 V ⊤ := by
  apply Ideal.subset_span
  refine ⟨(p : AlgNumbers), ?_, ?_⟩
  · simpa using hp
  · simp

theorem constant_isAlgebraic_mod_p (K' : IntermediateField ℚ ℂ) (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) (m.A V ⊤ ⧸ m.toFamily2 V ⊤)] (u : T.R) (hu : u ∈ T.constantLift V K') (huMem13 : u ∈ m.A V ⊤) :
    IsAlgebraic (ZMod p) (Ideal.Quotient.mk (m.toFamily2 V ⊤) ⟨u, huMem13⟩) := by
  obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hu
  obtain ⟨P, hP0, hPb⟩ := isAlgebraic_int_algebraic b
  have hPrimPart : Polynomial.aeval b P.primPart = 0 := Polynomial.aeval_primPart_eq_zero hP0 hPb
  refine isAlgebraic_of_coeff_not_dvd p _ P.primPart ?_ (exists_coeff_not_dvd_of_primitive p _ (Polynomial.isPrimitive_primPart P))
  have e2 : Polynomial.aeval (⟨algebraMap AlgNumbers T.R b, huMem13⟩ : m.A V ⊤) P.primPart = 0 := by
    apply Subtype.ext
    calc ((Polynomial.aeval (⟨algebraMap AlgNumbers T.R b, huMem13⟩ : m.A V ⊤) P.primPart : m.A V ⊤) : T.R)
        = (m.A V ⊤).subtype (Polynomial.aeval (⟨algebraMap AlgNumbers T.R b, huMem13⟩ : m.A V ⊤) P.primPart) := rfl
      _ = Polynomial.aeval (algebraMap AlgNumbers T.R b) P.primPart :=
          ringHom_aeval3 (m.A V ⊤).subtype (⟨algebraMap AlgNumbers T.R b, huMem13⟩ : m.A V ⊤) P.primPart
      _ = algebraMap AlgNumbers T.R (Polynomial.aeval b P.primPart) := (ringHom_aeval3 (algebraMap AlgNumbers T.R) b P.primPart).symm
      _ = ((0 : m.A V ⊤) : T.R) := by simp [hPrimPart]
  rw [← ringHom_aeval3 (Ideal.Quotient.mk (m.toFamily2 V ⊤)) _ P.primPart, e2, map_zero]

theorem residue_kernel_eq_ideal : PrimeToPTorsionGeneration := by
  intro T m V p hG L _ χ y I hy hYSpec hind a ha
  obtain ⟨hp, K, π, s, -, hSpec⟩ := hG
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : (m.toFamily2 V ⊤).IsPrime := hSpec.paired_common_condition_proof
  have hp0 : ((p : ℕ) : m.A V ⊤ ⧸ m.toFamily2 V ⊤) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (m.toFamily2 V ⊤))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (natCast_mem_ideal m V p hSpec.exists_poly_derivation_extends.1)
  haveI : CharP (m.A V ⊤ ⧸ m.toFamily2 V ⊤) p := by
    exact (CharP.charP_iff_prime_eq_zero hp).2 hp0
  letI : Algebra (ZMod p) (m.A V ⊤ ⧸ m.toFamily2 V ⊤) := ZMod.algebra _ p
  let q := Ideal.Quotient.mk (m.toFamily2 V ⊤)
  let chiLift : m.A V ⊤ ⧸ m.toFamily2 V ⊤ →+* L := Ideal.Quotient.lift (m.toFamily2 V ⊤) χ hYSpec
  let x : Fin (T.n + 1) → T.R := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  let A₀ : Subring T.R := Subring.closure ((T.constantLift V K : Set T.R) ∪ Set.range x)
  have hint : ∀ i, IsIntegral A₀ (m.z i) := hSpec.noether_normalization2.2.1
  have hZMem : ∀ i, m.z i ∈ m.A V ⊤ := fun i => Subring.subset_closure (Or.inr ⟨i, rfl⟩)
  have hxA : ∀ j, x j ∈ m.A V ⊤ := by
    intro j
    simp only [x, Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact sum_mem (fun i _ => mul_mem (intCast_mem _ _) (hZMem i))
  have hcst : ∀ u, u ∈ T.constantLift V K → u ∈ m.A V ⊤ := by
    intro u hu
    apply Subring.subset_closure
    left
    obtain ⟨b, hb, rfl⟩ := Subring.mem_map.1 hu
    refine Subring.mem_map.2 ⟨b, ?_, rfl⟩
    simp only [Subring.mem_comap, Subring.mem_inf] at hb ⊢
    exact ⟨hb.1, by simp⟩
  have hSubringLe : A₀ ≤ m.A V ⊤ := by
    refine Subring.closure_le.2 ?_
    rintro u (hu | ⟨j, rfl⟩)
    · exact hcst u hu
    · exact hxA j
  let yb2 : Fin (T.n + 1) → m.A V ⊤ ⧸ m.toFamily2 V ⊤ := fun j => q ⟨x j, hxA j⟩
  let S₀ := Algebra.adjoin (ZMod p) (Set.range yb2)
  let C := Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.toFamily2 V ⊤)
  have hImageMem13 : ∀ K' u (hu : u ∈ T.constantLift V K') (huMem13 : u ∈ m.A V ⊤), q ⟨u, huMem13⟩ ∈ C := by
    intro K' u hu huMem13
    show IsAlgebraic S₀ _
    exact (constant_isAlgebraic_mod_p m V K' p u hu huMem13).extendScalars (algebraMap (ZMod p) S₀).injective
  have hInclusionMem : ∀ a₀ : A₀, q (Subring.inclusion hSubringLe a₀) ∈ C := by
    intro a₀
    refine map_closure_mem_subring _ (q.comp (Subring.inclusion hSubringLe)) C.toSubring ?_ a₀
    rintro g (hg | ⟨j, rfl⟩)
    · exact hImageMem13 K g hg (hSubringLe (Subring.subset_closure (Or.inl hg)))
    · show IsAlgebraic S₀ _
      exact isAlgebraic_algebraMap (⟨yb2 j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S₀)
  have hzC : ∀ i, q ⟨m.z i, hZMem i⟩ ∈ C := by
    intro i
    let ψ : A₀ →+* C := (q.comp (Subring.inclusion hSubringLe)).codRestrict C hInclusionMem
    obtain ⟨f, hfm, hf⟩ := hint i
    have hI : IsIntegral C (q ⟨m.z i, hZMem i⟩) := by
      refine ⟨f.map ψ, hfm.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap C (m.A V ⊤ ⧸ m.toFamily2 V ⊤)).comp ψ = q.comp (Subring.inclusion hSubringLe) := by
        rfl
      rw [e1, ← Polynomial.hom_eval₂]
      have e2 : f.eval₂ (Subring.inclusion hSubringLe) ⟨m.z i, hZMem i⟩ = 0 := by
        apply Subtype.ext
        have h3 := Polynomial.hom_eval₂ f (Subring.inclusion hSubringLe) (m.A V ⊤).subtype ⟨m.z i, hZMem i⟩
        rw [show (m.A V ⊤).subtype.comp (Subring.inclusion hSubringLe) = algebraMap A₀ T.R from
          RingHom.ext fun _ => rfl] at h3
        exact h3.trans hf
      rw [e2, map_zero]
    haveI : Algebra.IsAlgebraic S₀ C :=
      inferInstanceAs (Algebra.IsAlgebraic S₀ (Subalgebra.algebraicClosure S₀ (m.A V ⊤ ⧸ m.toFamily2 V ⊤)))
    show IsAlgebraic S₀ _
    exact hI.trans_isAlgebraic S₀
  have hAlgebraic2 : Algebra.IsAlgebraic S₀ (m.A V ⊤ ⧸ m.toFamily2 V ⊤) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective b
    refine map_closure_mem_subring ((T.constantLift V ⊤ : Set T.R) ∪ Set.range m.z) q C.toSubring ?_ a'
    rintro g (hg | ⟨i, rfl⟩)
    · exact hImageMem13 ⊤ g hg (Subring.subset_closure (Or.inl hg))
    · exact hzC i
  haveI := hAlgebraic2
  let yb : Fin (T.n + 1) → m.A V ⊤ ⧸ m.toFamily2 V ⊤ := fun b => q (y b)
  have hInj : ∀ Q : MvPolynomial (Fin (T.n + 1)) (ZMod p),
      chiLift (MvPolynomial.aeval yb Q) = 0 → Q = 0 := by
    intro Q hQ
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective Q
    have e : chiLift (MvPolynomial.aeval yb (MvPolynomial.map (Int.castRingHom (ZMod p)) P)) =
        χ (MvPolynomial.aeval y P) := by
      rw [mvAeval_map_zmod p yb P]
      exact (congrArg chiLift (ringHom_mvAeval q y P)).symm
    have hQ' : χ (MvPolynomial.aeval y P) = 0 := e.symm.trans hQ
    have hInd := hind P hQ'
    ext μ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hInd μ)
  have h0 := eq_zero_of_kernel_independent p chiLift yb2 yb hAlgebraic2 hInj (q a) ha
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end expTower

end PureShimura2.ModPFrobenius
