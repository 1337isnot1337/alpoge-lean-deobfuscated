/- Reading edition
Studies the residue field of a valuation restricted to a base field, proves surjectivity
of base reduction, and produces a Gauss-type transcendence basis of a subfield of given
transcendence degree.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.GaussExtension
open IsLocalRing
open scoped NNReal

section Units
variable {L : Type} [Field L] (w : Valuation L ℝ≥0)

theorem is_unit_iff_valuation_eq_one2 (a : w.valuationSubring) : IsUnit a ↔ w (a : L) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : w ((u : w.valuationSubring) : L) ≤ 1 := (u : w.valuationSubring).2
    have h2 : w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : L) ≤ 1 :=
      ((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring).2
    have h3 : w ((u : w.valuationSubring) : L) *
        w (((u⁻¹ : (w.valuationSubring)ˣ) : w.valuationSubring) : L) = 1 := by
      rw [← map_mul]
      have := congrArg (fun x : w.valuationSubring => (x : L)) u.mul_inv
      simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
      rw [this, map_one]
    refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
    have := lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2) hlt
    rw [h3] at this
    exact lt_irrefl _ this
  · intro h
    have ha : (a : L) ≠ 0 := fun h0 => by simp [h0] at h
    refine isUnit_iff_exists_inv.2 ⟨⟨(a : L)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · show w (a : L)⁻¹ ≤ 1
      rw [map_inv₀, h, inv_one]
    · simp [ha]

theorem residue_eq_zero_iff_valuation_lt_one7 (a : w.valuationSubring) :
    residue w.valuationSubring a = 0 ↔ w (a : L) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, is_unit_iff_valuation_eq_one2]
  exact ⟨fun h => lt_of_le_of_ne (show w (a : L) ≤ 1 from a.2) h, ne_of_lt⟩

theorem valuation_eq_one_of_residue_ne_zero2 (a : w.valuationSubring) (h : residue w.valuationSubring a ≠ 0) : w (a : L) = 1 :=
  le_antisymm a.2 (not_lt.1 fun hlt => h ((residue_eq_zero_iff_valuation_lt_one7 w a).2 hlt))

theorem exists_scalar_mul_normalized_polynomial {σ : Type} (P : MvPolynomial σ L) (hP : P ≠ 0) :
    ∃ (c : L) (Q : MvPolynomial σ w.valuationSubring), c ≠ 0 ∧
      P = MvPolynomial.C c * Q.map w.valuationSubring.subtype ∧ ∃ d, w (Q.coeff d : L) = 1 := by
  classical
  have hNonzero : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hP (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨d₀, h₀, hmax⟩ := P.support.exists_max_image (fun d => w (P.coeff d)) hNonzero
  set c := P.coeff d₀ with hcEq
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 h₀
  have hpos : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc0)
  have hle : ∀ d, w (P.coeff d) ≤ w c := fun d => by
    by_cases hd : P.coeff d = 0
    · simp [hd]
    · exact hmax d (MvPolynomial.mem_support_iff.2 hd)
  have hmem : MvPolynomial.C c⁻¹ * P ∈ Set.range (MvPolynomial.map w.valuationSubring.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨_, ?_⟩, rfl⟩
    show w ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    exact (inv_mul_le_one₀ hpos).2 (hle d)
  obtain ⟨Q, hQ⟩ := hmem
  refine ⟨c, Q, hc0, ?_, d₀, ?_⟩
  · rw [hQ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  · have := congrArg (fun p : MvPolynomial σ L => p.coeff d₀) hQ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← hcEq] at this
    change w (w.valuationSubring.subtype (Q.coeff d₀)) = 1
    rw [this, map_mul, map_inv₀, inv_mul_cancel₀ hpos.ne']

end Units

section Tower
variable {K N : Type} [Field K] [Field N] [Algebra K N] (v : Valuation N ℝ≥0)

def valuationSubringMap4 : (v.comap (algebraMap K N)).valuationSubring →+* v.valuationSubring :=
  ((algebraMap K N).comp (v.comap (algebraMap K N)).valuationSubring.subtype).codRestrict
    v.valuationSubring fun a => by
      show v (algebraMap K N (a : K)) ≤ 1
      exact a.2

instance : IsLocalHom (valuationSubringMap4 (K := K) v) := ⟨fun a ha => by
  rw [is_unit_iff_valuation_eq_one2] at ha ⊢
  exact ha⟩

def baseResidueField : Subfield (ResidueField v.valuationSubring) :=
  (ResidueField.map (valuationSubringMap4 (K := K) v)).fieldRange

theorem mem_base_residue_field_iff {y : ResidueField v.valuationSubring} :
    y ∈ baseResidueField (K := K) v ↔ ∃ a, residue _ (valuationSubringMap4 (K := K) v a) = y := by
  rw [baseResidueField, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective z
    exact ⟨c, (ResidueField.map_residue _ _).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨residue _ c, ResidueField.map_residue _ _⟩

def baseResidueMap : (v.comap (algebraMap K N)).valuationSubring →+* baseResidueField (K := K) v :=
  (ResidueField.map (valuationSubringMap4 (K := K) v)).rangeRestrictField.comp (residue _)

theorem coe_base_residue_map (a : (v.comap (algebraMap K N)).valuationSubring) :
    ((baseResidueMap (K := K) v a : baseResidueField (K := K) v) : ResidueField v.valuationSubring) =
      residue _ (valuationSubringMap4 (K := K) v a) :=
  ResidueField.map_residue _ _

theorem reduceToBaseResidue_surjective : Function.Surjective (baseResidueMap (K := K) v) := by
  rintro ⟨y, hy⟩
  obtain ⟨a, rfl⟩ := (mem_base_residue_field_iff v).1 hy
  exact ⟨a, Subtype.ext (coe_base_residue_map v a)⟩

theorem base_residue_map_eq_zero_iff (a : (v.comap (algebraMap K N)).valuationSubring) :
    baseResidueMap (K := K) v a = 0 ↔ v (algebraMap K N a) < 1 := by
  rw [← ZeroMemClass.coe_eq_zero, coe_base_residue_map, residue_eq_zero_iff_valuation_lt_one7]
  rfl

variable {σ : Type}

theorem coe_eval_subring_eq_aeval (y : σ → N) (hy : ∀ i, v (y i) ≤ 1)
    (Q : MvPolynomial σ (v.comap (algebraMap K N)).valuationSubring) :
    ((MvPolynomial.eval₂ (valuationSubringMap4 (K := K) v) (fun i => (⟨y i, hy i⟩ : v.valuationSubring)) Q :
      v.valuationSubring) : N) = MvPolynomial.aeval y (Q.map (v.comap (algebraMap K N)).valuationSubring.subtype) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype (valuationSubringMap4 (K := K) v) _ Q

theorem residue_eval_eq_eval_residue (y : σ → v.valuationSubring)
    (Q : MvPolynomial σ (v.comap (algebraMap K N)).valuationSubring) :
    residue _ (MvPolynomial.eval₂ (valuationSubringMap4 (K := K) v) y Q) =
      MvPolynomial.aeval (fun i => residue _ (y i)) (Q.map (baseResidueMap (K := K) v)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
  congr 1

theorem algebraic_independent_of_residue {ι : Type} (y : ι → N) (hy : ∀ i, v (y i) ≤ 1)
    (h : AlgebraicIndependent (baseResidueField (K := K) v) fun i => residue v.valuationSubring ⟨y i, hy i⟩) :
    AlgebraicIndependent K y := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hNonzero
  obtain ⟨c, Q, hc0, hPQ, d, hd⟩ := exists_scalar_mul_normalized_polynomial (v.comap (algebraMap K N)) P hNonzero
  have h0 : MvPolynomial.aeval y (Q.map (v.comap (algebraMap K N)).valuationSubring.subtype) = 0 := by
    rw [hPQ, map_mul, MvPolynomial.aeval_C] at hP
    exact (mul_eq_zero.1 hP).resolve_left ((map_ne_zero (algebraMap K N)).2 hc0)
  have h1 : MvPolynomial.aeval (fun i => residue v.valuationSubring ⟨y i, hy i⟩) (Q.map (baseResidueMap (K := K) v)) = 0 := by
    rw [← residue_eval_eq_eval_residue, residue_eq_zero_iff_valuation_lt_one7, coe_eval_subring_eq_aeval v y hy, h0, map_zero]
    exact zero_lt_one
  have h2 : baseResidueMap (K := K) v (Q.coeff d) = 0 := by
    simpa [MvPolynomial.coeff_map] using
      congrArg (fun p : MvPolynomial ι (baseResidueField (K := K) v) => p.coeff d) ((algebraicIndependent_iff.1 h) _ h1)
  rw [base_residue_map_eq_zero_iff] at h2
  exact (ne_of_lt h2) hd

theorem residue_algebraic_independent_of_gauss (T : σ → N) (hT : ∀ i, v (T i) ≤ 1)
    (hG : ∀ P : MvPolynomial σ K, v (MvPolynomial.aeval T P) = P.support.sup fun d => v (algebraMap K N (P.coeff d))) :
    AlgebraicIndependent (baseResidueField (K := K) v) fun i => residue v.valuationSubring ⟨T i, hT i⟩ := by
  classical
  rw [algebraicIndependent_iff]
  intro Q hQ
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ (reduceToBaseResidue_surjective v) Q
  by_contra hNonzero
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hNonzero
  rw [MvPolynomial.coeff_map, Ne, base_residue_map_eq_zero_iff, not_lt] at hd
  have h0 := (residue_eval_eq_eval_residue v (fun i => (⟨T i, hT i⟩ : v.valuationSubring)) P).trans hQ
  rw [residue_eq_zero_iff_valuation_lt_one7, coe_eval_subring_eq_aeval v T hT, hG] at h0
  have hle : v (algebraMap K N (P.coeff d : K)) ≤
      (P.map (v.comap (algebraMap K N)).valuationSubring.subtype).support.sup
        fun d => v (algebraMap K N ((P.map (v.comap (algebraMap K N)).valuationSubring.subtype).coeff d)) := by
    refine Finset.le_sup_of_le (b := d) ?_ (le_of_eq (by rw [MvPolynomial.coeff_map]; rfl))
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    intro h1
    have : v (algebraMap K N (P.coeff d : K)) = 0 := by
      rw [show ((P.coeff d : (v.comap (algebraMap K N)).valuationSubring) : K) =
        (v.comap (algebraMap K N)).valuationSubring.subtype (P.coeff d) from rfl, h1,
        map_zero, map_zero]
    rw [this] at hd
    exact absurd hd (by simp)
  exact lt_irrefl _ (lt_of_le_of_lt (hd.trans hle) h0)

theorem gauss_of_residue_algebraic_independent (y : σ → N) (hy : ∀ i, v (y i) ≤ 1)
    (h : AlgebraicIndependent (baseResidueField (K := K) v) fun i => residue v.valuationSubring ⟨y i, hy i⟩)
    (P : MvPolynomial σ K) :
    v (MvPolynomial.aeval y P) = P.support.sup fun d => v (algebraMap K N (P.coeff d)) := by
  classical
  by_cases hP : P = 0
  · simp [hP]
  set u := v.comap (algebraMap K N)
  obtain ⟨c, Q, hc0, hPQ, d, hd⟩ := exists_scalar_mul_normalized_polynomial u P hP
  have hValOne : v (MvPolynomial.aeval y (Q.map u.valuationSubring.subtype)) = 1 := by
    rw [← coe_eval_subring_eq_aeval v y hy]
    refine valuation_eq_one_of_residue_ne_zero2 v _ fun h0 => ?_
    rw [residue_eval_eq_eval_residue] at h0
    have h2 : baseResidueMap (K := K) v (Q.coeff d) = 0 := by
      simpa [MvPolynomial.coeff_map] using
        congrArg (fun p : MvPolynomial σ (baseResidueField (K := K) v) => p.coeff d) ((algebraicIndependent_iff.1 h) _ h0)
    rw [base_residue_map_eq_zero_iff] at h2
    exact (ne_of_lt h2) hd
  have hcoeff : ∀ d', v (algebraMap K N (P.coeff d')) = u c * u (Q.coeff d' : K) := fun d' => by
    rw [hPQ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, map_mul, map_mul]
    rfl
  conv_lhs => rw [hPQ, map_mul, MvPolynomial.aeval_C, map_mul, hValOne, mul_one]
  refine le_antisymm (Finset.le_sup_of_le (b := d) ?_ ?_) (Finset.sup_le fun d' _ => ?_)
  · rw [MvPolynomial.mem_support_iff]
    intro h0
    have := hcoeff d
    rw [hd, mul_one, h0, map_zero, map_zero] at this
    exact hc0 ((Valuation.zero_iff u).1 this.symm)
  · rw [hcoeff, hd, mul_one]
    rfl
  · rw [hcoeff]
    exact mul_le_of_le_one_right (by simp) (Q.coeff d').2

end Tower
section Count
variable {K F N : Type} [Field K] [Field F] [Field N] [Algebra K F] [Algebra F N] [Algebra K N]
  [IsScalarTower K F N] (v : Valuation N ℝ≥0)

theorem exists_gauss_basis_of_trdeg {J : Type} [Finite J] (T : J → N)
    (hG : ∀ P : MvPolynomial J K, v (MvPolynomial.aeval T P) = P.support.sup fun d => v (algebraMap K N (P.coeff d)))
    (hN : Algebra.trdeg K N ≤ Cardinal.mk J) {g : ℕ} (hF : Algebra.trdeg K F = g) :
    ∃ T' : Fin g → F, AlgebraicIndependent K T' ∧ ∀ P : MvPolynomial (Fin g) K,
      v (algebraMap F N (MvPolynomial.aeval T' P)) = P.support.sup fun d => v (algebraMap K N (P.coeff d)) := by
  classical
  have hTLeOne : ∀ j, v (T j) ≤ 1 := fun j => by
    have h := hG (MvPolynomial.X j)
    rw [MvPolynomial.aeval_X] at h
    rw [h]
    refine Finset.sup_le fun d _ => ?_
    rw [MvPolynomial.coeff_X]
    split_ifs <;> simp
  have hRankLe : baseResidueField (K := K) v ≤ baseResidueField (K := F) v := by
    intro z hz
    obtain ⟨a, rfl⟩ := (mem_base_residue_field_iff v).1 hz
    refine (mem_base_residue_field_iff v).2 ⟨⟨algebraMap K F a, ?_⟩, ?_⟩
    · show v (algebraMap F N (algebraMap K F a)) ≤ 1
      rw [← IsScalarTower.algebraMap_apply]
      exact a.2
    · congr 1
      exact Subtype.ext (IsScalarTower.algebraMap_apply K F N a).symm
  set k := baseResidueField (K := K) v
  set R := baseResidueField (K := F) v
  let _ : Algebra k R := (Subfield.inclusion hRankLe).toAlgebra
  have _ : IsScalarTower k R (ResidueField v.valuationSubring) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hκ : Cardinal.mk J ≤ Algebra.trdeg k (ResidueField v.valuationSubring) :=
    (residue_algebraic_independent_of_gauss v T hTLeOne hG).cardinalMk_le_trdeg
  have hTrdegLe : Algebra.trdeg R (ResidueField v.valuationSubring) ≤ Algebra.trdeg F N := by
    obtain ⟨S, hS⟩ := exists_isTranscendenceBasis R (ResidueField v.valuationSubring)
    rw [← hS.cardinalMk_eq_trdeg]
    choose a ha using fun z : S => residue_surjective (z : ResidueField v.valuationSubring)
    have hind := algebraic_independent_of_residue (K := F) v (fun z => ((a z : v.valuationSubring) : N))
      (fun z => (a z).2) (by convert hS.1 using 1; funext z; exact ha z)
    exact hind.cardinalMk_le_trdeg
  have hTrdegK := trdeg_add_eq k R (A := ResidueField v.valuationSubring)
  have hTrdegF := trdeg_add_eq K F (A := N)
  have hg : (g : Cardinal) ≤ Algebra.trdeg k R := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (Cardinal.lt_aleph0_of_finite J)
    obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 (hlt.trans (Cardinal.natCast_lt_aleph0 (n := g)))
    have hfin : Algebra.trdeg F N < Cardinal.aleph0 :=
      lt_of_le_of_lt (le_add_self.trans (hTrdegF.le.trans (hN.trans hn.le))) (Cardinal.natCast_lt_aleph0 (n := n))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
    obtain ⟨m', hm'⟩ := Cardinal.lt_aleph0.1 (hTrdegLe.trans_lt hfin)
    rw [hF, hm] at hTrdegF
    rw [hm, hm'] at hTrdegLe
    rw [hm', ha] at hTrdegK
    rw [ha] at hlt
    rw [hn] at hN hκ
    rw [← hTrdegF] at hN
    rw [← hTrdegK] at hκ
    norm_cast at hN hTrdegLe hκ hlt
    omega
  obtain ⟨S', hS'⟩ := exists_isTranscendenceBasis k R
  rw [← hS'.cardinalMk_eq_trdeg, ← Cardinal.mk_fin, Cardinal.le_def] at hg
  obtain ⟨f⟩ := hg
  have hz : AlgebraicIndependent k fun i => ((f i : S') : R) := hS'.1.comp f f.injective
  choose a ha using fun i => (mem_base_residue_field_iff (K := F) v).1 (f i : S').1.2
  set T' : Fin g → F := fun i => ((a i : (v.comap (algebraMap F N)).valuationSubring) : F)
  have hTPrimeLe : ∀ i, v (algebraMap F N (T' i)) ≤ 1 := fun i => (a i).2
  have hres : AlgebraicIndependent k fun i => residue v.valuationSubring ⟨algebraMap F N (T' i), hTPrimeLe i⟩ := by
    have := hz.map' (f := IsScalarTower.toAlgHom k R (ResidueField v.valuationSubring)) Subtype.val_injective
    convert this using 1
    funext i
    exact ha i
  have hValEval : ∀ P : MvPolynomial (Fin g) K, v (algebraMap F N (MvPolynomial.aeval T' P)) =
      P.support.sup fun d => v (algebraMap K N (P.coeff d)) := fun P => by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    exact gauss_of_residue_algebraic_independent v _ hTPrimeLe hres P
  refine ⟨T', ?_, hValEval⟩
  rw [algebraicIndependent_iff]
  intro P hP
  have h0 := hValEval P
  rw [hP, map_zero, map_zero] at h0
  by_contra hNonzero
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hNonzero
  have hle := Finset.le_sup (f := fun d => v (algebraMap K N (P.coeff d))) (MvPolynomial.mem_support_iff.2 hd)
  rw [← h0] at hle
  exact hd ((map_eq_zero_iff _ (algebraMap K N).injective).1 ((Valuation.zero_iff _).1 (le_antisymm hle zero_le)))

end Count

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.GaussExtension
