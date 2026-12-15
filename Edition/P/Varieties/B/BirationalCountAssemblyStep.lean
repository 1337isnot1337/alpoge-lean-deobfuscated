/- Reading edition
Combines birational finiteness, automorphism bounds, field-extension counts, and family
counts by fields to prove finiteness of ideals up to birational equivalence over the base
field.
-/

import P.Varieties.F.FinitenessReductionRoadmap
import P.Varieties.N.NaturalPowerBoundArithmetic
import P.Varieties.A.AssemblingExplicitBounds
set_option autoImplicit false

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2 ProjectiveVarieties2.B ProjectiveVarieties2.BirationalCase2 ProjectiveVarieties2.C ProjectiveVarieties2.C.RatioFieldDescent
open IntermediateField hiding map

namespace ProjectiveVarieties2.L

theorem base_field_finiteness_of_counts : CoreFoundations → birationalClassesFinite → automorphismCountBound2 → boundedFieldExtensionCount → FamilyCountByFields → BoundedComponentCount := by
  intro o ⟨c₂, p₂, h₂⟩ ⟨c₃, p₃, h₃⟩ ⟨c₄, p₄, h₄⟩ hComp
  have ad := fun f g a b => ((o.addClosure f g).2 a b).1
  have hAdd := fun f g a b => ((o.addClosure f g).2 a b).2.1
  refine ⟨fun σ => c₂ σ + (c₄ (c₃ σ) + (2 * c₃ σ + 1) + c₃ σ * c₃ σ + 1) + 1, ad _ _ (ad _ _ p₂ (ad _ _ (ad _ _ (ad _ _
    (p₄.comp p₃) (ad _ _ (hAdd _ _ (.const 2) p₃) (.const 1))) (hAdd _ _ p₃ p₃)) (.const 1))) (.const 1), ?_⟩
  intro σ N n d K _ _ S hσ
  beta_reduce
  obtain ⟨commonDen, hDenSpec, hDenBound⟩ := prod_absNorm_mul_discr_le_exp S
  have r2 : 2 ≤ 2 * finrank ℚ K := Nat.le_mul_of_pos_right 2 finrank_pos
  obtain ⟨T, t1, t2⟩ := h₂ σ N n d K S hσ
  refine (count2 (s := Birational2 K) (Real.exp_pos (((2 * finrank ℚ K) ^ c₄ (c₃ σ) * (2 * c₃ σ + 1) + c₃ σ * c₃ σ : ℕ) *
    EffectiveCase2.discriminantBound5 S)).le t2 fun J hJMem => ?_).imp fun U u =>
      ⟨u.1.trans ((mul_le_mul_of_nonneg_right t1 (Real.exp_pos _).le).trans ?_), u.2⟩
  swap
  · rw [← Real.exp_add, ← add_mul]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hDenSpec))
    exact_mod_cast GrowthBounds6.ad r2 le_rfl (GrowthBounds6.ad r2 (GrowthBounds6.segmentProfile le_rfl (GrowthBounds6.le_pow_self4 r2 _)) (GrowthBounds6.le_pow_self4 r2 _))
  by_cases ex : ∃ I, Birational2 (AlgebraicClosure K) I J
  swap
  · exact ⟨∅, by simpa using (Real.exp_pos _).le, fun I _ b => (ex ⟨I, b⟩).elim⟩
  obtain ⟨-, R, _, _, -, z, -, hz⟩ := ex
  letI := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq fun _ => rfl
  have a1 := h₃ σ N n d K S hσ J R z hJMem hz
  have : Finite (R ≃ₐ[AlgebraicClosure K] R) := ENat.card_lt_top.1 (a1.trans_lt (ENat.coe_lt_top _))
  have a2 : Nat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c₃ σ := by rw [ENat.card_eq_coe_natCard] at a1; exact_mod_cast a1
  have m0 := Nat.mul_pos (Nat.card_pos (α := R ≃ₐ[AlgebraicClosure K] R)) commonDen
  obtain ⟨𝓛, l1, hLBound⟩ := h₄ (c₃ σ) K (AlgebraicClosure K) _ m0
  have hMapIdeal : ∀ {I : Ideal (Poly2 N K)} {x : Fin N → R} {W : IntermediateField K R}, IsHomogeneousGenericPoint (I.map (map (algebraMap K (AlgebraicClosure K)))) x →
      W = adjoin K {w | ∃ i j, w = x i / x j} → ∃ y : Fin N → W, IsHomogeneousGenericPoint (I.map (map (algebraMap K K))) y :=
    fun h w => dropUnit h (o.field N K _ _).1 (fun f m q c => Homogenize3.aeval_smul_of_isHomogeneous22 q c _) w
  obtain ⟨U, u1, hUSpec⟩ := exists_finset_representatives_of_encard_le (p := fun (I : Ideal (Poly2 N K)) (W : IntermediateField K R) => IsAdmissibleVariety n d S I ∧ ∃ x : Fin N → R,
      IsHomogeneousGenericPoint (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ W = adjoin K {w | ∃ i j, w = x i / x j})
    (hComp K (AlgebraicClosure K) R _ _ (c₃ σ) 𝓛 hLBound a1
      (fun W ⟨I, _, x, h, w⟩ => ⟨(hMapIdeal h w).elim fun y q => Homogenize3.fg_of_adjoin_ratios q.2, fun a q => by
          obtain ⟨b, r⟩ := interp h (q.algHom W.val) (C.CliffordSums.rescaleUnit (w.le a.2))
          exact mem_bot.2 ⟨b, Subtype.ext r⟩, top_unique (h.2.ge.trans (adjoin.mono _ _ _ fun r m => w.ge (subset_adjoin _ _ m)))⟩)
      fun W ⟨I, g, x, h, w⟩ W' ⟨I', g', x', h', w'⟩ O τ α β q i c a b => o.secondExport N n d K _ R S I I' x x' O τ α β g g' h h' (by
          have r := (O.valuation_le_one_iff _).2 (q _ rfl)
          rw [map_inv₀, map_natCast, map_inv₀] at r
          exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O _)) ((inv_le_one₀ (O.valuation.pos_iff.2 (Nat.cast_ne_zero.2 m0.ne'))).1 r)) i c
        fun i j => ⟨a _ (w.ge (subset_adjoin _ _ ⟨i, j, rfl⟩)), b _ (w'.ge (subset_adjoin _ _ ⟨i, j, rfl⟩))⟩)
  refine ⟨U, discriminant_estimates_le_bound (abs_nonneg _) hDenSpec hDenBound a2 l1 u1, fun I g ⟨R', _, _, x, x', h, h'⟩ => ?_⟩
  obtain ⟨e⟩ := C.RatioFieldDescent.nonempty_algEquiv_of_isFunctionField2 h' hz
  obtain ⟨I', m, -, y, q, w⟩ := hUSpec I _ ⟨g, _, isFunctionField_map_algEquiv e h, rfl⟩
  obtain ⟨s, s1⟩ := hMapIdeal (isFunctionField_map_algEquiv e h) rfl
  obtain ⟨s', s2⟩ := hMapIdeal q w
  exact ⟨I', m, _, _, _, s, s', s1, s2⟩

end ProjectiveVarieties2.L
