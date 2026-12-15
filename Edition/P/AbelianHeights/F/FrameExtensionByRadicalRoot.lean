/- Reading edition
Shows that elements with valuation at most one whose Kähler differential lies in a fixed
integral submodule are closed under sums, products and powers. Uses this to extend a
valuation frame by a radical root.
-/

module
public import P.AbelianHeights.R.RadicalPlaceAndFrameStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.FrameLifting
open IntermediateField
open scoped NNReal

namespace FrameUpdateStatement

variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F]

theorem kaehler_D_pow (y : F) (n : ℕ) :
    KaehlerDifferential.D AlgebraicNumbers3 F (y ^ n) = ((n : F) * y ^ (n - 1)) • KaehlerDifferential.D AlgebraicNumbers3 F y := by
  rw [Derivation.leibniz_pow, mul_smul, Nat.cast_smul_eq_nsmul]

def Good (v : Valuation F ℝ≥0) (N : Submodule v.integer Ω[F⁄AlgebraicNumbers3]) (x : F) : Prop :=
  v x ≤ 1 ∧ KaehlerDifferential.D AlgebraicNumbers3 F x ∈ N

variable {v : Valuation F ℝ≥0} {N : Submodule v.integer Ω[F⁄AlgebraicNumbers3]}

theorem smul_mem_of_valuation_le_one2 {x : F} (hx : v x ≤ 1) {ω : Ω[F⁄AlgebraicNumbers3]} (hω : ω ∈ N) : x • ω ∈ N :=
  N.smul_mem (⟨x, (Valuation.mem_integer_iff v x).2 hx⟩ : v.integer) hω

theorem Good.add {x z : F} (hx : Good v N x) (hz : Good v N z) : Good v N (x + z) :=
  ⟨(v.map_add x z).trans (max_le hx.1 hz.1), by rw [map_add]; exact N.add_mem hx.2 hz.2⟩

theorem Good.mul {x z : F} (hx : Good v N x) (hz : Good v N z) : Good v N (x * z) :=
  ⟨by rw [map_mul]; exact mul_le_one' hx.1 hz.1,
    by rw [Derivation.leibniz]; exact N.add_mem (smul_mem_of_valuation_le_one2 hx.1 hz.2) (smul_mem_of_valuation_le_one2 hz.1 hx.2)⟩

theorem is_growth_function_const {c : AlgebraicNumbers3} (hc : v (algebraMap AlgebraicNumbers3 F c) ≤ 1) : Good v N (algebraMap AlgebraicNumbers3 F c) :=
  ⟨hc, by rw [Derivation.map_algebraMap]; exact N.zero_mem⟩

theorem Good.pow {x : F} (hx : Good v N x) (n : ℕ) : Good v N (x ^ n) := by
  induction n with
  | zero => simpa using is_growth_function_const (N := N) (c := 1) (by simp)
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem sum_mem4 {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ j ∈ s, Good v N (f j)) :
    Good v N (∑ j ∈ s, f j) :=
  Finset.sum_induction f (Good v N) (fun _ _ ha hb => ha.add hb)
    (by simpa using is_growth_function_const (N := N) (c := 0) (by simp)) h

end FrameUpdateStatement

open FrameUpdateStatement in
public theorem frame_extension_holds : FrameUpdateStatement := by
  intro E F _ _ _ _ _ _ v g p T i y β hDeriv hfin hT hy hβ heq hrep
  set embeddedT : Fin g → F := algebraMap E F ∘ T with hSizeNonneg2
  set T' : Fin g → F := Function.update embeddedT i y with hT'
  let N : Submodule v.integer Ω[F⁄AlgebraicNumbers3] := Submodule.span v.integer (Set.range fun k => KaehlerDifferential.D AlgebraicNumbers3 F (T' k))
  have hmem : ∀ k, v (T' k) ≤ 1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simpa [hT'] using hy
    · simpa [hT', Function.update_of_ne hk, hSizeNonneg2, Valuation.comap_apply] using hT.mem k
  have hGrowthT : ∀ k, Good v N (T' k) := fun k => ⟨hmem k, Submodule.subset_span ⟨k, rfl⟩⟩
  have hGrowthY : Good v N y := by simpa [hT'] using hGrowthT i
  have hGrowthTi : Good v N (embeddedT i) := by
    have : embeddedT i = algebraMap E F (T i) := rfl
    rw [this, ← heq]
    exact (hGrowthY.pow p).add (sum_mem4 _ _ fun j hj =>
      (is_growth_function_const (hβ j (Finset.mem_range.1 hj))).mul (hGrowthY.pow j))
  have hGrowthAll : ∀ k, Good v N (embeddedT k) := by
    intro k
    by_cases hk : k = i
    · subst hk; exact hGrowthTi
    · have := hGrowthT k
      rwa [hT', Function.update_of_ne hk] at this
  have hGrowthOfLe : ∀ a : E, v (algebraMap E F a) ≤ 1 → Good v N (algebraMap E F a) := by
    intro a ha
    obtain ⟨b, hb, hd⟩ := hT.span a (by simpa [Valuation.comap_apply] using ha)
    refine ⟨ha, ?_⟩
    have := congrArg (KaehlerDifferential.map AlgebraicNumbers3 AlgebraicNumbers3 E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [this]
    refine N.sum_mem fun k _ => ?_
    rw [← algebraMap_smul F (b k)]
    exact smul_mem_of_valuation_le_one2 (by simpa [Valuation.comap_apply] using hb k) (hGrowthAll k).2
  set h : F := (p : F) * y ^ (p - 1) + ∑ j ∈ Finset.range p, algebraMap AlgebraicNumbers3 F (β j) * ((j : F) * y ^ (j - 1))
  have hDiffRel : KaehlerDifferential.D AlgebraicNumbers3 F (embeddedT i) = h • KaehlerDifferential.D AlgebraicNumbers3 F y := by
    have : embeddedT i = algebraMap E F (T i) := rfl
    rw [this, ← heq, map_add, map_sum, kaehler_D_pow, add_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, kaehler_D_pow]
    simp only [mul_smul]
  have hAlgIndep5 : AlgebraicIndependent AlgebraicNumbers3 embeddedT :=
    hT.basis.1.map' (f := IsScalarTower.toAlgHom AlgebraicNumbers3 E F) (algebraMap E F).injective
  have hTranscBasis : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 embeddedT := by
    refine ⟨hAlgIndep5, ?_⟩
    have := hT.basis.2
    have : Module.Finite (adjoin AlgebraicNumbers3 (Set.range T)) F := Module.Finite.trans E F
    have e : (adjoin AlgebraicNumbers3 (Set.range T)).map (IsScalarTower.toAlgHom AlgebraicNumbers3 E F) = adjoin AlgebraicNumbers3 (Set.range embeddedT) := by
      rw [adjoin_map, hSizeNonneg2, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin AlgebraicNumbers3 (Set.range T)).equivMap
      (IsScalarTower.toAlgHom AlgebraicNumbers3 E F)).trans (equivOfEq e)).toRingEquiv (RingEquiv.refl F) (RingHom.ext fun _ => rfl)
  set d : Fin g → F := Function.update (fun _ => 1) i h
  have hrel : ∀ k, KaehlerDifferential.D AlgebraicNumbers3 F (embeddedT k) =
      ∑ j, Matrix.diagonal d k j • KaehlerDifferential.D AlgebraicNumbers3 F (T' j) := by
    intro k
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hk : k = i
    · subst hk; simp [d, hT', hDiffRel]
    · simp [d, hT', Function.update_of_ne hk]
  have hPartition := (hDeriv AlgebraicNumbers3 F g T').1 1 embeddedT (Matrix.diagonal d) hrel
  have hDetNeZero : tripleForm AlgebraicNumbers3 1 embeddedT ≠ 0 := (hDeriv AlgebraicNumbers3 F g embeddedT).2.1.1 hAlgIndep5
  have hne' : tripleForm AlgebraicNumbers3 1 T' ≠ 0 := by
    intro h0
    apply hDetNeZero
    rw [hPartition]
    simp only [tripleForm, one_smul] at h0 ⊢
    rw [h0, smul_zero]
  have hAlgIndep : AlgebraicIndependent AlgebraicNumbers3 T' := (hDeriv AlgebraicNumbers3 F g T').2.1.2 hne'
  refine ⟨((hDeriv AlgebraicNumbers3 F g embeddedT).2.2 hTranscBasis).2.1 T' hAlgIndep, hmem, fun f hf => ?_⟩
  obtain ⟨a, rfl, ha⟩ := hrep f hf
  have hIntegralSum : Good v N (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) :=
    sum_mem4 _ _ fun j _ => (hGrowthOfLe (a j) (ha j)).mul (hGrowthY.pow j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun v.integer).1 hIntegralSum.2
  exact ⟨fun k => (c k : F), fun k => (c k).2, hc.symm⟩

end ArithmeticCore.AbelianHeights2.Dual.FrameLifting
