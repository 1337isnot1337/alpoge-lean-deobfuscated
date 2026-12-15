/- Reading edition
Shows covering rings localize to constituent plane chart rings via inverting each chart
denominator, proves valuation-ring covering properties, and identifies projective
coordinate ratio subrings with the glued chart rings.
-/

import P.Arithmetic.H.HypothesisBundleChainSecondHalf
import P.Arithmetic.G.GeneratedSubringsAndResidueReduction

noncomputable section
namespace ArithmeticCore.Pipeline.AtlasSpace
open coordinateData.V Polynomial
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → Place2 K L} {d : Derivation K L L} {k : ℕ}
  {Δ : ChartFamily K L m} {R : Subring K}

theorem huNonzero (h : Δ.Good R Q d k) (b : Bool) : Δ.u b ≠ 0 := by
  obtain ⟨β, -, hβ⟩ := h.cover b
  obtain ⟨c, hc, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hβ ▸ one_ne_zero)
  exact fun e => (h.chart2 b c hc).2.2.2.2.1 (by rw [e, zero_div])

theorem div_mem_ring_of_weighted_span_bound {y : L} (hy : InSubringSpan R Δ.e y) (b : Bool) : y / Δ.u b ∈ Δ.ring R b := by
  obtain ⟨a, ha, rfl⟩ := hy
  rw [Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, mul_div_assoc]
  exact mul_mem (algebraMap_mem_gen (ha i)) (mem_gen_of_mem ⟨i, rfl⟩)

theorem ring_le_of_generators (h : Δ.Good R Q d k) (W : ValuationSubring L) (hW : ∀ a ∈ R, algebraMap K L a ∈ W) :
    ∃ b, Δ.ring R b ≤ W.toSubring := by
  have : ∃ b, Δ.φ b ∈ W := (W.mem_or_inv_mem Δ.f).elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  obtain ⟨b, hb⟩ := this
  refine ⟨b, gen_le_iff.2 ⟨hW, ?_⟩⟩
  rintro _ ⟨i, rfl⟩
  have le : gen R {Δ.φ b} ≤ W.toSubring := gen_le_iff.2 ⟨hW, Set.singleton_subset_iff.2 hb⟩
  have hi : IsIntegral W (Δ.e i / Δ.u b) :=
    (mem_integralClosureOfGenerator_iff.1 (h.integral b i)).map_of_comp_eq (Subring.inclusion le) (RingHom.id L) rfl
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact show Δ.e i / Δ.u b ∈ W from hw ▸ w.2

theorem val_mem_of_coeff_mem2 (c : GaussianRayAgreement K L m) {C : Subring L} {p : K[X][Y]} (hp : ∀ i j, algebraMap K L ((p.coeff i).coeff j) ∈ C)
    (h : c.φ ∈ C) (h' : c.z ∈ C) : c.val p ∈ C := by
  rw [GaussianRayAgreement.val, p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem h' _)
  rw [Algebra.smul_def]
  exact mul_mem (hp i j) (pow_mem h _)

theorem val_denominator_mem_ring (h : Δ.Good R Q d k) {b : Bool} {c : GaussianRayAgreement K L m} (hc : c ∈ Δ.toImportedCharts b) : c.val c.h ∈ Δ.ring R b := by
  obtain ⟨h1, h2, h3, -⟩ := h.chart2 b c hc
  exact val_mem_of_coeff_mem2 c (fun i j => algebraMap_mem_gen (h2.coeff i j).2) (h1 ▸ (h.mem b).2) h3

theorem closure_insert_inv_h_eq_chart_ring (h : Δ.Good R Q d k) {b : Bool} {c : GaussianRayAgreement K L m} (hc : c ∈ Δ.toImportedCharts b) :
    Subring.closure (insert (c.val c.h)⁻¹ (Δ.ring R b : Set L)) = c.ring R := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.chart2 b c hc
  apply le_antisymm
  · rw [Subring.closure_le, Set.insert_subset_iff]
    exact ⟨mem_gen_of_mem (by simp), gen_le_iff.2 ⟨fun a => algebraMap_mem_gen, Set.range_subset_iff.2 h4⟩⟩
  · refine gen_le_iff.2 ⟨fun a ha => Subring.subset_closure (.inr (algebraMap_mem_gen ha)), ?_⟩
    rintro _ (rfl | rfl | rfl)
    · exact Subring.subset_closure (.inr (h1 ▸ (h.mem b).2))
    · exact Subring.subset_closure (.inr h3)
    · exact Subring.subset_closure (.inl rfl)

theorem exists_imported_chart_ring_le (h : Δ.Good R Q d k) (W : ValuationSubring L) {b : Bool} (hW : Δ.ring R b ≤ W.toSubring) :
    ∃ c ∈ Δ.toImportedCharts b, c.ring R ≤ W.toSubring := by
  obtain ⟨β, hb, hβ⟩ := h.cover b
  have : ∃ c ∈ Δ.toImportedCharts b, 1 ≤ W.valuation (β c * c.val c.h) := by
    by_contra! H
    have := W.valuation.map_sum_lt one_ne_zero H
    simp [hβ] at this
  obtain ⟨c, hc, h1⟩ := this
  refine ⟨c, hc, ?_⟩
  rw [← closure_insert_inv_h_eq_chart_ring h hc, Subring.closure_le, Set.insert_subset_iff]
  refine ⟨(W.valuation_le_one_iff _).1 ?_, hW⟩
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ (h1.trans ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hb c)))

variable (A : FiniteChartCover Q d k)

def scaledAtlasGenerator (x : Fin A.n × Σ j, Fin (A.Δ j).n ⊕ Bool) : L :=
  if x.2.1 ∈ A.J then algebraMap K L (A.ρ x.1 * A.r x.2.1) * x.2.2.elim (A.Δ x.2.1).e (A.Δ x.2.1).u else 0

theorem coord_ne_zero5 {j : Fin A.n} (hj : j ∈ A.J) (b : Bool) : scaledAtlasGenerator A (j, ⟨j, .inr b⟩) ≠ 0 := by
  simp [scaledAtlasGenerator, hj, (A.ne j hj).1, (A.ne j hj).2, huNonzero (A.good j hj) b]

theorem ratio_subring_coord_eq_ring [CharZero K] {j : Fin A.n} (hj : j ∈ A.J) (b : Bool) :
    wittForm (scaledAtlasGenerator A) (j, ⟨j, .inr b⟩) = (A.Δ j).ring (wittForm A.ρ j) b := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have h1 := (map_ne_zero (algebraMap K L)).2 (A.ne j hj).1
  have h2 := (map_ne_zero (algebraMap K L)).2 (A.ne j hj).2
  have h3 := huNonzero (A.good j hj) b
  apply le_antisymm
  · rw [wittForm, Subring.closure_le]
    rintro _ (⟨q, rfl⟩ | ⟨⟨i, j', a⟩, rfl⟩)
    · rw [← map_ratCast (algebraMap K L)]
      exact algebraMap_mem_gen (Subring.subset_closure (.inl ⟨q, rfl⟩))
    by_cases hj' : j' ∈ A.J
    swap
    · simp [scaledAtlasGenerator, hj']
    obtain ⟨-, g1, g2⟩ := A.glue j hj j' hj'
    have g : InSubringSpan (wittForm A.ρ j) (A.Δ j).e ((A.r j' / A.r j) • a.elim (A.Δ j').e (A.Δ j').u) := by
      cases a
      · exact g1 _
      · exact g2 _
    have hi : A.ρ i / A.ρ j ∈ wittForm A.ρ j := Subring.subset_closure (.inr ⟨i, rfl⟩)
    have := mul_mem (algebraMap_mem_gen hi) (div_mem_ring_of_weighted_span_bound g b)
    convert SetLike.mem_coe.2 this using 1
    simp only [scaledAtlasGenerator, hj, hj', ite_true, map_mul, map_div₀, Algebra.smul_def, Sum.elim_inr]
    field_simp
  · refine gen_le_iff.2 ⟨?_, ?_⟩
    · change wittForm A.ρ j ≤ Subring.comap (algebraMap K L) (wittForm (scaledAtlasGenerator A) (j, ⟨j, .inr b⟩))
      rw [wittForm, Subring.closure_le]
      rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
      · exact Subring.subset_closure (.inl ⟨q, (map_ratCast _ _).symm⟩)
      · refine Subring.subset_closure (.inr ⟨(i, ⟨j, .inr b⟩), ?_⟩)
        simp only [scaledAtlasGenerator, hj, ite_true, map_mul, map_div₀, Sum.elim_inr]
        field_simp
    · rintro _ ⟨i, rfl⟩
      refine Subring.subset_closure (.inr ⟨(j, ⟨j, .inl i⟩), ?_⟩)
      simp only [scaledAtlasGenerator, hj, ite_true, map_mul, Sum.elim_inr, Sum.elim_inl]
      field_simp

end ArithmeticCore.Pipeline.AtlasSpace
