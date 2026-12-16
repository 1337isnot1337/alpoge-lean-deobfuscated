/- Reading edition
Characterizes powers of a linear span as values of homogeneous polynomials, bounds
dimensions of homogeneous independent families, and relates generation, defect ideal
inclusion, and growth rates of coordinate tuples.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
import P.AdditionalResults.E.EffectiveAlgebraBoundsViaAckermann
set_option autoImplicit false

namespace ValuationHeights3.HeightGapAssembly
open MvPolynomial IntermediateField BoundContext BoundContext.Generation2 ArithmeticBackground DerivationHeights DerivationHeights.MinpolyAux SupplementaryConsequences Pointwise
open Fintype (card)
attribute [local irreducible] SupplementaryConsequences.slotDegree
section
variable {k L ι ι' : Type} [Field k] [Field L] [Algebra k L] {x : ι → L}

theorem mem_span_pow_iff_homogeneous {n : ℕ} {a : L} :
    a ∈ Submodule.span k (Set.range x) ^ n ↔ ∃ P : MvPolynomial ι k, P.IsHomogeneous n ∧ aeval x P = a := by
  have : Submodule.span k (Set.range x) = (homogeneousSubmodule ι k 1).map (aeval x : MvPolynomial ι k →ₐ[k] L).toLinearMap := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← Set.range_comp]
    congr 2
    ext i
    simp
  rw [this, ← Submodule.map_pow, homogeneousSubmodule_one_pow]
  rfl
theorem card_le_pow_two_of_fixed_squares [Fintype ι] [Fintype ι'] {n : ℕ} {A : ι' → MvPolynomial ι k} (h : ∀ j, (A j).IsHomogeneous n)
    (li : LinearIndependent k fun j => aeval x (A j)) : card ι' ≤ card ι ^ n := by
  classical
  refine (linearIndependent_le_span_aux' _ li ((Finset.univ.image x ^ n : Finset L) : Set L) ?_).trans ?_
  · rintro _ ⟨j, rfl⟩
    rw [Finset.coe_pow, ← Submodule.span_pow, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact mem_span_pow_iff_homogeneous.2 ⟨_, h j, rfl⟩
  · exact (Fintype.card_of_finset' _ fun _ => Iff.rfl).trans_le (Finset.card_pow_le.trans (Nat.pow_le_pow_left Finset.card_image_le n))
theorem top_iff_adjoin_eq_top : Top k x ↔ adjoin k (Set.range x) = ⊤ := by
  refine ⟨fun h => top_le_iff.1 fun b _ => ?_, fun h b => ?_⟩
  · obtain ⟨G, H, -, e⟩ := h b
    exact (mem_adjoin_range_iff k x b).2 ⟨G, H, e⟩
  · obtain ⟨G, H, e⟩ := (mem_adjoin_range_iff k x b).1 (h.ge mem_top)
    by_cases h0 : aeval x H = 0
    · exact ⟨0, 1, by simp, by simp [e, h0]⟩
    · exact ⟨G, H, h0, e⟩
theorem hundred_le_lam (U : Submodule k L) (φ : L →ₗ[k] L) (δ : ℕ) : ∃ V ≤ U, V.map φ ≤ V ^ δ ∧ ∀ W ≤ U, W.map φ ≤ W ^ δ → W ≤ V :=
  ⟨sSup {W | W ≤ U ∧ W.map φ ≤ W ^ δ}, sSup_le fun _ h => h.1, Submodule.map_le_iff_le_comap.2 (sSup_le fun _ h =>
    Submodule.map_le_iff_le_comap.1 (h.2.trans (pow_le_pow_left' (le_sSup h) δ))), fun _ a b => le_sSup ⟨a, b⟩⟩
theorem exists_basis_repr_mem {Y : Set (ι → k)} (V : Submodule k L) [Module.Finite k V] (hWitness : ∀ p ∈ Y, ∀ b ∈ V, ∃ c, (b, c) ∈ consistentBlockSum x p)
    (hd : ∀ b ∈ V, b ≠ 0 → ∃ p ∈ Y, ∀ c, (b, c) ∈ consistentBlockSum x p → c ≠ 0) : ∃ (n : ℕ) (w : Module.Basis (Fin n) k V) (p : Fin n → ι → k),
    ∀ i, p i ∈ Y ∧ ∀ b : V, ((b : L), w.repr b i) ∈ consistentBlockSum x (p i) := by
  let S : Set (V →ₗ[k] k) := {f | ∃ p ∈ Y, ∀ b : V, ((b : L), f b) ∈ consistentBlockSum x p}
  have h1 : Submodule.span k S = ⊤ := Submodule.span_eq_top_of_ne_zero fun b hb => by
    let β := Module.finBasis k V
    obtain ⟨p, hp, a2⟩ := hd b b.2 fun e => hb (Subtype.ext e)
    choose z a1 using fun j => hWitness p hp _ (β j).2
    have a3 : ∀ b : V, ((b : L), β.constr k z b) ∈ consistentBlockSum x p := fun b => by
      have : (⊤ : Submodule k V) ≤ (Subalgebra.toSubmodule (consistentBlockSum x p)).comap (V.subtype.prod (β.constr k z)) := by
        rw [← β.span_eq, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        show ((β j : L), β.constr k z (β j)) ∈ consistentBlockSum x p
        rw [β.constr_basis]; exact a1 j
      exact this (Submodule.mem_top (x := b))
    exact ⟨β.constr k z, ⟨p, hp, a3⟩, a2 _ (a3 b)⟩
  obtain ⟨f, a1, a2, a3⟩ := Submodule.exists_fun_fin_finrank_span_eq k S
  choose p hp hp' using a1
  let β := Module.Basis.mk a3 (a2.trans h1).ge
  refine ⟨_, β.dualBasis.map (Module.evalEquiv k V).symm, p, fun i => ⟨hp i, fun b => ?_⟩⟩
  convert hp' i b using 2
  simp [β]
theorem growthRate_le_of_ideal_le [Fintype ι] {L' : Type} [Field L'] [Algebra k L'] {z : ι → L'} (h : defectIdeal k x ≤ defectIdeal k z) : SupplementaryConditions.K.growthRate k z ≤ SupplementaryConditions.K.growthRate k x := by
  obtain ⟨I, -, a, b⟩ := SupplementaryConditions.K.exists_pair_det_eq_vanishingProduct (k := k) z (J := ∅) algebraicIndependent_empty_type
  have := SupplementaryConditions.K.algebraicIndependent_of_ideal_le h (fun i : I => X i.1) (by simpa using a)
  exact (SupplementaryConditions.K.growthRate_le b).trans ((SupplementaryConditions.K.growthRate_le_card _).trans ((SupplementaryConditions.K.algebraicIndependent_iff2.1 this).trans (SupplementaryConditions.K.growthRate_le fun i => SupplementaryConditions.K.isAlgebraic_aeval _ _)))

variable [Fintype ι] [IsAlgClosed k] [CharZero k] (h : Top k x) (hh : Hom (defectIdeal k x)) {l : ι} (hl : x l ≠ 0)
include h hh hl
theorem hom_defectIdeal_of_mem_graded {r : ℕ} {w : ι' → L} (hw : ∀ j, w j ∈ B k x (r + 1)) : Hom (defectIdeal k w) := fun P hP j => aeval_homogeneous_component_eq_zero (fun c hc => by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
  replace hc : c ≠ 0 := fun h => hc (by simp [h])
  obtain ⟨s, hs⟩ := h.scale_transfer_props hh hc
  rw [map_pow, ← funext fun j => h.scaling_eq_pow_mul_of_mem_bounded hh hl s ((map_ne_zero _).2 hc) hs (hw j), ← comp_aeval_apply,
    show aeval w P = 0 from hP, map_zero]) j
theorem frobeniusRootMatrix {δ : ℕ} (φ : L →ₐ[k] L) (τ : k →+* k) (ψ : L →+* L) (first_index_card_le_two_pow_T : ∀ c, ψ (algebraMap k L c) = algebraMap k L (τ c))
    (first_construction_cost_le_size : ∀ i, ψ (x i) = x i) (p1 : ∀ i, φ (x i) ∈ B k x δ) (p2 : ∀ i, x i ^ δ ∈ B k (fun j => φ (x j)) 1)
    (c2 : ∀ i j, ψ (φ (x i)) * φ (x j) = ψ (φ (x j)) * φ (x i)) : ∃ u : k, ∀ b ∈ B k x 1, φ (ψ b) = u • ψ (φ b) := by
  have hx : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  have c1 := (map_ne_zero φ).2 hl
  have c0 := (map_ne_zero ψ).2 c1
  have hCommute : ∀ a ∈ adjoin k (embed2 x), ψ (φ a) = φ (ψ a) := eq_on_approxClosure (ψ.comp φ.toRingHom) (φ.toRingHom.comp ψ)
    (fun c => by show ψ (φ _) = φ (ψ _); rw [φ.commutes, first_index_card_le_two_pow_T, φ.commutes]) fun i i' => by
      show ψ (φ _) = φ (ψ _)
      by_cases h0 : x i' = 0
      · simp [h0]
      have c1 := (map_ne_zero φ).2 h0
      rw [map_div₀, map_div₀, map_div₀, first_construction_cost_le_size, first_construction_cost_le_size, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1]
      exact (c2 i i').trans (mul_comm _ _)
  have hRatioIntegral : IsIntegral (⊥ : Subalgebra k L) (φ (x l) / ψ (φ (x l))) := integral_of_mem_all_valuation_rings _ fun O hO _ => by
    obtain ⟨m, m0, m1⟩ := exists_ne_zero_attaining_max_valuation O (a := fun j => ψ (φ (x j))) (Function.ne_iff.2 ⟨l, c0⟩)
    obtain ⟨i, hi⟩ := exists_valuation_le_pow hx (p1 m) O hO
    have := map_mem_bounded_of_ringHom ψ (fun c => ⟨_, first_index_card_le_two_pow_T c⟩) (Function.ne_iff.2 ⟨l, c1⟩) (p2 i) O hO
    rw [map_pow ψ, first_construction_cost_le_size, pow_one, m1] at this
    rw [(div_eq_div_iff c0 m0).2 ((mul_comm _ _).trans ((c2 m l).trans (mul_comm _ _))), ← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hi.trans this) zero_le
  obtain ⟨u, hu⟩ := minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k
    (minpoly.irreducible (isIntegral_trans (R := k) _ hRatioIntegral)))
  refine ⟨u, fun b hb => ?_⟩
  have := hCommute _ (h.div_mem_ratio_adjoin hh hl hb (span_range_le_degree_one (Submodule.subset_span ⟨l, rfl⟩)))
  rw [map_div₀, map_div₀, map_div₀, map_div₀, first_construction_cost_le_size, div_eq_div_iff c0 c1] at this
  rw [Algebra.smul_def, hu, div_mul_eq_mul_div, eq_div_iff c0, ← this, mul_comm]
end

theorem iff_forall_automorphism_fixed {a : Qbar} : (∃ q : ℚ, a = q) ↔ ∀ τ : Qbar ≃+* Qbar, τ.toRingHom a = a := by
  refine ⟨fun ⟨q, e⟩ τ => by rw [e, map_ratCast], fun h => ?_⟩
  obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) a).2 fun t => h t.toRingEquiv
  exact ⟨q, e.symm.trans (eq_ratCast _ q)⟩
theorem scale2 {x c y : ℕ} (h : c ≤ Q.T 20 y) (h' : y ≤ 3 * x) : x ^ c ≤ T 6 x := boostedConfig 6 0 ((Le.pairSub (self_le_T _ _)).pow (.of_le2 h
  ((((Le.mul Le.discriminant_estimates_le_bound (Le.pairSub (self_le_T _ _))).of_le2 h').add Le.discriminant_estimates_le_bound).pow ((Le.mul (a := 1024) (b := 1024) Le.discriminant_estimates_le_bound Le.discriminant_estimates_le_bound).of_le2 (by norm_num)))))
theorem exists_bounded_spanning_subfamily {L ι κ : Type} [Field L] [Algebra Qbar L] [Fintype ι] [Fintype κ] {x : ι → L} {S : Set (MvPolynomial ι Qbar)} {R : ℕ}
    (two : 2 ≤ R) (d : SupplementaryConditions.K.filtrationScore S R) (t : SupplementaryConditions.K.Top S x) {A : κ → MvPolynomial ι Qbar} (hA : ∀ j, (A j).totalDegree ≤ R) (l : card ι ≤ R) (l' : card κ ≤ R) :
    ∃ I : Finset κ, ModPReduction Qbar (T 6 R) (fun i : I => aeval x (A i)) fun j => aeval x (A j) := by
  obtain ⟨I, -, a, b⟩ := SupplementaryConditions.K.exists_pair_det_eq_vanishingProduct (k := Qbar) (fun j => aeval x (A j)) (J := ∅) algebraicIndependent_empty_type
  have n : card I ≤ R := (Fintype.card_subtype_le _).trans l'
  refine ⟨I, a, boostedConfig 1 0 ((Le.pairSub (le_tower3 0)).add (Le.pairSub (le_tower3 0))), fun j => ?_⟩
  obtain ⟨c, c1, g⟩ := SupplementaryConditions.K.FirstAuxIndex.algebraicDependence_T_bound ι (Option I)
  have e : (fun o : Option I => aeval x (o.elim (A j) fun i => A i)) = fun o => o.elim (aeval x (A j)) fun i => aeval x (A i) :=
    funext fun o => by cases o <;> rfl
  obtain ⟨χ, x1, hChiDeg, hChiEval⟩ := g R S L x (fun o => o.elim (A j) fun i => A i) two d t (fun o => by cases o <;> exact hA _) fun i =>
    (AlgebraicIndependent.option_iff.1 (e ▸ i)).2 (b j)
  exact ⟨χ, x1, hChiDeg.trans (scale2 c1 (by rw [Fintype.card_option]; omega)), e ▸ hChiEval⟩

variable {M κ δ k G : ℕ} {D : depth4 M κ δ} (ok : D.withinBounds k G)
include ok
theorem den {H : FinSuccPolynomial M Qbar} {e : ℕ} (h : H.IsHomogeneous e) (l : e ≤ G) (z : ∀ p ∈ D.P G, aeval p H = 0) : H ∈ D.I := by_contra fun n =>
  let ⟨p, a, b⟩ := ok.dense H ⟨n, e, l, h⟩; b (z p a)
theorem map_automorphism_mem_ideal (l : k ≤ G) (τ : Qbar ≃+* Qbar) {P : FinSuccPolynomial M Qbar} (hP : P ∈ D.I) : MvPolynomial.map τ.toRingHom P ∈ D.I := by
  haveI := D.prime
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := Qbar) D.I, mem_vanishingIdeal_iff]
  intro v hWitness
  have s := map_aeval_of_commutes2 τ.toRingHom τ.toRingHom (fun _ => rfl) (x := fun i => τ.symm (v i)) (y := v) fun i => τ.apply_symm_apply _
  rw [← s, map_eq_zero]
  refine ok.cut _ (fun H m d => (map_eq_zero τ.toRingHom).1 ((s H).trans (hWitness _ ?_))) hP
  rw [← sum_homogeneousComponent H, map_sum]
  refine sum_mem fun j hj => den ok ((homogeneousComponent_isHomogeneous j H).map _)
    ((Nat.le_of_lt_succ (Finset.mem_range.1 hj)).trans (d.trans l)) fun p hp => ?_
  rw [← map_aeval_of_commutes2 τ.toRingHom τ.toRingHom (fun _ => rfl) fun i => iff_forall_automorphism_fixed.1 (hp.2.2.1 i) τ, map_eq_zero]
  exact hp.2.1 (D.hom H m j)
theorem top {L : Type} [Field L] [Algebra Qbar L] {x : Fin (M + 1) → L} (e : defectIdeal Qbar x = D.I) :
    SupplementaryConditions.K.Top {P ∈ D.I | P.totalDegree ≤ k} x := ⟨fun _ m => e.ge m.1, fun _ _ _ _ z o _ => growthRate_le_of_ideal_le (e.le.trans fun P m => by
  haveI : (defectIdeal Qbar z).IsPrime := RingHom.ker_isPrime _
  rw [← IsPrime.vanishingIdeal_zeroLocus (K := Qbar) (defectIdeal Qbar z), mem_vanishingIdeal_iff]
  exact fun v hWitness => ok.cut v (fun H a b => hWitness H (o H ⟨a, b⟩)) m)⟩
end ValuationHeights3.HeightGapAssembly
