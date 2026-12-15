/- Reading edition
Shows that ratios of homogeneous forms at a projective point lie in every valuation ring
containing the base, hence are constants when the base is algebraically closed.
-/

import P.Varieties.V.ValuationModelsOfProjectiveForms

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.LocalReduction3
open MvPolynomial IsLocalRing
variable {N : ℕ} {L : Type} [Field L]

theorem eval_smul_of_isHomogeneous20 {K : Type} [CommRing K] (φ : L →+* K) (t : K) (x : Fin N → K) {g : Poly2 N L} {d : ℕ} (h : g.IsHomogeneous d) : eval₂ φ (t • x) g = t ^ d * eval₂ φ x g := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h (mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem exists_genericPoint_of_isPrime (P : Ideal (Poly2 N L)) [P.IsPrime] : ∃ (K : Type) (_ : Field K) (_ : Algebra L K) (ξ : Fin N → K), ∀ f, aeval ξ f = 0 ↔ f ∈ P := by
  let φ := (IsScalarTower.toAlgHom L _ (FractionRing (Poly2 N L ⧸ P))).comp (Ideal.Quotient.mkₐ L P)
  refine ⟨FractionRing (Poly2 N L ⧸ P), inferInstance, inferInstance, φ ∘ X, fun A => ?_⟩
  rw [← aeval_unique φ, ← Ideal.Quotient.eq_zero_iff_mem]
  exact map_eq_zero_iff _ (IsFractionRing.injective (Poly2 N L ⧸ P) (FractionRing (Poly2 N L ⧸ P)))

theorem mem_of_homogeneous_ratio_of_no_common_zero {K ι : Type} [Field K] (φ : L →+* K) {ξ : Fin N → K} (hXiNe3 : ξ ≠ 0) (S : Set (Poly2 N L)) {d r : ℕ} (hS : ∀ g ∈ S, g.IsHomogeneous d ∧ eval₂ φ ξ g = 0)
    {u v : ι → Poly2 N L} (hom : ∀ i, (u i).IsHomogeneous r ∧ (v i).IsHomogeneous r) {c : K} (hc : ∀ i, eval₂ φ ξ (u i) = c * eval₂ φ ξ (v i))
    (nz : ∀ (F : Type) [Field F] (χ : L →+* F) (x : Fin N → F), x ≠ 0 → (∀ g ∈ S, eval₂ χ x g = 0) → ∃ i, eval₂ χ x (v i) ≠ 0) (O : ValuationSubring K) (hO : ∀ a, φ a ∈ O) : c ∈ O := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hXiNe3
  have : Nonempty (Fin N) := ⟨j⟩
  obtain ⟨l, hl⟩ := Finite.exists_max fun i => O.valuation (ξ i)
  have hXiNeZero : ξ l ≠ 0 := fun q => hj (by simpa [q] using hl j)
  let y : Fin N → O := fun i => ⟨(ξ l)⁻¹ * ξ i, (O.valuation_le_one_iff _).1 (by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hl i) zero_le')⟩
  let χ : L →+* O := φ.codRestrict O hO
  have key : ∀ g, ((eval₂ χ y g : O) : K) = eval₂ φ ((ξ l)⁻¹ • ξ) g := fun g => eval₂_comp_left O.subtype χ y g
  obtain ⟨i, hi⟩ := nz _ ((residue O).comp χ) (residue O ∘ y) (Function.ne_iff.2 ⟨l, by
    rw [Function.comp_apply, show y l = 1 from Subtype.ext (inv_mul_cancel₀ hXiNeZero), map_one]
    exact one_ne_zero⟩) fun g hg => by
      rw [← eval₂_comp_left, show eval₂ χ y g = 0 from Subtype.ext (by rw [key, eval_smul_of_isHomogeneous20 φ _ _ (hS g hg).1, (hS g hg).2, mul_zero]; rfl), map_zero]
  rw [← eval₂_comp_left, residue_ne_zero_iff_isUnit] at hi
  obtain ⟨w, hw⟩ := hi.exists_right_inv
  have e : ((eval₂ χ y (u i) : O) : K) = c * (eval₂ χ y (v i) : O) := by rw [key, key, eval_smul_of_isHomogeneous20 φ _ _ (hom i).1, eval_smul_of_isHomogeneous20 φ _ _ (hom i).2, hc, mul_left_comm]
  have f : ((eval₂ χ y (v i) : O) : K) * w = 1 := congrArg Subtype.val hw
  rw [← mul_one c, ← f, ← mul_assoc, ← e]
  exact O.mul_mem _ _ (Subtype.mem _) w.2

theorem exists_algebraMap_eq_of_forall_mem {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] {c : K} (h : ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O) → c ∈ O) : ∃ a, algebraMap k K a = c := by
  have i : IsIntegral k c := by
    by_contra n
    have : IsIntegrallyClosedIn (integralClosure k K).toSubring K := inferInstanceAs (IsIntegrallyClosedIn (integralClosure k K) K)
    obtain ⟨O, le, o⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure k K).toSubring) n
    exact o (h O fun a => le ((integralClosure k K).algebraMap_mem a))
  exact minpoly.mem_range_of_degree_eq_one k c (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible i))

theorem holds_of_laws (specializeParams4 : SaturationLaws) (fb : FieldExtensionLaws) : RatioConstantCriterion := by
  intro N n d a b L ι _ _ I u v r m hom rel nz
  let k := AlgebraicClosure L
  obtain ⟨P, pr, hP, lin⟩ := m.integral k (algebraMap L k)
  obtain ⟨K, _, _, ξ, hξ⟩ := exists_genericPoint_of_isPrime P
  have hISaturated : I = hom_isSaturated (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
  have hSatEq : hom_isSaturated I = I := (congrArg hom_isSaturated hISaturated).trans ((specializeParams4 N L _).2.1.trans hISaturated.symm)
  have hPMap : P = I.map (map (algebraMap L k)) := (Ideal.ext hP).trans ((fb N L k I).2.1.trans (congrArg _ hSatEq))
  have ev : ∀ f, eval₂ ((algebraMap k K).comp (algebraMap L k)) ξ f = aeval ξ (map (algebraMap L k) f) := fun f => (eval₂_map _ _ _ f).symm
  have z : ∀ f ∈ I, eval₂ ((algebraMap k K).comp (algebraMap L k)) ξ f = 0 := fun f hf => (ev f).trans ((hξ _).2 (hPMap ▸ Ideal.mem_map_of_mem _ hf))
  have hXiNe3 : ξ ≠ 0 := fun q => pr.ne_top ((Ideal.eq_top_iff_one P).2 ((hP 1).2 fun l =>
    absurd (lin _ ((hξ (X l)).1 (by rw [aeval_X, q]; rfl)) (isHomogeneous_X _ l)) (X_ne_zero l)))
  obtain ⟨j, hj⟩ := nz K _ ξ ⟨hXiNe3, z⟩
  have hc : ∀ i, eval₂ ((algebraMap k K).comp (algebraMap L k)) ξ (u i) = _ / _ * eval₂ ((algebraMap k K).comp (algebraMap L k)) ξ (v i) := fun i => by
    have := z _ (rel i j)
    rw [eval₂_sub, eval₂_mul, eval₂_mul, sub_eq_zero, ← eq_div_iff hj, mul_div_right_comm] at this
    exact this
  obtain ⟨c, e⟩ := exists_algebraMap_eq_of_forall_mem (k := k) fun O hO => mem_of_homogeneous_ratio_of_no_common_zero _ hXiNe3 {g | g ∈ I ∧ g.IsHomogeneous d} (fun g hg => ⟨hg.2, z g hg.1⟩) hom hc (fun F _ χ x x0 hx => nz F χ x (by
    rw [hISaturated]
    exact ((specializeParams4 N L _).2.2.2.1 F χ x).1.2 ⟨x0, fun f hf => (Ideal.span_le (I := RingHom.ker (eval₂Hom χ x))).2 hx hf⟩)) O fun _ => hO _
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one L (one_ne_zero (α := k))
  obtain ⟨g, g1, g2⟩ := (fb N L k I).2.2 (Fin 2) ι (fun i => ![u i, -v i]) (fun s => C (![1, c] s)) π fun i => by
    rw [← hPMap, ← hξ, Fin.sum_univ_two, map_add, map_mul, map_mul, ← ev, ← ev, aeval_C, aeval_C]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, eval₂_neg, e, hc i]
    ring
  have eg : ∀ s, g s = C (π (![1, c] s)) := fun s => MvPolynomial.ext _ _ fun α => by
    rw [g1, coeff_C, coeff_C]
    split_ifs
    exacts [rfl, map_zero π]
  refine ⟨π c, fun i => ?_⟩
  have := g2 i
  simp only [Fin.sum_univ_two, eg, Matrix.cons_val_zero, Matrix.cons_val_one, hπ, map_one, mul_one] at this
  rwa [neg_mul, mul_comm, ← sub_eq_add_neg] at this
end ProjectiveVarieties2.LocalReduction3
