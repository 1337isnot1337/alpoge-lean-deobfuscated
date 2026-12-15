/- Reading edition
Shows coefficient forms commute with base change and that energies along finitely
generated subalgebras give valuation bounds on derivative determinants, then combines
chart estimates into the core statement.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Hypersurfaces.E.EnergyBoundsAndCoreAssembly

noncomputable section

open MvPolynomial SmoothHypersurfaces2
open SmoothHypersurfaces2.EnergyValuationBounds (DominatedValuationProperty map_det_of_matrix chart2 exists_gl_of_entries_and_inv_mem)

namespace ProjectiveVarieties2
namespace EnergyValuationBounds
variable {k E : Type} [Field k] [Algebra k ℂ] [Field E] [Algebra k E] {s N n d p : ℕ}

theorem map_representative (tb : SlicePolynomialLaws) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : MultiForm s N A) :
    quarterMin f (components3 d F) = components3 d (map f F) := by
  obtain ⟨⟨e, -, he⟩, -⟩ := tb s N d
  exact _root_.funext fun β => MvPolynomial.ext _ _ fun α => (coeff_map _ _ _).trans (by rw [he, he, coeff_map])

theorem exists_minor_valuation_bound (specializeParams4 : ActionLaws) (ib : EnergyCoefficientMinorBound) {a₀ b₀ : ℕ} {c : ℝ} {θ : MultiplicationOperatorModel N (multiDegreeIndex s N d)}
    (hParams21 : CurvedFormMetric n d a₀ b₀ c θ) (e : InvariantCertificate s N (N - (n + 1)) d) (l : Fin e.t) (A : Subalgebra k E) [Algebra.FiniteType k A]
    (δ : Fin p → Derivation k E E) (δ' : Fin p → Derivation k A A) (hδ : ∀ i (a : A), (δ' i a : E) = δ i a) (G : MultiForm s N A)
    (hG : IsMultihomogeneous d G) (hNormalForm2 : IsSmoothCanonical n d a₀ b₀ (components3 d G)) (G₀ : MultiForm s N E) (e0 : map (A.val : A →+* E) G = G₀)
    (h0 : coeffEval G₀ (e.φ l) ≠ 0) :
    DominatedValuationProperty A (derivativeGramDet d θ δ' G) fun O w m => (∀ α, G₀.coeff α ∈ O) → O.valuation (coeffEval G₀ (e.φ l)) = 1 →
      ∃ α : Fin p → CoordIndex s N →₀ ℕ, O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (G₀.coeff (α b))).det ^ m := by
  classical
  obtain ⟨a, a', B, hB⟩ := ib s N n d a₀ b₀ p c θ e hParams21
  replace hB := fun φ R => hB k A δ' G φ l R hG hNormalForm2
  replace hG : G.support ⊆ multiDegreeSupport s N d := hG
  generalize multiDegreeSupport s N d = S at hB hG
  have hWitness : coeffEval G₀ (e.φ l) = (coeffEval G (e.φ l) : A) := e0 ▸ ((specializeParams4 s N A G).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _
  have hc : ∀ α, G₀.coeff α = (G.coeff α : A) := fun α => e0 ▸ coeff_map _ _ _
  obtain ⟨u, u0, u1⟩ : ∃ u : Option S → A, u none = 1 ∧ ∀ α, u (some α) = G.coeff α :=
    ⟨fun o => o.elim 1 fun α => G.coeff α, rfl, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin p → S) → A, ∀ α, μ α = (Matrix.of fun i j => δ' i (G.coeff (α j).1)).det :=
    ⟨_, fun _ => rfl⟩
  refine ⟨Option S × (Fin p → S), inferInstance, fun x => u x.1 ^ a * μ x.2, coeffEval G (e.φ l) ^ a',
    ⟨pow_ne_zero _ fun h => h0 (by rw [hWitness, h]; rfl), max B 0, fun φ => ?_⟩, ?_⟩
  · obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => ‖φ (u o)‖) Finset.univ_nonempty
    have h1 := hB φ ‖φ (u o)‖ (by simpa [u0] using ho none (Finset.mem_univ _)) (fun α => by
      by_cases h : α ∈ S
      · have := ho (some ⟨α, h⟩) (Finset.mem_univ _)
        rw [u1] at this
        exact this
      · rw [notMem_support_iff.1 fun h' => h (hG h'), map_zero, norm_zero]
        exact norm_nonneg _)
    rw [mul_assoc] at h1
    refine h1.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun o => ∑ α, ‖φ (u o ^ a * μ α)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ o))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hμ, map_mul, map_pow, norm_mul, norm_pow]
    ring
  · rintro O w m ⟨o, α⟩ h hO h1
    refine ⟨fun b => α b, ?_⟩
    have e1 : (μ α : E) = (Matrix.of fun b a => δ a (G₀.coeff (α b))).det := by
      rw [hμ, ← Matrix.det_transpose (Matrix.of fun b a => δ a (G₀.coeff (α b)))]
      refine (map_det_of_matrix (A.val : A →+* E) _).trans (congrArg Matrix.det ?_)
      ext i j
      exact (hδ _ _).trans (congrArg (δ i) (hc _).symm)
    have e2 : O.valuation (u o : E) ≤ 1 := (O.valuation_le_one_iff _).2 (by
      cases o with
      | none => rw [u0]; exact O.one_mem
      | some β => rw [u1, ← hc]; exact hO _)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow] at h
    rw [← hWitness, h1, one_pow, one_pow, mul_one, e1] at h
    exact h.trans (pow_le_pow_left' (mul_le_of_le_one_left' (pow_le_one' e2 a)) m)

end EnergyValuationBounds

theorem core_of_energy_and_chart_bounds : FormLaws → EliminationExists → SmoothHypersurfaces2.DerivationCriteria → SmoothHypersurfaces2.ExistsDerivationStableFiniteModel → EnergyConditionOfTransversality → EnergySubstitutionInvariance → EnergyCoefficientMinorBound → ChartEnergyDeterminantBound →
    SmoothHypersurfaces2.FiniteLogDerivationChartCover → SimultaneousValuationBound → Core := by
  intro hSlopeInput expTwoPiI hBoundedData st polyOfCoeffs pi ib finalCost ignoreExtra swapLabel s N n d a₀ b₀ c θ 𝒞 hParams21 p k E J _ _ _ _ _ τ δ F h hp fg tb hδ hP inj
  classical
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have specializeParams4 := hSlopeInput.linearSubst4
  obtain ⟨e⟩ := expTwoPiI s N (N - (n + 1)) d
  obtain ⟨hF, hNormalForm2, -⟩ := 𝒞.basic E F hP
  obtain ⟨costBound, f₇, h₇⟩ := finalCost s N n d a₀ b₀ p c θ k E F hParams21 hNormalForm2
  obtain ⟨embedding, hEmbInj, h₈⟩ := 𝒞.inj p k E F δ hP fun v Y hWitness => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    funext b
    have := ap (τ b)
    rw [inj _ Y hWitness] at this
    simpa [hδ] using this.symm
  obtain ⟨bound9, hBound9_2, h₉⟩ := hSlopeInput.hLocalModel N n d a₀ b₀ E _ _ hNormalForm2
  choose T f hT' using fun j => hSlopeInput.hLocalModel N n d a₀ b₀ E _ _ (𝒞.basic E _ (𝒞.move E F (h j) hP)).2.1
  obtain ⟨q, A', ε, D, z, lc, hExtraSpec⟩ := ignoreExtra k E p τ costBound fg tb f₇
  have ex : ∀ (D : Derivation k E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((hBoundedData k E).2.2 E).2 p τ δ tb hδ D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun ν => (lc ν).1.1
  obtain ⟨A, hSubalgSpec, fr, hT, δ', hDerivRestrict⟩ := st k E (Fin p) ((⋃ ν, (g ν : Set E)) ∪ (Set.range fun ν => (ε ν)⁻¹) ∪
    (Set.range fun x : Fin q × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪ Set.range τ ∪ F.coeffs ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ embedding ∪ bound9 ∪ ⋃ j, T j) δ fg
    ((((((((((Set.finite_iUnion fun ν => (g ν).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union F.coeffs.finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      hEmbInj).union hBound9_2).union (Set.finite_iUnion f))
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, hAdSumZero⟩, hZilberPink⟩, hAllStatements⟩, hBothFinite⟩, hIntegrality⟩, t8⟩, t9⟩, t10⟩ := hT
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hSubalgSpec
  obtain ⟨F', hFMapEq⟩ := (mem_range_map_iff_coeffs_subset (f := (A.val : A →+* E)) (x := F)).2 fun x hx => ⟨⟨x, hAllStatements hx⟩, rfl⟩
  have hF' : IsMultihomogeneous d F' := fun α hα => hF (by
    rwa [← hFMapEq, support_map_of_injective F' (f := (A.val : A →+* E)) Subtype.val_injective])
  have hBoundedRep : IsSmoothCanonical n d a₀ b₀ (components3 d F') := h₉ A (A.val : A →+* E) _ Subtype.val_injective (fun x hx => ⟨⟨x, t9 hx⟩, rfl⟩)
    ((EnergyValuationBounds.map_representative hSlopeInput.components3 _ _).trans (congrArg _ hFMapEq))
  choose h' hEq8 using fun j => exists_gl_of_entries_and_inv_mem A (h j) (fun a b => hBothFinite (j, a, b)) fun a b => hIntegrality (j, a, b)
  have key : ∀ j : Fin q ⊕ {x : J × Fin e.t // coeffEval (linearSubst4 (h x.1).val F) (e.φ x.2) ≠ 0}, DominatedValuationProperty A (derivativeGramDet d θ δ' F') (j.elim
      (fun ν O w m => (∀ a ∈ A' ν, a ∈ O) → O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1 →
        O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (z ν b) / z ν b).det ^ m)
      fun x O w m => (∀ α, (linearSubst4 (h x.1.1).val F).coeff α ∈ O) → O.valuation (coeffEval (linearSubst4 (h x.1.1).val F) (e.φ x.1.2)) = 1 →
        ∃ α : Fin p → CoordIndex s N →₀ ℕ, O.valuation w ≤
          O.valuation (Matrix.of fun b a => δ a ((linearSubst4 (h x.1.1).val F).coeff (α b))).det ^ m) := by
    rintro (ν | ⟨⟨j, l⟩, hx⟩)
    · obtain ⟨q', y, B, hy, hB⟩ := h₇ (A' ν) A (ε ν) (D ν) δ' (Matrix.of fun b a => ⟨_, hAdSumZero (ν, b, a)⟩) F' (lc ν).1
        (hg ν ▸ Algebra.adjoin_le (t1 ν)) (t2 ν) hFMapEq fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [hDerivRestrict]; rfl)
      have hDetEq : (Matrix.of fun b i => D ν b (z ν i) / z ν i).det =
          ((Matrix.of fun b a => (⟨_, hAdSumZero (ν, b, a)⟩ : A)).det : A) * (Matrix.of fun b a => δ a (z ν b) / z ν b).det := by
        rw [← Matrix.det_transpose (Matrix.of fun b a => δ a (z ν b) / z ν b)]
        refine Eq.trans ?_ (congrArg (· * _) (map_det_of_matrix (A.val : A →+* E) _).symm)
        rw [← Matrix.det_mul]
        congr 1
        ext b i
        rw [Matrix.of_apply, ex, Matrix.mul_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => mul_div_assoc _ _ _
      have := chart2 A (A' ν) _ _ _ (hDetEq ▸ (lc ν).2.2) y B hy hB
      rw [← hDetEq] at this
      exact this
    · have em : map (A.val : A →+* E) (linearSubst4 (h' j).val F') = linearSubst4 (h j).val F := by
        rw [((specializeParams4 s N A F').2.2.2.2.2.1 E _).1, hEq8, hFMapEq]
      have fj : IsSmoothCanonical n d a₀ b₀ (components3 d (linearSubst4 (h' j).val F')) := hT' j A (A.val : A →+* E) _ Subtype.val_injective
        (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((EnergyValuationBounds.map_representative hSlopeInput.components3 _ _).trans (congrArg _ em))
      have := EnergyValuationBounds.exists_minor_valuation_bound specializeParams4 ib hParams21 e l A δ δ' hDerivRestrict (linearSubst4 (h' j).val F') (((specializeParams4 s N A F').2.2.2.1 d hF').1 _) fj _ em hx
      rw [pi s N n d a₀ b₀ p c θ k A δ' F' (h' j) hParams21 hF' hBoundedRep fj] at this
      exact this
  choose κ hFunProp a b hb hQ using key
  have := Fintype.ofFinite (Fin q ⊕ {x : J × Fin e.t // coeffEval (linearSubst4 (h x.1).val F) (e.φ x.2) ≠ 0})
  have hDualBasis : ∀ i j, δ' i (⟨τ j, hZilberPink j⟩ : A) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [hDerivRestrict, hδ]
    split_ifs <;> rfl)
  obtain ⟨m, t, m0, t0, hs⟩ := swapLabel k E _ p A (fun i => ⟨τ i, hZilberPink i⟩) δ' (derivativeGramDet d θ δ' F') κ a b hp hSubalgSpec tb hDualBasis
    (fun i => ⟨δ i, hDerivRestrict i⟩) (polyOfCoeffs s N n d a₀ b₀ p c θ k A _ δ' F' hParams21 hBoundedRep hDualBasis (h₈ A F' δ' hSubalgSpec t8 hFMapEq hDerivRestrict)) hb
  refine ⟨m, t, m0, t0, fun O hO i => ?_⟩
  have hOneCoe : ((one2 (fun i => (⟨τ i, hZilberPink i⟩ : A)) i : A) : E) = one2 τ i := Fin.cases rfl (fun _ => rfl) i
  have hq := fun j => (hs O hO i j).elim fun β hβ => hQ j O _ m β hβ
  rw [hOneCoe] at hq
  refine ⟨?_, fun j hjMem => ?_⟩
  · obtain ⟨ν, u, v⟩ := hExtraSpec O hO
    exact ⟨z ν, hq (.inl ν) u v⟩
  · obtain ⟨u, l, v⟩ := (e.good E O _ (((specializeParams4 s N E F).2.2.2.1 d hF).1 _)).1 hjMem
    exact hq (.inr ⟨(j, l), fun w => by simp [w] at v⟩) u v

end ProjectiveVarieties2
