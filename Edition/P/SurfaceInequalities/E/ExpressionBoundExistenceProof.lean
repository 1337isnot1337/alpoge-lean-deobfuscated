/- Reading edition
Defines pole-pair node data and uses local ring membership, branch symmetry and coordinate
decompositions to prove existence of an expression bound for every parameter.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace ExpressionBoundExistence

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : NodalConfiguration L}

def signedParameter (M : GaussianRayAgreement Ω F S) (P : Finset S.ComponentPlace) (ω : F) (β : S.ComponentPlace) : F :=
  if β ∈ P ∨ S.other4 β ∈ P then M.par β + ω * M.par (S.other4 β) else 1

def unitCoefficientDatum {ρ : ℕ} (g : SubFamily F ρ) (s : F) (e : Fin ρ → Ω) (φ : F) : GeneratorDatum Ω F ρ := ⟨g, s, e, 1, φ⟩

omit [Algebra L Ω] in
theorem mem_coordinateRing_criterion {b : Valuation Ω ℝ≥0} {M : GaussianRayAgreement Ω F S} {β : S.ComponentPlace}
    (hR : ∀ a, a ∈ M.CoordPolynomial β ↔ ∀ V : ValuationSubring F, IsUnitBounded b V → (∀ a' ∈ M.CoordPolynomial β, a' ∈ V) → a ∈ V) {a : F}
    (h : ∀ V : ValuationSubring F, (∀ a' ∈ M.CoordPolynomial β, a' ∈ V) → a ∈ V) : a ∈ M.CoordPolynomial β :=
  (hR a).2 fun V _ hV => h V hV

omit [Field L] in
theorem mem_int_image_iff {L : Type} [Field L] {S : NodalConfiguration L} (β : S.ComponentPlace) : β ∈ S.nodeSupport2 ↔ S.other4 β ≠ β := by
  simp [NodalConfiguration.nodeSupport2]

theorem swap_mem_branches_iff {L : Type} [Field L] {S : NodalConfiguration L} (β : S.ComponentPlace) : S.other4 β ∈ S.nodeSupport2 ↔ β ∈ S.nodeSupport2 := by
  rw [mem_int_image_iff, mem_int_image_iff, S.mapEq]
  exact ne_comm

theorem smul_pair_zero_eq_sum_single {ρ : ℕ} (c : F) (o : Fin ρ → F) :
    c • ((o, 0) : SubFamily F ρ) = ∑ j, o j • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  ext x
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_comm]
  · simp [Prod.snd_sum]

end ExpressionBoundExistence

open ExpressionBoundExistence in
theorem expression_bound_existence_holds : ExpressionBoundStep := by
  intro k hKey hT hSp hId hMain L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  have hPre : IsPreModel b.1 M := hP.model.pre
  have hdNonneg : ∀ i, 0 ≤ S.d i := (hT L Ω F t hB hg E.X b S M hP.model P hP).1
  have hR : ∀ β a, a ∈ M.CoordPolynomial β ↔ ∀ V : ValuationSubring F, IsUnitBounded b.1 V → (∀ a' ∈ M.CoordPolynomial β, a' ∈ V) → a ∈ V :=
    fun β => ((hKey.rings L Ω F t hB E.X b S M hPre).2 β).2.2.1
  have hgen : ∀ β ∈ S.nodeSupport2, M.gen E.X (S.other4 β) = -M.gen E.X β :=
    fun β hβ => (k.loc.jetData L Ω F t hB E.X b S M hPre β hβ).1
  have invertible2 := (hKey.invertible2 L Ω F t hB E.X b S M hPre).1
  have hGNe : ∀ β, G β ≠ 0 := hG.coneGenerators.ne
  obtain ⟨s₀, hs₀, hSpec⟩ := hSp L Ω F t hB E.X b S M hPre G hG.coneGenerators (fun i => by
    have := hG.deg i; omega)
  have side : ∀ ω : F, ω = 1 ∨ ω = -1 → ∃ (s : Finset F) (W : F → Fin ρ → F),
      (∀ σ ∈ s, ∀ β, σ / (G β * signedParameter M P ω β * (M.gen E.X β)⁻¹) ∈ M.CoordPolynomial β ∧
        (if β ∈ P ∨ S.other4 β ∈ P then -ω * (σ / (G β * signedParameter M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.CoordPolynomial β) ∧
      (∀ σ ∈ s, ∀ β, HasBranchExpansion E.X M P lam G β (W σ, σ) (σ / (G β * signedParameter M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.other4 β ∈ P then -ω * (σ / (G β * signedParameter M P ω β * (M.gen E.X β)⁻¹)) else 0)) ∧
      ∀ β, G β * signedParameter M P ω β * (M.gen E.X β)⁻¹ ≠ 0 ∧
        ∃ σ ∈ s, σ ≠ 0 ∧ G β * signedParameter M P ω β * (M.gen E.X β)⁻¹ / σ ∈ M.CoordPolynomial β := by
    intro ω hω
    obtain ⟨hVal, hqv⟩ := hId L Ω F t hB E.X b S M hPre P hP.sub ω hω (signedParameter M P ω) (fun β => rfl)
    have mG := ((hKey.mul L Ω F t hB E.X b S M hPre).2 G hG.coneGenerators).2.1 _ hVal
    have hMulSpec2 := ((hKey.mul L Ω F t hB E.X b S M hPre).2 _ mG.1).2.1 _ invertible2.1
    obtain ⟨s, hs, hs'⟩ := hSp L Ω F t hB E.X b S M hPre _ hMulSpec2.1 (fun i => by
      have h1 := (hMulSpec2.2.2 i).2.1
      have h2 := (mG.2.2 i).2.1
      have h3 := (invertible2.2.2 i).1
      have := hG.deg i
      have := hqv i
      have := hdNonneg i
      omega)
    have hProdNe : ∀ β, G β * signedParameter M P ω β * (M.gen E.X β)⁻¹ ≠ 0 := fun β => hMulSpec2.1.ne β
    have hc : ∀ σ ∈ s, ∀ β, σ / (G β * signedParameter M P ω β * (M.gen E.X β)⁻¹) ∈ M.CoordPolynomial β ∧
        (if β ∈ P ∨ S.other4 β ∈ P then -ω * (σ / (G β * signedParameter M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.CoordPolynomial β := by
      intro σ hσ β
      refine ⟨hs σ hσ β, ?_⟩
      split_ifs
      · refine mem_coordinateRing_criterion (hR β) fun V hV => ?_
        have := hV _ (hs σ hσ β)
        rcases hω with rfl | rfl
        · simpa using V.neg_mem _ this
        · simpa using this
      · exact mem_coordinateRing_criterion (hR β) fun V _ => V.zero_mem
    have hW : ∀ σ ∈ s, ∃ W : Fin ρ → F, ∀ β, HasBranchExpansion E.X M P lam G β (W, σ)
        (σ / (G β * signedParameter M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.other4 β ∈ P then -ω * (σ / (G β * signedParameter M P ω β * (M.gen E.X β)⁻¹)) else 0) := by
      intro σ hσ
      refine hMain L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG σ _ _ fun β => ⟨?_, ?_, ?_⟩
      · exact (hc σ hσ β).1
      · exact (hc σ hσ β).2
      · have h0 := hProdNe β
        by_cases hβ : β ∈ P ∨ S.other4 β ∈ P
        · have hn : β ∈ S.nodeSupport2 := hβ.elim (fun h => hP.sub h) fun h => (swap_mem_branches_iff β).1 (hP.sub h)
          have ho : S.other4 β ∈ P ∨ S.other4 (S.other4 β) ∈ P := by rw [S.mapEq]; exact hβ.symm
          simp only [signedParameter, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, h2⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
          simp only [selectedParameter, signedParameter, hβ, ho, ↓reduceIte, hgen β hn]
          have hGenNe2 : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          field_simp
        · have ho : ¬(S.other4 β ∈ P ∨ S.other4 (S.other4 β) ∈ P) := by rw [S.mapEq]; exact fun h => hβ h.symm
          simp only [signedParameter, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, -⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left           mul_ne_zero_iff.1
          have hGenNe2 : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          simp only [selectedParameter, signedParameter, hβ, ho, ↓reduceIte, zero_mul, add_zero]
          field_simp
    choose! W hW using hW
    exact ⟨s, W, hc, hW, fun β => ⟨hProdNe β, hs' β |>.imp fun σ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩⟩
  obtain ⟨s₁, W₁, hc₁, hW₁, hs₁⟩ := side 1 (.inl rfl)
  obtain ⟨s₂, W₂, hc₂, hW₂, hs₂⟩ := side (-1) (.inr rfl)
  obtain ⟨d, hd, m1, hRhoInv, hHeightExists, hMul, hStep, hKeyAux, hMemPow, hSecondBound⟩ : ∃ d : Finset (GeneratorDatum Ω F ρ),
      (∀ i ∈ d, (∃ j, i = unitCoefficientDatum 0 0 (Pi.single j 1) 0) ∨ (∃ φ, i = unitCoefficientDatum 0 0 0 φ) ∨ (∃ a ∈ s₀, i = unitCoefficientDatum 0 a 0 0) ∨
        (∃ j, ∃ a ∈ s₀, i = unitCoefficientDatum (Pi.single j a, 0) 0 0 0) ∨ (∃ σ ∈ s₁, i = unitCoefficientDatum (W₁ σ, σ) 0 0 0) ∨
        (∃ σ ∈ s₂, i = unitCoefficientDatum (W₂ σ, σ) 0 0 0)) ∧
      (∀ j, unitCoefficientDatum 0 0 (Pi.single j 1) 0 ∈ d) ∧ unitCoefficientDatum 0 0 0 (algebraMap Ω F τ) ∈ d ∧
      (∀ β ∈ S.nodeSupport2, unitCoefficientDatum 0 0 0 (M.par β) ∈ d) ∧ (∀ a ∈ s₀, ∀ a' ∈ s₀, unitCoefficientDatum 0 0 0 (a' / a) ∈ d) ∧
      (∀ a ∈ s₀, unitCoefficientDatum 0 a 0 0 ∈ d) ∧ (∀ j, ∀ a ∈ s₀, unitCoefficientDatum (Pi.single j a, 0) 0 0 0 ∈ d) ∧
      (∀ σ ∈ s₁, unitCoefficientDatum (W₁ σ, σ) 0 0 0 ∈ d) ∧ (∀ σ ∈ s₂, unitCoefficientDatum (W₂ σ, σ) 0 0 0 ∈ d) := by
    refine ⟨(Finset.univ.image fun j : Fin ρ => unitCoefficientDatum 0 0 (Pi.single j 1) 0) ∪ {unitCoefficientDatum 0 0 0 (algebraMap Ω F τ)} ∪
      S.nodeSupport2.image (fun β => unitCoefficientDatum 0 0 0 (M.par β)) ∪ (s₀ ×ˢ s₀).image (fun p => unitCoefficientDatum 0 0 0 (p.2 / p.1)) ∪
      s₀.image (fun a => unitCoefficientDatum 0 a 0 0) ∪
      (Finset.univ ×ˢ s₀).image (fun p : Fin ρ × F => unitCoefficientDatum (Pi.single p.1 p.2, 0) 0 0 0) ∪
      s₁.image (fun σ => unitCoefficientDatum (W₁ σ, σ) 0 0 0) ∪ s₂.image (fun σ => unitCoefficientDatum (W₂ σ, σ) 0 0 0),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hi
      rcases hi with (((((((⟨j, -, rfl⟩ | rfl) | ⟨β, -, rfl⟩) | ⟨p, -, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨p, hp, rfl⟩) |
        ⟨σ, hσ, rfl⟩) | ⟨σ, hσ, rfl⟩)
      · exact .inl ⟨j, rfl⟩
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inr (.inl ⟨a, ha, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨p.1, p.2, (Finset.mem_product.1 hp).2, rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨σ, hσ, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨σ, hσ, rfl⟩))))
    all_goals simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    · exact fun j => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨j, Finset.mem_univ _, rfl⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (trivial)))))))
    · exact fun β hβ => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨β, hβ, rfl⟩))))))
    · exact fun a ha a' ha' => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨(a, a'), Finset.mem_product.2 ⟨ha, ha'⟩, rfl⟩)))))
    · exact fun a ha => Or.inl (Or.inl (Or.inl (Or.inr (⟨a, ha, rfl⟩))))
    · exact fun j a ha => Or.inl (Or.inl (Or.inr (⟨(j, a), Finset.mem_product.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩)))
    · exact fun σ hσ => Or.inl (Or.inr (⟨σ, hσ, rfl⟩))
    · exact fun σ hσ => Or.inr (⟨σ, hσ, rfl⟩)
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at this
  have hTwoNe : (2 : F) ≠ 0 := by
    have hTwoNe3 : (2 : Ω) ≠ 0 := fun h => by simp [h] at hb2
    have := (map_ne_zero (algebraMap Ω F)).2 hTwoNe3
    rwa [map_ofNat] at this
  have htwo : ∀ β, (2 : F)⁻¹ ∈ M.CoordPolynomial β := fun β => (hR β _).2 fun V hH _ => by
    have := hH (2⁻¹) (by rw [map_inv₀, hb2, inv_one])
    rwa [map_inv₀, map_ofNat] at this
  have hMemAllV : ∀ V : ValuationSubring F, ∀ i ∈ d, i.g ∈ unitSubmodule (auxiliaryImage d) V := fun V i hi =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have hSingleSmul : ∀ j (a c : F), c ≠ 0 →
      ((Pi.single j a : Fin ρ → F), (0 : F)) = (a / c) • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
    intro j a c hc
    rw [smul_smul, div_mul_cancel₀ _ hc]
    ext x
    · simp [Pi.single_apply]
    · simp
  refine ⟨d, ⟨fun i hi => ?_, ?_⟩, fun β V hV => ?_, fun β V hV => ?_, ⟨_, hRhoInv, rfl⟩, fun β hβ => ⟨_, hHeightExists β hβ, rfl⟩,
    fun β hβ => ?_⟩
  · rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩ <;> rfl
  · ext x
    simp only [hNegS, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
      · exact .inr ⟨j, rfl⟩
      all_goals exact .inl rfl
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨_, hRhoInv, rfl⟩
      · exact ⟨_, m1 j, rfl⟩
  ·
    show d.sup (fun i => V.valuation i.s) = V.valuation (G β)
    obtain ⟨a, ha, ha0, hNe72, -⟩ := hSpec β
    refine le_antisymm (Finset.sup_le fun i hi => ?_)
      (le_trans ((valuation_le_iff_div_mem5 V ha0).2 (hV _ hNe72)) (Finset.le_sup (f := fun i => V.valuation i.s) (hStep a ha)))
    rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a', ha', rfl⟩ | ⟨j, a', -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
    · simp [unitCoefficientDatum]
    · simp [unitCoefficientDatum]
    · exact (valuation_le_iff_div_mem5 V (hGNe β)).2 (hV _ (hs₀ a' ha' β))
    · simp [unitCoefficientDatum]
    · simp [unitCoefficientDatum]
    · simp [unitCoefficientDatum]
  ·
    have hPairMem : ∀ (g : SubFamily F ρ) (a a' : F), a ∈ M.CoordPolynomial β → a' ∈ M.CoordPolynomial β → HasBranchExpansion E.X M P lam G β g a a' →
        g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
          {branchGenerator E.X M P lam β, branchGenerator E.X M P lam (S.other4 β)})) := by
      rintro g a a' ha ha' ⟨o, ho, rfl⟩
      rw [smul_add, smul_add, smul_comm (G β) a, smul_comm (G β) a', smul_pair_zero_eq_sum_single]
      refine add_mem (add_mem (Submodule.sum_mem _ fun j _ => ?_) ?_) ?_
      · exact smul_mem_of_mem_integer (hV _ (ho j)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact smul_mem_of_mem_integer (hV _ ha) (Submodule.subset_span ⟨_, .inr (.inl rfl), rfl⟩)
      · exact smul_mem_of_mem_integer (hV _ ha') (Submodule.subset_span ⟨_, .inr (.inr rfl), rfl⟩)
    apply le_antisymm
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨j, a, ha, rfl⟩ | ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · show ((Pi.single j a : Fin ρ → F), (0 : F)) ∈ _
        rw [hSingleSmul j a (G β) (hGNe β)]
        exact smul_mem_of_mem_integer (hV _ (hs₀ a ha β)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact hPairMem _ _ _ (hc₁ σ hσ β).1 (hc₁ σ hσ β).2 (hW₁ σ hσ β)
      · exact hPairMem _ _ _ (hc₂ σ hσ β).1 (hc₂ σ hσ β).2 (hW₂ σ hσ β)
    · have he : ∀ j, G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) ∈ unitSubmodule (auxiliaryImage d) V := by
        intro j
        obtain ⟨a, ha, ha0, hNe72, -⟩ := hSpec β
        have : G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) =
            (G β / a) • ((Pi.single j a : Fin ρ → F), (0 : F)) := by
          rw [hSingleSmul j a (G β) (hGNe β), smul_smul, div_mul_div_cancel₀ ha0, div_self (hGNe β), one_smul]
        rw [this]
        exact smul_mem_of_mem_integer (hV _ hNe72) (hMemAllV V _ (hKeyAux j a ha))
      have step : ∀ (g : SubFamily F ρ) (o : Fin ρ → F) (u a' : F), g ∈ unitSubmodule (auxiliaryImage d) V → (∀ j, o j ∈ M.CoordPolynomial β) → u ≠ 0 →
          u⁻¹ ∈ M.CoordPolynomial β → g = G β • ((o, 0) + u • branchGenerator E.X M P lam β + a' • branchGenerator E.X M P lam (S.other4 β)) →
          G β • branchGenerator E.X M P lam β + (a' / u) • (G β • branchGenerator E.X M P lam (S.other4 β)) ∈ unitSubmodule (auxiliaryImage d) V := by
        intro g o u a' hg ho hu hu' hRel
        have hGoMem : G β • ((o, 0) : SubFamily F ρ) ∈ unitSubmodule (auxiliaryImage d) V := by
          rw [smul_pair_zero_eq_sum_single]
          exact Submodule.sum_mem _ fun j _ => smul_mem_of_mem_integer (hV _ (ho j)) (he j)
        have h1 : g - G β • ((o, 0) : SubFamily F ρ) =
            u • (G β • branchGenerator E.X M P lam β + (a' / u) • (G β • branchGenerator E.X M P lam (S.other4 β))) := by
          rw [hRel]
          match_scalars <;> field_simp
          ring
        have h2 : G β • branchGenerator E.X M P lam β + (a' / u) • (G β • branchGenerator E.X M P lam (S.other4 β)) =
            u⁻¹ • (g - G β • ((o, 0) : SubFamily F ρ)) := by
          rw [h1, inv_smul_smul₀ hu]
        rw [h2]
        exact smul_mem_of_mem_integer (hV _ hu') (sub_mem hg hGoMem)
      obtain ⟨hsOneFirst, σ₁, hSigmaOneMem, hSigmaOneEq, hu₁⟩ := hs₁ β
      obtain ⟨hsTwoFirst, σ₂, hSigmaTwoMem, hSigmaTwoEq, hu₂⟩ := hs₂ β
      obtain ⟨o₁, ho₁, he₁⟩ := hW₁ σ₁ hSigmaOneMem β
      obtain ⟨o₂, ho₂, he₂⟩ := hW₂ σ₂ hSigmaTwoMem β
      have X₁ := step _ o₁ _ _ (hMemAllV V _ (hMemPow σ₁ hSigmaOneMem)) ho₁ (div_ne_zero hSigmaOneEq hsOneFirst) (by rwa [inv_div]) he₁
      have X₂ := step _ o₂ _ _ (hMemAllV V _ (hSecondBound σ₂ hSigmaTwoMem)) ho₂ (div_ne_zero hSigmaTwoEq hsTwoFirst) (by rwa [inv_div]) he₂
      have hBothMem : G β • branchGenerator E.X M P lam β ∈ unitSubmodule (auxiliaryImage d) V ∧ G β • branchGenerator E.X M P lam (S.other4 β) ∈ unitSubmodule (auxiliaryImage d) V := by
        by_cases hc : β ∈ P ∨ S.other4 β ∈ P
        · simp only [hc, ↓reduceIte] at X₁ X₂
          rw [mul_div_assoc, div_self (div_ne_zero hSigmaOneEq hsOneFirst), mul_one, neg_one_smul, ← sub_eq_add_neg] at X₁
          rw [mul_div_assoc, div_self (div_ne_zero hSigmaTwoEq hsTwoFirst), mul_one, neg_neg, one_smul] at X₂
          have h2 := hV _ (htwo β)
          constructor
          · have : G β • branchGenerator E.X M P lam β = (2 : F)⁻¹ • ((G β • branchGenerator E.X M P lam β - G β • branchGenerator E.X M P lam (S.other4 β)) +
                (G β • branchGenerator E.X M P lam β + G β • branchGenerator E.X M P lam (S.other4 β))) := by
              rw [show ∀ x y : SubFamily F ρ, (x - y) + (x + y) = (2 : F) • x from fun x y => by module, smul_smul,
                inv_mul_cancel₀ hTwoNe, one_smul]
            rw [this]
            exact smul_mem_of_mem_integer h2 (add_mem X₁ X₂)
          · have : G β • branchGenerator E.X M P lam (S.other4 β) = (2 : F)⁻¹ • ((G β • branchGenerator E.X M P lam β + G β • branchGenerator E.X M P lam (S.other4 β)) -
                (G β • branchGenerator E.X M P lam β - G β • branchGenerator E.X M P lam (S.other4 β))) := by
              rw [show ∀ x y : SubFamily F ρ, (x + y) - (x - y) = (2 : F) • y from fun x y => by module, smul_smul,
                inv_mul_cancel₀ hTwoNe, one_smul]
            rw [this]
            exact smul_mem_of_mem_integer h2 (sub_mem X₂ X₁)
        · simp only [hc, ↓reduceIte, zero_div, zero_smul, add_zero] at X₁
          refine ⟨X₁, ?_⟩
          by_cases hn : β ∈ S.nodeSupport2
          · have ho : ¬(S.other4 β ∈ P ∨ S.other4 (S.other4 β) ∈ P) := by rw [S.mapEq]; exact fun h => hc h.symm
            have hl : lam (S.other4 β) = lam β := funext fun j => by         simpa [hc] using hF.lam_reflect β j
            have : branchGenerator E.X M P lam (S.other4 β) = -branchGenerator E.X M P lam β := by
              simp only [branchGenerator, selectedParameter, hc, ho, ↓reduceIte, hl, hgen β hn, div_neg, neg_smul]
            rw [this, smul_neg]
            exact neg_mem X₁
          · have : S.other4 β = β := not_not.1 fun h => hn ((mem_int_image_iff β).2 h)
            rw [this]
            exact X₁
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with ⟨j, rfl⟩ | rfl | rfl
      · exact he j
      · exact hBothMem.1
      · exact hBothMem.2
  ·
    obtain ⟨a, ha, ha0, hNe72, hExt⟩ := hSpec β
    obtain ⟨a', ha', h1, h2, h3⟩ := hExt hβ
    refine ⟨_, hMul a ha a' ha', ?_, h1, h2, h3⟩
    refine mem_coordinateRing_criterion (hR β) fun V hV => ?_
    have := mul_mem (hV _ (hs₀ a' ha' β)) (hV _ hNe72)
    have e : a' / G β * (G β / a) = a' / a := by field_simp [hGNe β]
    simpa [unitCoefficientDatum, e] using this

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
