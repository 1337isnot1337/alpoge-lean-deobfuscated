/- Reading edition
Proves the vanishing weight property at grade-exposed valuations by comparing spans under
unit rescaling and relating weighted Gauss vectors across each branch pair.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace VanishingWeightsAtExposed

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F]

theorem local_ring_swap_eq {S : NodalConfiguration L} (M : GaussianRayAgreement Ω F S) (β : S.ComponentPlace) : M.CoordPolynomial (S.other4 β) = M.CoordPolynomial β := by
  ext a
  simp only [GaussianRayAgreement.CoordPolynomial, GaussianRayAgreement.Over, Set.mem_ofPred_eq, S.mapEq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem swap_mem_branches_iff {S : NodalConfiguration L} (β : S.ComponentPlace) : S.other4 β ∈ S.nodeSupport2 ↔ β ∈ S.nodeSupport2 := by
  simp only [NodalConfiguration.nodeSupport2, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, S.mapEq]
  exact ne_comm

theorem pairing_mem_symm_iff {S : NodalConfiguration L} (P : Finset S.ComponentPlace) (β : S.ComponentPlace) :
    (S.other4 β ∈ P ∨ S.other4 (S.other4 β) ∈ P) ↔ (β ∈ P ∨ S.other4 β ∈ P) := by
  rw [S.mapEq, or_comm]

theorem span_pair_eq_of_unit_scaling {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) {g h q : W} {k r : F}
    (hk : k ∈ V) (hk' : k⁻¹ ∈ V) (hkNe4 : k ≠ 0) (hr : r ∈ V) (e : h = k • (r • g + q)) :
    Submodule.span V ({g, h} : Set W) = Submodule.span V {q, g} := by
  have hq : q = k⁻¹ • h - r • g := by
    rw [e, smul_smul, inv_mul_cancel₀ hkNe4, one_smul, add_sub_cancel_left]
  apply le_antisymm
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨Submodule.subset_span (by simp),
      Set.singleton_subset_iff.2 ?_⟩)
    rw [e]
    exact smul_mem_of_mem_integer hk (add_mem (smul_mem_of_mem_integer hr (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨?_,
      Set.singleton_subset_iff.2 (Submodule.subset_span (by simp))⟩)
    rw [hq]
    exact sub_mem (smul_mem_of_mem_integer hk' (Submodule.subset_span (by simp)))
      (smul_mem_of_mem_integer hr (Submodule.subset_span (by simp)))

theorem span_image_eq_span_singles {ρ : ℕ} {b : Valuation Ω ℝ≥0} {d : Finset (GeneratorDatum Ω F ρ)} (V : ValuationSubring F)
    (hV : IsUnitBounded b V) (hc : ∀ i ∈ d, i.c = 1)
    (hSupportEq3 : (hNegS d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)) (hNonzero : d.Nonempty) (u : F) :
    Submodule.span V ((fun e => u • up F e) '' coefficientLattice b d) =
      Submodule.span V ((u • ·) '' Set.range fun j : Fin ρ => ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  have hSingleMem : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ coefficientLattice b d := fun j i hi => by
    rw [hc i hi, one_smul]
    exact Submodule.subset_span (by rw [hSupportEq3]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hint : ∀ v ∈ coefficientLattice b d, ∀ j, b (v j) ≤ 1 := by
    intro v hvProp j
    obtain ⟨i, hi⟩ := hNonzero
    have hv' := hvProp i hi
    rw [hc i hi, one_smul] at hv'
    clear hvProp
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      rw [hSupportEq3] at hx
      rcases hx with rfl | ⟨k, rfl⟩
      · simp
      · by_cases h : j = k
        · subst h; simp
        · simp [h]
    | zero => simp
    | add x y _ _ hx hy => exact (b.map_add _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      change b (a * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' ((Valuation.mem_integer_iff _ _).1 a.2) hx
  have hUpExpand : ∀ e : Fin ρ → Ω, up F e = ∑ j, algebraMap Ω F (e j) • ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro e
    refine Prod.ext (funext fun k => ?_) ?_ <;>
      simp [up, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
  have hUpSingle : ∀ j, up F (Pi.single j (1 : Ω)) = ((Pi.single j 1 : Fin ρ → F), (0 : F)) := by
    intro j
    refine Prod.ext (funext fun k => ?_) ?_
    · by_cases h : k = j
      · subst h; simp [up]
      · simp [up, h]
    · simp [up]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨e, he, rfl⟩
    simp only
    rw [hUpExpand e, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_comm]
    exact smul_mem_of_mem_integer (hV _ (hint e he j)) (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, hSingleMem j, by simp only [hUpSingle]⟩

theorem weightedGauss_partner_relation {S : NodalConfiguration L} {ρ : ℕ} (X : Frame Ω F) (M : GaussianRayAgreement Ω F S) (P : Finset S.ComponentPlace)
    (lam : S.ComponentPlace → Fin ρ → F) (io : S.ComponentPlace → Fin ρ) (β : S.ComponentPlace) (u : F)
    (hLamUpdate : ∀ j, lam (S.other4 β) j = lam β j +
      if (β ∈ P ∨ S.other4 β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.other4 β)) else 0)
    (hx : selectedParameter M P β ≠ 0) (hy : selectedParameter M P (S.other4 β) ≠ 0) (hg : M.gen X β ≠ 0) (hg' : M.gen X (S.other4 β) ≠ 0) :
    u • branchGenerator X M P lam (S.other4 β) = (M.gen X β / M.gen X (S.other4 β)) •
      ((selectedParameter M P (S.other4 β) / selectedParameter M P β) • (u • branchGenerator X M P lam β) +
        (u / selectedParameter M P β) • up F (if β ∈ P ∨ S.other4 β ∈ P then Pi.single (io β) (1 : Ω) else 0)) := by
  by_cases hc : β ∈ P ∨ S.other4 β ∈ P
  · have e1 : selectedParameter M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
    have e2 : selectedParameter M P (S.other4 β) = M.par (S.other4 β) := ite_eq_left_of_eq_true _ _ (eq_true ((pairing_mem_symm_iff P β).2 hc))
    rw [e1] at hx ⊢
    rw [e2] at hy ⊢
    refine Prod.ext (funext fun j => ?_) ?_
    · by_cases hj : j = io β
      · subst hj
        simp [branchGenerator, up, hLamUpdate, hc, e1, e2]
        field_simp
      · simp [branchGenerator, up, hLamUpdate, hc, hj, e1, e2]
        field_simp
    · simp [branchGenerator, up, e1, e2]
      field_simp
  · have e1 : selectedParameter M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
    have e2 : selectedParameter M P (S.other4 β) = 1 := ite_eq_right_of_eq_false _ _ (eq_false (mt (pairing_mem_symm_iff P β).1 hc))
    rw [e1, e2]
    refine Prod.ext (funext fun j => ?_) ?_
    · simp [branchGenerator, up, hLamUpdate, hc, e1, e2]
      field_simp
    · simp [branchGenerator, up, e1, e2]
      field_simp

theorem val_eq_measure {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a x g l : Γ) (hg : g ≠ 0) :
    (a * (x / g)) ^ 3 * (l * g ^ 3) = (x * a) ^ 3 * l := by
  rw [mul_pow, div_pow, mul_pow]
  calc a ^ 3 * (x ^ 3 / g ^ 3) * (l * g ^ 3) = a ^ 3 * (x ^ 3 / g ^ 3 * g ^ 3) * l := by ac_rfl
    _ = (x ^ 3 * a ^ 3) * l := by rw [div_mul_cancel₀ _ (pow_ne_zero 3 hg), mul_comm (a ^ 3)]

end VanishingWeightsAtExposed

theorem vanishing_weights_holds : VanishingWeightsStep := by
  intro k hKField hC L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hc hd V hV
  have hModel := hP.model
  obtain ⟨i₀, hi₀, -⟩ := hd.base
  have key : ∀ β, (∀ a ∈ M.CoordPolynomial β, a ∈ V) → selectedParameter M P (S.other4 β) / selectedParameter M P β ∈ V → LocalSpanValuationCondition t E b.1 d V := by
    intro β hO hr
    have hCoeffMem : ∀ a ∈ M.CoordPolynomial (S.other4 β), a ∈ V := by
      rw [VanishingWeightsAtExposed.local_ring_swap_eq]
      exact hO
    have hcan := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hO
    have hGenVal := hC L Ω F t hB hg E.X E.l E.k hE.can b S M P hP (S.other4 β) V hCoeffMem
    have hMaxPowNeZero : max 1 (V.valuation (algebraMap Ω F t)) ^ E.k ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    have hl : E.l.sup V.valuation ≠ 0 := fun h => hMaxPowNeZero (by rw [← hcan, h, zero_mul])
    have hValGenNeZero : V.valuation (M.gen E.X β) ≠ 0 := fun h => hMaxPowNeZero (by rw [← hcan, h]; simp)
    have hValGenSwapNeZero : V.valuation (M.gen E.X (S.other4 β)) ≠ 0 := fun h => hMaxPowNeZero (by rw [← hGenVal, h]; simp)
    have hValGenEq : V.valuation (M.gen E.X β) = V.valuation (M.gen E.X (S.other4 β)) :=
      (pow_left_inj₀ zero_le zero_le three_ne_zero).1 (mul_left_cancel₀ hl (hcan.trans hGenVal.symm))
    have hg0 : M.gen E.X β ≠ 0 := fun h => hValGenNeZero (by rw [h, map_zero])
    have hGenSwapNeZero : M.gen E.X (S.other4 β) ≠ 0 := fun h => hValGenSwapNeZero (by rw [h, map_zero])
    have hk : V.valuation (M.gen E.X β / M.gen E.X (S.other4 β)) = 1 := by
      rw [map_div₀, hValGenEq, div_self hValGenSwapNeZero]
    have hRatioMem : M.gen E.X β / M.gen E.X (S.other4 β) ∈ V := (V.valuation_le_one_iff _).1 hk.le
    have hRatioInvMem : (M.gen E.X β / M.gen E.X (S.other4 β))⁻¹ ∈ V :=
      (V.valuation_le_one_iff _).1 (by rw [map_inv₀, hk, inv_one])
    have hxy : selectedParameter M P β ≠ 0 ∧ selectedParameter M P (S.other4 β) ≠ 0 := by
      by_cases hc : β ∈ P ∨ S.other4 β ∈ P
      · have hn : β ∈ S.nodeSupport2 :=
          hc.elim (fun h => hP.sub h) fun h => (VanishingWeightsAtExposed.swap_mem_branches_iff β).1 (hP.sub h)
        obtain ⟨c₀, hc₀, -, he⟩ := (hModel.par β).2.2 hn
        have hpp : M.par β * M.par (S.other4 β) ≠ 0 := by
          rw [he]
          exact (map_ne_zero _).2 hc₀
        have e1 : selectedParameter M P β = M.par β := ite_eq_left_of_eq_true _ _ (eq_true hc)
        have e2 : selectedParameter M P (S.other4 β) = M.par (S.other4 β) :=
          ite_eq_left_of_eq_true _ _ (eq_true ((VanishingWeightsAtExposed.pairing_mem_symm_iff P β).2 hc))
        rw [e1, e2]
        exact ⟨left_ne_zero_of_mul hpp, right_ne_zero_of_mul hpp⟩
      · have e1 : selectedParameter M P β = 1 := ite_eq_right_of_eq_false _ _ (eq_false hc)
        have e2 : selectedParameter M P (S.other4 β) = 1 :=
          ite_eq_right_of_eq_false _ _ (eq_false (mt (VanishingWeightsAtExposed.pairing_mem_symm_iff P β).1 hc))
        rw [e1, e2]
        exact ⟨one_ne_zero, one_ne_zero⟩
    have hxV : selectedParameter M P β ∈ V := by
      unfold selectedParameter
      split_ifs
      · exact hO _ (hModel.par β).1
      · exact V.one_mem
    have hrel := VanishingWeightsAtExposed.weightedGauss_partner_relation E.X M P lam io β (G β) (hF.lam_reflect β) hxy.1 hxy.2 hg0 hGenSwapNeZero
    have hball : ∀ j, (Pi.single j (1 : Ω) : Fin ρ → Ω) ∈ coefficientLattice b.1 d := fun j i hi => by
      rw [hd.normalizedCoords.1 i hi, one_smul]
      exact Submodule.subset_span (by rw [hd.normalizedCoords.2]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    refine ⟨G β, selectedParameter M P β, (G β • branchGenerator E.X M P lam β).2, hG.coneGenerators.ne β, hxy.1, ?_, (hd.size β V hO).symm,
      hxV, ⟨if β ∈ P ∨ S.other4 β ∈ P then Pi.single (io β) 1 else 0, ?_, ?_, (G β • branchGenerator E.X M P lam β).1, ?_⟩, ?_⟩
    · simp only [branchGenerator, Prod.smul_snd, smul_eq_mul, mul_one]
      exact mul_ne_zero (hG.coneGenerators.ne β) (div_ne_zero hxy.1 hg0)
    · split_ifs
      · exact hball _
      · intro i _
        rw [smul_zero]
        exact zero_mem _
    · refine ⟨if β ∈ P ∨ S.other4 β ∈ P then 1 else 0, Pi.single (io β) 1,
        by rw [hd.normalizedCoords.2]; exact Set.mem_insert_of_mem _ ⟨io β, rfl⟩, ?_⟩
      split_ifs <;> simp
    · change unitSubmodule (auxiliaryImage d) V = _
      rw [hd.span β V hO, Set.image_union, Submodule.span_union, Submodule.span_union,
        VanishingWeightsAtExposed.span_image_eq_span_singles V hV hd.normalizedCoords.1 hd.normalizedCoords.2 ⟨i₀, hi₀⟩ (G β), Set.image_insert_eq, Set.image_singleton,
        Prod.mk.eta, VanishingWeightsAtExposed.span_pair_eq_of_unit_scaling V hRatioMem hRatioInvMem (div_ne_zero hg0 hGenSwapNeZero) hr hrel]
    · simp only [branchGenerator, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [baseValuationPower, ← hcan, map_mul, map_mul, map_div₀]
      exact VanishingWeightsAtExposed.val_eq_measure _ _ _ _ hValGenNeZero
  obtain ⟨β, hβ⟩ := hKField.centre L Ω F t hB E.X b S M hModel.pre V hV
  rcases V.mem_or_inv_mem (selectedParameter M P (S.other4 β) / selectedParameter M P β) with h | h
  · exact key β hβ h
  · refine key (S.other4 β) (by rw [VanishingWeightsAtExposed.local_ring_swap_eq]; exact hβ) ?_
    rwa [S.mapEq, ← inv_div]

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
