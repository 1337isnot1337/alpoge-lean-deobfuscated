/- Reading edition
Proves a conditional integer is nonnegative when its branch is, then builds paired point
expansions on valence two genus zero chains whose product is a constant
-/

import P.Arithmetic.G.GermUniquenessFromApproximation
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem ite_nonneg_of_imp {p : Prop} {n : ℤ} (h : p → 0 ≤ n) : 0 ≤ if p then n else 0 := by
  split_ifs with hp
  exacts [h hp, le_rfl]

theorem degree_two_expansion_product : DegreeTwoProductStep := by
  intro G K W hSt hBD L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 hg hPairingNe
  have hC := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  obtain ⟨f1, f2, -, hSkel⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (hSkel _ (S.swap_mem_branches_iff.mpr f1)).mpr (.inr rfl)
  obtain ⟨s, H, s0, s1, s2, H0, H1, hScaledLe, hTagLe, hFirstCard, hCostLe⟩ := hBD L Ω F t hB X b S M hM β hβ h2 hPairingNe
  have st := hSt L Ω F t hB X b S M hM β hβ h2.le
  unfold GaussianRayAgreement.IsRegularLocalData
  generalize S.proximity2 β = φ at *
  have hEvalNe : ∀ δ ∈ S.nodeSupport2, M.reduceScaledValue s H δ ≠ 0 := fun δ hδ => by
    have : M.v δ.1 ((s δ.1)⁻¹ • H δ) = 1 := by
      rw [hV.val_smul3, (H0 δ hδ).2, map_inv₀, inv_mul_cancel₀ ((map_ne_zero _).mpr (s0 _))]
    exact (hV.val_eq_one_iff_reduce_ne_zero this.le).mp this
  have n1 := S.swap_mem_branches_iff.mpr hβ
  have hMem := S.swap_mem_branches_iff.mpr f1
  have ne : S.other4 φ ≠ S.other4 β := fun h => f2 (S.swap_injective2 h)
  obtain ⟨u, u0, u1, hUProp, hUSpec⟩ : ∃ u : ∀ i, S.K i, (∀ i, i ≠ (S.other4 β).1 → u i = 0) ∧
      (S.other4 β).2.order3 (u (S.other4 β).1) = -1 ∧ (S.other4 φ).2.order3 (u (S.other4 φ).1) = 1 ∧
      ∀ δ ∉ S.nodeSupport2, δ.1 = (S.other4 β).1 → δ.2.order3 (u δ.1) = 0 := by
    clear hTagLe hFirstCard st hSkel h2
    generalize S.other4 β = ψ at *
    generalize S.other4 φ = χ at *
    obtain ⟨i, Q⟩ := ψ
    obtain ⟨_, P⟩ := χ
    obtain rfl := tt
    obtain ⟨T, t1, t2, hTSpec, -⟩ := hC.weightGlobal L _ P Q hg fun h => ne (h ▸ rfl)
    refine ⟨Pi.single _ T, fun j hj => Pi.single_eq_of_ne hj _, by simpa using t2, by simpa using t1, ?_⟩
    rintro ⟨_, R⟩ hR rfl
    simpa using hTSpec R (fun h => hR (h ▸ hMem)) fun h => hR (h ▸ n1)
  have unit : ∀ δ ∈ S.nodeSupport2, δ.1 = (S.other4 β).1 → u δ.1 * M.reduceScaledValue s H δ ≠ 0 ∧ δ.2.order3 (u δ.1 * M.reduceScaledValue s H δ) = 0 := by
    intro δ hδ h
    have nz : ∀ {γ : S.ComponentPlace}, γ.2.order3 (u γ.1) ≠ 0 → u γ.1 ≠ 0 := fun h e => h (by rw [e, Place5.valuation_order_zero])
    rcases (hSkel δ hδ).mp h with rfl | rfl <;>
      exact ⟨mul_ne_zero (nz (by omega)) (hEvalNe _ hδ), by rw [hC.existence3 _ _ _ _ _ (nz (by omega)) (hEvalNe _ hδ)]; omega⟩
  let c : S.ComponentPlace → L := fun δ => δ.2.val (u δ.1 * M.reduceScaledValue s H δ)
  obtain ⟨y₁, hy⟩ := approx hC S S.nodeSupport2 (fun δ => algebraMap L _ (c (S.other4 δ)) / M.reduceScaledValue s H δ)
    fun δ => 1 - δ.2.order3 (M.reduceScaledValue s H δ)
  let y : ∀ i, S.K i := fun i => if i = (S.other4 β).1 then u i else y₁ i
  have off : ∀ δ ∈ S.nodeSupport2, δ.1 ≠ (S.other4 β).1 →
      (δ.2.OrderAtLeast3 0 (y δ.1 * M.reduceScaledValue s H δ) ∧ δ.2.val (y δ.1 * M.reduceScaledValue s H δ) = c (S.other4 δ)) ∧ c δ = 0 := fun δ hδ h => by
    refine ⟨integral_and_val_of_close_const hC _ ?_, (integral_and_val_of_close_const hC δ.2 (.inl (by rw [u0 _ h]; simp))).2⟩
    have := δ.2.bounded_mul67 hC.existence3 (hy δ hδ) (.inr (le_refl (δ.2.order3 (M.reduceScaledValue s H δ))))
    rwa [sub_add_cancel, sub_mul, div_mul_cancel₀ _ (hEvalNe δ hδ), ← show y δ.1 = y₁ δ.1 from if_neg h] at this
  have on : ∀ δ : S.ComponentPlace, δ.1 = (S.other4 β).1 → y δ.1 = u δ.1 := fun δ h => if_pos h
  have ap : S.DisjointSupport {(S.other4 β).1} := fun γ hγ h1 h2 => S.other γ (S.mem_int_image_iff.mp hγ) (h2.trans h1.symm)
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM s H {(S.other4 β).1} ∅ y s0 H0 ap
    (by
      rintro _ rfl
      rw [hg, show S.nodeSupport2.filter (·.1 = (S.other4 β).1) = {S.other4 φ, S.other4 β} from ?_, Finset.sum_pair ne, hTagLe, hFirstCard]
      · norm_num
      ext γ
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => ((hSkel γ h.1).mp h.2).symm, ?_⟩
      rintro (rfl | rfl)
      exacts [⟨hMem, tt⟩, ⟨n1, rfl⟩])
    (fun δ hδ => by
      have hDeltaMem := S.swap_mem_branches_iff.mpr hδ
      by_cases h1 : δ.1 = (S.other4 β).1
      · rw [(off _ hDeltaMem (ap δ hδ h1)).1.2, S.mapEq, on δ h1]
        exact ⟨.inr (unit δ hδ h1).2.ge, rfl⟩
      refine ⟨(off δ hδ h1).1.1, (off δ hδ h1).1.2.trans ?_⟩
      by_cases h3 : (S.other4 δ).1 = (S.other4 β).1
      · rw [on _ h3]
      · rw [(off _ hDeltaMem h3).1.2, S.mapEq, (off _ hDeltaMem h3).2, (off δ hδ h1).2])
    fun δ hδ h => have h := h.resolve_right (Finset.notMem_empty δ)
      .inr (on δ h ▸ (hUSpec δ hδ h).ge)
  have hSameBlock : ∀ δ ∈ S.nodeSupport2, (S.other4 δ).1 = (S.other4 β).1 → M.v δ.1 (s δ.1 • a) = 1 ∧
      δ.2.order3 (M.red δ.1 (s δ.1 • a)) = -δ.2.order3 (M.reduceScaledValue s H δ) := fun δ hδ h => by
    obtain ⟨⟨h1, h3⟩, -⟩ := off δ hδ fun e => ap δ hδ e h
    obtain ⟨h4, h5⟩ := unit _ (S.swap_mem_branches_iff.mpr hδ) h
    have hNeTrans := h3.trans_ne (((S.other4 δ).2.val_ne_zero_iff2 hC h4 (.inr h5.ge)).mpr h5)
    have h7 : y δ.1 * M.reduceScaledValue s H δ ≠ 0 := fun e => hNeTrans ((δ.2.val_eq_zero_iff hC h1).mpr (.inl e))
    have hValIff := (δ.2.val_ne_zero_iff2 hC h7 h1).mp hNeTrans
    rw [hC.existence3 _ _ _ _ _ (left_ne_zero_of_mul h7) (hEvalNe δ hδ), ← (a1 _).2] at hValIff
    exact ⟨(hV.val_eq_one_iff_reduce_ne_zero (a1 _).1).mpr ((a1 _).2 ▸ left_ne_zero_of_mul h7), by omega⟩
  obtain ⟨p1, p2⟩ := hSameBlock β hβ rfl
  obtain ⟨hMemS, hBool⟩ := hSameBlock φ f1 tt
  have z : sumOrdersOn (M.SpecializesToComponent (S.other4 β).1) a = 0 := (st a _ _ p1 hMemS).trans (by rw [if_pos f2]; omega)
  rw [s1, one_smul] at p1 p2
  have a0 : a ≠ 0 := fun h => by simp [h] at p1
  have reg : ∀ x, M.SpecializesToComponent (S.other4 β).1 x → 0 ≤ x.order3 a := by
    rintro x ⟨γ, h1, h3⟩
    by_cases hγ : γ ∈ S.nodeSupport2
    swap
    · exact (a3 γ hγ (.inl h1) x h3).resolve_left a0
    have A : ∀ δ ∈ S.nodeSupport2, M.Over x δ → x.order3 (H δ) = 0 → 0 ≤ x.order3 a := fun δ hδ h4 h5 => by
      have h0 : H δ ≠ 0 := fun e => s0 δ.1 (by simpa [e] using (H0 δ hδ).2.symm)
      have := (a2 δ hδ x h4).resolve_left (mul_ne_zero a0 h0)
      rwa [hC.existence3 _ _ _ _ _ a0 h0, h5, add_zero] at this
    rcases (hSkel γ hγ).mp h1 with rfl | rfl <;> rw [M.over_swap_iff] at h3
    exacts [A β hβ h3 ((H1 x).1 h3), A φ f1 h3 ((H1 x).2 h3)]
  have none : ∀ x, M.SpecializesToComponent (S.other4 β).1 x → x.order3 a = 0 := fun x hx => by
    by_contra h
    rw [orderSum_eq_finset_sum _ a (hC.finiteSupport2 Ω F a a0).toFinset fun x _ h => by simpa using h,
      Finset.sum_eq_zero_iff_of_nonneg fun x _ => ite_nonneg_of_imp (reg x)] at z
    exact h (by simpa [hx] using z x (by simpa using h))
  refine ⟨a, (s φ.1 • a)⁻¹, (s φ.1)⁻¹, ⟨fun x hx => .inr (reg x hx), p1, by omega⟩, ⟨fun x hx => ?_, ?_, ?_⟩,
    inv_ne_zero (s0 _), by rw [map_inv₀, neg_log_inv, s2, neg_neg], ?_⟩
  · refine x.inv_upperTail_zero hC (smul_ne_zero (s0 _) a0) ?_
    rw [Algebra.smul_def, x.order_const_mul hC.existence3 hC.valZero (s0 _), none x (tt ▸ hx)]
  · rw [map_inv₀, hMemS, inv_one]
  · rw [hV.red_inv hMemS, φ.2.valuation_order_inv hC.existence3 ((hV.val_eq_one_iff_reduce_ne_zero hMemS.le).mp hMemS)]
    omega
  · rw [smul_inv₀, mul_smul_comm, mul_inv_cancel₀ a0, Algebra.algebraMap_eq_smul_one]

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
