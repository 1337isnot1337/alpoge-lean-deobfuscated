/- Reading edition
Constructs Riemann–Roch-type sections with a prescribed pole and bounds the dimension of
coefficient spaces. Combines these with smooth hypersurface primality and transport
entropy to prove the pushforward section lifting property.
-/

import P.Arithmetic.V.VariantStatementsForWeightedFamilies
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Assembly6

open Module
open scoped NNReal Classical

theorem exists_section_attaining_two_orders (hC : FunctionFieldInputs) {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (E : Divisor2 k K)
    (hE : 2 * (genus2 k K : ℤ) ≤ E.indexWeight) (P Q : Place5 k K) :
    ∃ u ∈ riemannRochSpace2 k E, u ≠ 0 ∧ P.order3 u = -E P ∧ Q.order3 u = -E Q := by
  have ex : ∀ R, ∃ u ∈ riemannRochSpace2 k E, u ∉ riemannRochSpace2 k (E - Finsupp.single R 1) := fun R => SetLike.not_le_iff_exists.mp fun h => by
    have := hC.finiteDim k K (E - Finsupp.single R 1)
    have h1 := Submodule.finrank_mono h
    have h2 := hC.weightSpec2 k K E R hE
    omega
  have hStageDiff : ∀ R, ∀ u ∈ riemannRochSpace2 k E, u ∉ riemannRochSpace2 k (E - Finsupp.single R 1) → u ≠ 0 ∧ R.order3 u = -E R := fun R u h1 h2 => by
    have u0 : u ≠ 0 := fun h => h2 (h ▸ zero_mem _)
    rw [hC.spaceMono] at h1 h2
    refine ⟨u0, not_not.mp fun h => h2 fun T => .inr ?_⟩
    have := (h1 T).resolve_left u0
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with e
    · subst e
      omega
    · omega
  obtain ⟨u, u1, hNotMem80⟩ := ex P
  obtain ⟨v, v1, v2⟩ := ex Q
  by_cases h1 : u ∈ riemannRochSpace2 k (E - Finsupp.single Q 1)
  swap
  · exact ⟨u, u1, (hStageDiff P u u1 hNotMem80).1, (hStageDiff P u u1 hNotMem80).2, (hStageDiff Q u u1 h1).2⟩
  by_cases h2 : v ∈ riemannRochSpace2 k (E - Finsupp.single P 1)
  swap
  · exact ⟨v, v1, (hStageDiff Q v v1 v2).1, (hStageDiff P v v1 h2).2, (hStageDiff Q v v1 v2).2⟩
  have h3 := hStageDiff P _ (add_mem u1 v1) fun h => hNotMem80 ((Submodule.add_mem_iff_left _ h2).mp h)
  exact ⟨_, add_mem u1 v1, h3.1, h3.2, (hStageDiff Q _ (add_mem u1 v1) fun h => v2 ((Submodule.add_mem_iff_right _ h1).mp h)).2⟩

theorem twice_finrank_single_pole_le (hC : FunctionFieldInputs) (hK : SkeletonAxioms) (rr : SplitSectionDimension) {L : Type} [Field L] (S : NodalConfiguration L) (conn : S.IsConnected2)
    (α : S.ComponentPlace) (hα : α ∉ S.nodeSupport2) (k : ℤ) (hk : 1 ≤ k) (E₀ : ∀ i, Divisor2 L (S.K i))
    (h0 : ∀ i P, E₀ i P = if α = ⟨i, P⟩ then k else 0) : 2 * (finrank L (S.gluedDifferentials 1 E₀) : ℤ) ≤ ∑ i, S.d i + 2 * k := by
  obtain ⟨-, hKProp, ge, -, -, mem, -⟩ := hK L S
  obtain ⟨Q, hQAvoid, hQAlpha⟩ : ∃ Q : ∀ i, Place5 L (S.K i), (∀ i, ⟨i, Q i⟩ ∉ S.nodeSupport2) ∧ Q α.1 = α.2 := by
    choose Q hQ using fun i => (S.infinite_unbranched_places hC.liftExt i).nonempty
    refine ⟨Function.update Q α.1 α.2, fun i => ?_, Function.update_self ..⟩
    rcases eq_or_ne i α.1 with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hQ i
  let E : ∀ i, Divisor2 L (S.K i) := fun i => Finsupp.single (Q i) (if i = α.1 then k else 1)
  have hNeQ : ∀ β ∈ S.nodeSupport2, β.2 ≠ Q β.1 := fun β hβ h => hQAvoid β.1 (h ▸ hβ)
  have e1 : ∀ β ∈ S.nodeSupport2, E β.1 β.2 = 0 := fun β hβ => Finsupp.single_eq_of_ne (hNeQ β hβ)
  have e0 : ∀ β ∈ S.nodeSupport2, E₀ β.1 β.2 = 0 := fun β hβ => (h0 _ _).trans (if_neg fun h : α = β => hα (h ▸ hβ))
  have dg : ∀ i, (E i).indexWeight = if i = α.1 then k else 1 := fun i => Finsupp.sum_single_index rfl
  obtain ⟨fin, rk⟩ := rr L S 1 E ∅ e1 (fun _ h => h.elim) (fun _ _ h => h.elim) fun i _ => by
    rw [dg]
    split_ifs <;> omega
  have R : ∀ (D : ∀ i, Divisor2 L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.indicatorDivisor i + D i) ↔
      ∀ P : Place5 L (S.K i), P.OrderAtLeast3 (-(P.order3 (S.gen ⟨i, P⟩) + D i P)) f := fun D i f => by
    rw [Frame.R, hC.spaceMono]
    exact forall_congr' fun P => by rw [(ge ⟨i, P⟩).2]; simp [add_assoc]
  let γ : ∀ i, S.K i := fun i => S.gen ⟨i, Q i⟩ * (Q i).uniformizer5
  have hGammaNe : ∀ i, γ i ≠ 0 := fun i => mul_ne_zero (ge ⟨i, Q i⟩).1 ((Q i).uniformizer_ne_zero4 hC.valNeZero)
  have g1 : ∀ i, (Q i).order3 (γ i) = (Q i).order3 (S.gen ⟨i, Q i⟩) + 1 := fun i => by
    rw [hC.existence3 _ _ _ _ _ (ge ⟨i, Q i⟩).1 ((Q i).uniformizer_ne_zero4 hC.valNeZero), (Q i).order_uniformizer hC.valNeZero]
  have reg : ∀ (D : ∀ i, Divisor2 L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.indicatorDivisor i + D i) →
      (Q i).OrderAtLeast3 (1 - D i (Q i)) (f * γ i) := fun D i f h => by
    convert (Q i).bounded_mul67 hC.existence3 ((R D i f).mp h (Q i)) (.inr (g1 i).ge) using 1
    ring
  have hProdRegular : ∀ (j : {i // i ≠ α.1}) f, f ∈ (S.X j).R 1 ((1 : ℤ) • S.indicatorDivisor j + E j) → (Q j).OrderAtLeast3 0 (f * γ j) :=
    fun j f h => by simpa [E, j.2] using reg E j f h
  let Φ : S.gluedDifferentials 1 E →ₗ[L] ({i // i ≠ α.1} → L) :=
    { toFun := fun q j => (Q j).val (q.1 j * γ j)
      map_add' := fun q q' => funext fun j => (congrArg _ (add_mul _ _ _)).trans
        ((Q j).val_add16 hC.existence3 hC.dualSpan hC.valZero hC.valMul (hProdRegular j _ (((mem 1 E _ e1).mp q.2).1 j))
          (hProdRegular j _ (((mem 1 E _ e1).mp q'.2).1 j)))
      map_smul' := fun c q => funext fun j => (congrArg _ (smul_mul_assoc _ _ _)).trans
        ((Q j).val_smul2 hC c (hProdRegular j _ (((mem 1 E _ e1).mp q.2).1 j))) }
  let e : S.ι → {i // i ≠ α.1} → L := fun i j => if j.1 = i then 1 else 0
  have z : ∀ {i} (P : Place5 L (S.K i)), P.val (0 : S.K i) = 0 := fun P =>
    (P.val_eq_zero_iff hC (.inl rfl)).mpr (.inl rfl)
  have U : ∀ β ∈ S.nodeSupport2, ∃ (u : ∀ i, S.K i) (a : L), (∀ i, u i ∈ (S.X i).R 1 ((1 : ℤ) • S.indicatorDivisor i + E i)) ∧
      (∀ δ ∈ S.nodeSupport2, δ.2.val (u δ.1 * S.gen δ) = if δ = β then 1 else 0) ∧ a ≠ 0 ∧
        ∀ j : {i // i ≠ α.1}, (Q j).val (u j * γ j) = a * e β.1 j := by
    rintro ⟨i, P⟩ hβ
    have ne : P ≠ Q i := hNeQ _ hβ
    obtain ⟨u, u1, u0, hNotMem80, hValEq52⟩ := exists_section_attaining_two_orders hC ((S.X i).K + Finsupp.single P 1 + Finsupp.single (Q i) 1) (by
      rw [Divisor2.degree_add3, Divisor2.degree_add3, hC.degreeAdd, Divisor2.indexWeight, Divisor2.indexWeight, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega) P (Q i)
    have u4 := fun T => ((hC.spaceMono _ _ _ _).mp u1 T).resolve_left u0
    have hValGen : ∀ T : Place5 L (S.K i), T.order3 (S.gen ⟨i, T⟩) = (S.X i).K T + if ⟨i, T⟩ ∈ S.nodeSupport2 then 1 else 0 :=
      fun T => (ge ⟨i, T⟩).2.trans (by rw [hKProp])
    have hOrderMul := fun T : Place5 L (S.K i) => hC.existence3 _ _ T _ _ u0 (ge ⟨i, T⟩).1
    simp only [Finsupp.add_apply, Finsupp.single_apply, ne, ne.symm, if_true, if_false] at hNotMem80 hValEq52 u4
    have p0 : P.order3 (u * S.gen ⟨i, P⟩) = 0 := by rw [hOrderMul, hValGen, if_pos hβ]; omega
    have p1 := (P.val_ne_zero_iff2 hC (mul_ne_zero u0 (ge ⟨i, P⟩).1) (.inr p0.ge)).mpr p0
    have hValZero : (Q i).order3 (u * γ i) = 0 := by rw [hC.existence3 _ _ _ _ _ u0 (hGammaNe i), g1, hValGen, if_neg (hQAvoid i)]; omega
    refine ⟨Pi.single i ((P.val (u * S.gen ⟨i, P⟩))⁻¹ • u), _, fun j => ?_, ?_, mul_ne_zero (inv_ne_zero p1)
      (((Q i).val_ne_zero_iff2 hC (mul_ne_zero u0 (hGammaNe i)) (.inr hValZero.ge)).mpr hValZero), ?_⟩
    · rcases eq_or_ne j i with rfl | h
      swap
      · exact Pi.single_eq_of_ne (M := S.K) h _ ▸ zero_mem _
      rw [Pi.single_eq_same]
      refine Submodule.smul_mem _ _ ((R E j u).mpr fun T => .inr (le_trans ?_ (u4 T)))
      have : P = T → (⟨j, T⟩ : S.ComponentPlace) ∈ S.nodeSupport2 := fun h => h ▸ hβ
      simp only [hValGen, E, Finsupp.single_apply]
      split_ifs <;> first | omega | tauto
    · rintro ⟨j, T⟩ hδ
      rcases eq_or_ne j i with rfl | h
      swap
      · rw [Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg fun e => h (congrArg Sigma.fst e)]
      rw [Pi.single_eq_same, smul_mul_assoc]
      rcases eq_or_ne P T with rfl | h
      · rw [if_pos rfl, P.val_smul2 hC _ (.inr p0.ge), inv_mul_cancel₀ p1]
      · have t1 := u4 T
        have t2 := hOrderMul T
        rw [if_neg h, if_neg (hNeQ _ hδ).symm] at t1
        rw [hValGen, if_pos hδ] at t2
        rw [if_neg fun e : (⟨j, T⟩ : S.ComponentPlace) = ⟨j, P⟩ => h (eq_of_heq (Sigma.mk.inj e).2).symm,
          T.val_smul2 hC _ (.inr (by omega)),
          (T.val_eq_zero_iff hC (.inr (by omega))).mpr (.inr (by omega)), mul_zero]
    · rintro ⟨j, hj⟩
      rcases eq_or_ne j i with rfl | h
      · simp only [e, Pi.single_eq_same, if_true, mul_one, smul_mul_assoc]
        exact (Q j).val_smul2 hC _ (.inr hValZero.ge)
      · simp only [e, Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg h, mul_zero]
  have all := conn {i | e i ∈ LinearMap.range Φ}
    ⟨α.1, 0, (map_zero Φ).trans (funext fun j => (if_neg j.2).symm)⟩ fun β h => by
      by_cases hβ : β ∈ S.nodeSupport2
      swap
      · rwa [S.not_mem_branches_iff.mp hβ]
      obtain ⟨u, a, u1, hNotMem80, -, hValEq52⟩ := U β hβ
      obtain ⟨v, c, v1, v2, c0, v3⟩ := U _ (S.swap_mem_branches_iff.mpr hβ)
      have hRedCong : ∀ {w : ∀ i, S.K i}, (∀ i, w i ∈ (S.X i).R 1 ((1 : ℤ) • S.indicatorDivisor i + E i)) → ∀ δ ∈ S.nodeSupport2,
          δ.2.OrderAtLeast3 0 (w δ.1 * S.gen δ) := fun h δ hδ => by
        simpa [e1 δ hδ] using δ.2.bounded_mul67 hC.existence3 ((R E _ _).mp (h δ.1) δ.2) (.inr (le_refl (δ.2.order3 (S.gen δ))))
      have hDiffVal : ∀ δ ∈ S.nodeSupport2, δ.2.val ((u - v) δ.1 * S.gen δ ^ (1 : ℤ)) =
          (if δ = β then 1 else 0) - if δ = S.other4 β then 1 else 0 := fun δ hδ => by
        rw [zpow_one, Pi.sub_apply, sub_mul, δ.2.val_sub18 hC (hRedCong u1 δ hδ) (hRedCong v1 δ hδ), hNotMem80 δ hδ, v2 δ hδ]
      have m : u - v ∈ S.gluedDifferentials 1 E := (mem 1 E _ e1).mpr ⟨fun i => sub_mem (u1 i) (v1 i), fun δ hδ => by
        rw [hDiffVal δ hδ, hDiffVal _ (S.swap_mem_branches_iff.mpr hδ)]
        simp [S.swap_injective2.eq_iff, S.swap_involutive.eq_iff, @eq_comm _ δ (S.other4 β)]⟩
      refine ((LinearMap.range Φ).smul_mem_iff (x := e (S.other4 β).1) c0).mp ?_
      convert sub_mem (Submodule.smul_mem _ a h) (LinearMap.mem_range_self Φ ⟨_, m⟩) using 1
      funext j
      change c * _ = a * _ - (Q j).val ((u j - v j) * γ j)
      rw [sub_mul, (Q j).val_sub18 hC (hProdRegular j _ (u1 j)) (hProdRegular j _ (v1 j)), hValEq52, v3, sub_sub_cancel]
  have top : LinearMap.range Φ = ⊤ := eq_top_iff.mpr fun f _ => by
    rw [pi_eq_sum_univ' f]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [show Pi.single j 1 = e j.1 from funext fun i => by simp [e, Subtype.val_inj, Pi.single_apply]]
    exact Set.eq_univ_iff_forall.mp all j.1
  have le : S.gluedDifferentials 1 E₀ ≤ (LinearMap.ker Φ).map (S.gluedDifferentials 1 E).subtype := fun q hq => by
    obtain ⟨h1, h2⟩ := (mem 1 E₀ q e0).mp hq
    have m : q ∈ S.gluedDifferentials 1 E := (mem 1 E q e1).mpr ⟨fun i => (R E i _).mpr fun P =>
      P.bounded_mono232 ?_ ((R E₀ i _).mp (h1 i) P), h2⟩
    · refine ⟨⟨q, m⟩, funext fun j => ?_, rfl⟩
      have := reg E₀ j _ (h1 j)
      rw [h0, if_neg fun h => j.2 (congrArg Sigma.fst h).symm, sub_zero] at this
      exact ((Q j).val_eq_zero_iff hC ((Q j).bounded_mono232 zero_le_one this)).mpr this
    · rw [h0]
      split_ifs with h
      · subst h
        simp [E, show Q i = P from hQAlpha]
      · simp only [E, Finsupp.single_apply]
        split_ifs <;> omega
  have f1 := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  have f2 := Φ.finrank_range_add_finrank_ker
  rw [top, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_subtype] at f2
  simp only [dg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, nsmul_one] at rk
  rw [Finset.card_eq_one.mpr ⟨α.1, by ext; simp⟩, one_smul] at rk
  simp only [ne_eq] at f2
  omega

theorem pushforward_section_lift_holds : FunctionFieldInputs → ModelProperties → Approximation3 → SplitSectionDimension → TransitivityStatement → Assembly6.PushforwardSectionLift := by
  intro hC hK hF rr hAux L Ω F _ _ _ _ _ _ t hB hg X b S M hM x hx k hk
  refine ((hF L Ω F t hB hg X b S M hM).2.2.2.2 1 _ fun y hy => ?_).2 ?_
  · rwa [not_not.mp fun h => hy (Finsupp.single_eq_of_ne h)]
  have h1 := twice_finrank_single_pole_le hC hK.skel rr S (hAux L Ω F t hB hg X b S M hM) _ hx k hk (M.push (Finsupp.single x k))
    fun i P => (M.push_eq_genericFiber _ i P).trans (Finsupp.sum_single_index (ite_self _))
  have h2 := hC.degreeMul Ω F X ((1 : ℤ) • X.K + Finsupp.single x k)
  rw [Divisor2.degree_add3, Divisor2.degree_zsmul, hC.degreeAdd, Divisor2.indexWeight, Finsupp.sum_single_index rfl] at h2
  rw [hK.degree L Ω F t hB X b S M hM.pre] at h1
  rw [Frame.R]
  omega

end ArithmeticCore.ValuedFunctionFields.Assembly6
