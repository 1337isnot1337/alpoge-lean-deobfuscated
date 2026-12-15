/- Reading edition
Combines monotonicity of bounded repartitions, finite span estimates when raising a
divisor, and Riemann's inequality to prove finiteness of cohomology and the adelic
Riemann–Roch identity.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem mem_boundedRepartitions_iff (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (E : Divisor2 k F)
    (α : Place5 k F → F) : α ∈ boundedRepartitions E ↔ ∀ P : Place5 k F, P.OrderAtLeast3 (-(E P)) (α P) := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun P => P.upperTail_zero2 _
  | add x y _ _ hx hy => exact fun P => hA k F P _ _ _ (hx P) (hy P)
  | smul c x _ hx =>
    intro P
    have h := P.bounded_mul67 hM (P.ordGe_zero_algebraMap hC c) (hx P)
    rw [zero_add] at h
    simpa [Algebra.smul_def] using h

private theorem boundedRepartitions_mono {E E' : Divisor2 k F} (h : E ≤ E') : boundedRepartitions E ≤ boundedRepartitions E' :=
  Submodule.span_mono fun _ hα P => P.bounded_mono232 (by have := h P; omega) (hα P)

omit [IsCurveFunctionField k F] in
private theorem degree_nonneg_of_effective {D : Divisor2 k F} (h : 0 ≤ D) : 0 ≤ D.indexWeight := by
  unfold Divisor2.indexWeight Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using h P

omit [IsCurveFunctionField k F] in
private theorem degree_single_one2 (P : Place5 k F) : Divisor2.indexWeight (Finsupp.single P 1 : Divisor2 k F) = 1 := by
  unfold Divisor2.indexWeight
  exact Finsupp.sum_single_index rfl

private theorem bounded_add_single_le_span (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hV : subValUpperTailOne)
    (hP : existsUniformizer) (E : Divisor2 k F) (P : Place5 k F) :
    ∃ e : Place5 k F → F,
      boundedRepartitions (E + Finsupp.single P 1) ≤ boundedRepartitions E ⊔ Submodule.span k {e} := by
  have hz : P.order3 P.uniformizer5 = 1 := P.order_uniformizer hP
  have hParamNe : P.uniformizer5 ≠ 0 := P.uniformizer_ne_zero4 hP
  set e : Place5 k F → F := Pi.single P (P.uniformizer5 ^ (-(E P + 1))) with he
  refine ⟨e, ?_⟩
  rw [boundedRepartitions, Submodule.span_le]
  intro α hα
  have hAlphaTail : P.OrderAtLeast3 (-(E P + 1)) (α P) := by simpa using hα P
  have hParamTail : P.OrderAtLeast3 (E P + 1) (P.uniformizer5 ^ (E P + 1)) :=
    Or.inr (by rw [P.order_zpow2 hM hParamNe, hz, mul_one])
  have hParamInvTail : P.OrderAtLeast3 (-(E P + 1)) (P.uniformizer5 ^ (-(E P + 1))) :=
    Or.inr (by rw [P.order_zpow2 hM hParamNe, hz, mul_one])
  have h0 : P.OrderAtLeast3 0 (α P * P.uniformizer5 ^ (E P + 1)) := by simpa using P.bounded_mul67 hM hAlphaTail hParamTail
  have h1 := P.sub_val_upperTail hV h0
  set c := P.val (α P * P.uniformizer5 ^ (E P + 1))
  have hmem : α - c • e ∈ boundedRepartitions E := by
    rw [mem_boundedRepartitions_iff hM hA hC]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ]
      have heq : (α - c • e) P =
          (α P * P.uniformizer5 ^ (E P + 1) - algebraMap k F c) * P.uniformizer5 ^ (-(E P + 1)) := by
        rw [Pi.sub_apply, Pi.smul_apply, he, Pi.single_eq_same, Algebra.smul_def, sub_mul, mul_assoc,
          ← zpow_add₀ hParamNe, add_neg_cancel, zpow_zero, mul_one]
      rw [heq]
      have h2 := P.bounded_mul67 hM h1 hParamInvTail
      rwa [show (1 : ℤ) + -(E P + 1) = -(E P) by ring] at h2
    · have hAlphaQ : Q.OrderAtLeast3 (-((E + Finsupp.single P 1 : Divisor2 k F) Q)) (α Q) := hα Q
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hQ, add_zero] at hAlphaQ
      simpa [he, Pi.single_eq_of_ne hQ] using hAlphaQ
  have hsplit : α = (α - c • e) +
      c • e := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hmem
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private theorem bounded_le_span_finset (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hV : subValUpperTailOne)
    (hP : existsUniformizer) (n : ℕ) : ∀ E B : Divisor2 k F, E ≤ B → (B - E).indexWeight = n →
      ∃ s : Finset (Place5 k F → F), (s.card : ℤ) ≤ (B - E).indexWeight ∧
        boundedRepartitions B ≤ boundedRepartitions E ⊔ Submodule.span k (s : Set (Place5 k F → F)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E B hLe hDegLe87
  by_cases hBEq13 : B = E
  · subst hBEq13
    exact ⟨∅, by simp [Divisor2.indexWeight], le_sup_left⟩
  obtain ⟨P, hP'⟩ : ∃ P, E P < B P := by
    by_contra hno
    push Not at hno
    exact hBEq13 (Finsupp.ext fun Q => le_antisymm (hno Q) (hLe Q))
  have hAddSingleLe : E + Finsupp.single P 1 ≤ B := by
    intro Q
    rw [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · simpa using hLe Q
  have hDegreeSub : (B - (E + Finsupp.single P 1)).indexWeight = (B - E).indexWeight - 1 := by
    rw [Divisor2.degree_sub, Divisor2.degree_add3, degree_single_one2, Divisor2.degree_sub]; ring
  have hnn := degree_nonneg_of_effective (sub_nonneg.mpr hAddSingleLe)
  obtain ⟨s, hs, hle⟩ := ih (B - (E + Finsupp.single P 1)).indexWeight.toNat (by omega) _ B hAddSingleLe
    (by omega)
  obtain ⟨e, he⟩ := bounded_add_single_le_span hM hA hC hV hP E P
  refine ⟨insert e s, ?_, ?_⟩
  · have := Finset.card_insert_le e s
    have : ((insert e s).card : ℤ) ≤ s.card + 1 := by exact_mod_cast this
    omega
  · calc boundedRepartitions B ≤ boundedRepartitions (E + Finsupp.single P 1) ⊔ Submodule.span k (s : Set _) := hle
      _ ≤ (boundedRepartitions E ⊔ Submodule.span k {e}) ⊔ Submodule.span k (s : Set _) := sup_le_sup_right he _
      _ = boundedRepartitions E ⊔ Submodule.span k ((insert e s : Finset _) : Set (Place5 k F → F)) := by
        rw [Finset.coe_insert, Submodule.span_insert, sup_assoc]

private theorem exists_divisor_containing (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    {α : Place5 k F → F} (hα : α ∈ repartitionSpace k F) (B : Divisor2 k F) :
    ∃ B₁ : Divisor2 k F, B ≤ B₁ ∧ α ∈ boundedRepartitions B₁ := by
  induction hα using Submodule.span_induction with
  | mem x hx =>
    have hfin : (Function.support fun P : Place5 k F => max 0 (-(P.order3 (x P)))).Finite := by
      refine Set.Finite.subset hx fun P hP => ?_
      simp only [Function.mem_support] at hP
      show ¬ P.OrderAtLeast3 0 (x P)
      rintro (h | h)
      · rw [h, P.valuation_order_zero] at hP
        simp at hP
      · exact hP (max_eq_left (by omega))
    refine ⟨B ⊔ Divisor2.ofFunctionOrZero fun P : Place5 k F => max 0 (-(P.order3 (x P))), le_sup_left, ?_⟩
    rw [mem_boundedRepartitions_iff hM hA hC]
    intro P
    have hB : max 0 (-(P.order3 (x P))) ≤ (B ⊔ Divisor2.ofFunctionOrZero fun P : Place5 k F =>
        max 0 (-(P.order3 (x P)))) P := by
      rw [Finsupp.sup_apply, Divisor2.assemble_apply _ hfin]
      exact le_sup_right
    have := le_max_right 0 (-(P.order3 (x P)))
    exact Or.inr (by omega)
  | zero => exact ⟨B, le_rfl, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    obtain ⟨B₂, -, hy⟩ := hy
    exact ⟨B₁ ⊔ B₂, le_sup_of_le_left h₁,
      Submodule.add_mem _ (boundedRepartitions_mono le_sup_left hx) (boundedRepartitions_mono le_sup_right hy)⟩
  | smul c x _ hx =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    exact ⟨B₁, h₁, Submodule.smul_mem _ c hx⟩

private theorem finiteDimensional_quotient_of_le_sup {V : Type} [AddCommGroup V] [Module k V]
    {M N W : Submodule k V} [FiniteDimensional k W] (h : M ≤ N ⊔ W) :
    FiniteDimensional k (M ⧸ Submodule.comap M.subtype N) := by
  let f : M →ₗ[k] V ⧸ N := N.mkQ ∘ₗ M.subtype
  have hKerEq18 : LinearMap.ker f = Submodule.comap M.subtype N := by
    ext x
    simp [f, Submodule.Quotient.mk_eq_zero]
  have hr : LinearMap.range f ≤ W.map N.mkQ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h x.2)
    refine ⟨b, hb, ?_⟩
    have ha0 : N.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, ← hab,
      map_add, ha0, zero_add]
  have : FiniteDimensional k (LinearMap.range f) := Submodule.finiteDimensional_of_le hr
  exact LinearEquiv.finiteDimensional
    ((Submodule.quotEquivOfEq _ _ hKerEq18.symm).trans f.quotKerEquivRange).symm

private theorem mem_bounded_sup_diagonal (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hV : subValUpperTailOne)
    (hP : existsUniformizer) (hI : memRRSpaceIff) (hL : rrSpaceFiniteDim) {B B₁ : Divisor2 k F} (hBLe2 : B ≤ B₁)
    (hDegLe87 : (B₁ - B).indexWeight ≤ (Module.finrank k (riemannRochSpace2 k B₁) : ℤ) - Module.finrank k (riemannRochSpace2 k B))
    {α : Place5 k F → F} (hα : α ∈ boundedRepartitions B₁) : α ∈ boundedRepartitions B ⊔ diagonalSubmodule k F := by
  obtain ⟨s, hs, hle⟩ := bounded_le_span_finset hM hA hC hV hP _ B B₁ hBLe2
    (Int.toNat_of_nonneg (degree_nonneg_of_effective (sub_nonneg.mpr hBLe2))).symm
  let c : F →ₗ[k] (Place5 k F → F) := LinearMap.pi fun _ => LinearMap.id
  let T := (Submodule.span k (s : Set (Place5 k F → F))).map (boundedRepartitions B).mkQ
  have hT : ∀ x ∈ boundedRepartitions B₁, (boundedRepartitions B).mkQ x ∈ T := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hle hx)
    refine ⟨b, hb, ?_⟩
    have ha0 : (boundedRepartitions B).mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    rw [← hab, map_add, ha0, zero_add]
  have hMemIff : ∀ (D : Divisor2 k F) (f : F), c f ∈ boundedRepartitions D ↔ f ∈ riemannRochSpace2 k D := by
    intro D f
    rw [mem_boundedRepartitions_iff hM hA hC, hI k F]
    rfl
  let ψ : riemannRochSpace2 k B₁ →ₗ[k] (Place5 k F → F) ⧸ boundedRepartitions B := (boundedRepartitions B).mkQ ∘ₗ c ∘ₗ (riemannRochSpace2 k B₁).subtype
  have hrange : LinearMap.range ψ ≤ T := by
    rintro _ ⟨f, rfl⟩
    exact hT _ ((hMemIff B₁ f).mpr f.2)
  have := hL k F B₁
  have := hL k F B
  have hKerEq18 : (LinearMap.ker ψ).map (riemannRochSpace2 k B₁).subtype ≤ riemannRochSpace2 k B := by
    rintro _ ⟨f, hf, rfl⟩
    have hf' : (boundedRepartitions B).mkQ (c f) = 0 := hf
    exact (hMemIff B f).mp ((Submodule.Quotient.mk_eq_zero _).mp hf')
  have hFinrankLe := Submodule.finrank_mono hKerEq18
  rw [Submodule.finrank_map_subtype_eq] at hFinrankLe
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  have hFinrankLe2 : Module.finrank k T ≤ s.card :=
    (Submodule.finrank_map_le _ _).trans (finrank_span_finset_le_card s)
  have heq : LinearMap.range ψ = T := Submodule.eq_of_le_of_finrank_le hrange (by omega)
  obtain ⟨f, hf⟩ : (boundedRepartitions B).mkQ α ∈ LinearMap.range ψ := heq ▸ hT α hα
  have hdiff : α - c f ∈ boundedRepartitions B := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have : (boundedRepartitions B).mkQ (c f) = (boundedRepartitions B).mkQ α := hf
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at this
    rw [this, sub_self]
  have hsplit : α = (α - c f) + c f := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hdiff (LinearMap.mem_range_self c f)

theorem adelic_riemann_roch : AdelicRiemannRochStep := by
  intro hAI hAux hL hSecondAux _ hI _ hM hA hC _ hV hP k F _ _ _ _
  obtain ⟨γ, hγ⟩ := hAux k F
  obtain ⟨g, ⟨B₀, hB₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E : Divisor2 k F, z = E.indexWeight + 1 - Module.finrank k (riemannRochSpace2 k E))
    ⟨γ, by rintro _ ⟨E, rfl⟩; have := hγ E; omega⟩ ⟨_, 0, rfl⟩
  have hRiemannRoch : ∀ B, B₀ ≤ B → (Module.finrank k (riemannRochSpace2 k B) : ℤ) = B.indexWeight + 1 - g := by
    intro B hB
    have h1 := hSecondAux k F B₀ B hB
    have h2 := hmax _ ⟨B, rfl⟩
    rw [Divisor2.degree_sub] at h1
    omega
  have hRepartLe : ∀ B, B₀ ≤ B → repartitionSpace k F ≤ boundedRepartitions B ⊔ diagonalSubmodule k F := by
    intro B hB α hα
    obtain ⟨B₁, hBFirst, hα₁⟩ := exists_divisor_containing hM hA hC hα B
    refine mem_bounded_sup_diagonal hM hA hC hV hP hI hL hBFirst ?_ hα₁
    have := hRiemannRoch B hB
    have := hRiemannRoch B₁ (hB.trans hBFirst)
    rw [Divisor2.degree_sub]
    omega
  refine ⟨g, fun E => ?_⟩
  obtain ⟨s, -, hle⟩ := bounded_le_span_finset hM hA hC hV hP _ E (E ⊔ B₀) le_sup_left
    (Int.toNat_of_nonneg (degree_nonneg_of_effective (sub_nonneg.mpr le_sup_left))).symm
  have hfd : FiniteDimensional k (closureRing k E) := by
    have h : repartitionSpace k F ≤ (boundedRepartitions E ⊔ diagonalSubmodule k F) ⊔ Submodule.span k (s : Set (Place5 k F → F)) :=
      (hRepartLe _ le_sup_right).trans (sup_le (hle.trans (sup_le_sup_right le_sup_left _))
        (le_sup_right.trans le_sup_left))
    exact finiteDimensional_quotient_of_le_sup h
  refine ⟨hfd, ?_⟩
  obtain ⟨-, hidx⟩ := hAI k F E (E ⊔ B₀) le_sup_left hfd
  have hIndexZero : cohomologyDim k (E ⊔ B₀) = 0 := by
    unfold cohomologyDim
    have htop := Submodule.comap_subtype_eq_top.mpr (hRepartLe (E ⊔ B₀) le_sup_right)
    have : Subsingleton (closureRing k (E ⊔ B₀)) := ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with | _ a =>
      induction b using Submodule.Quotient.induction_on with | _ b =>
      rw [Submodule.Quotient.eq, htop]
      exact Submodule.mem_top⟩
    exact Module.finrank_zero_of_subsingleton
  have := hRiemannRoch (E ⊔ B₀) le_sup_right
  rw [Divisor2.degree_sub, hIndexZero] at hidx
  push_cast at hidx
  omega

end ArithmeticCore.ValuedFunctionFields
