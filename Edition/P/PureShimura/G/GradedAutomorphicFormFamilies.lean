/- Reading edition
Defines families of automorphic forms of equal positive weight, proves forms are closed
under products and powers, and shows a family without common zeros exists.
-/

import P.PureShimura.P.PartnerHeightAndEmbeddingStatements
import P.PureShimura.P.ProductDecompositionOfPeriodData

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords.GradedForms
open Set PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace
open PureShimura2.EntrywiseAnalyticAt (Control)

variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {k l : ℕ} {f g : Vec2 D.n ℝ → ℂ}
variable (Γ k f) in
def IsBoundedModularForm : Prop := f ∈ hFinMod D ∧ AutomorphyHypothesis D Γ k f ∧ Control D k f
theorem IsBoundedModularForm.mul (a : IsBoundedModularForm Γ k f) (b : IsBoundedModularForm Γ l g) : IsBoundedModularForm Γ (k + l) (f * g) := by
  obtain ⟨C, c⟩ := isLinearApproach_iff_bounded.1 a.2.2
  obtain ⟨C', c'⟩ := isLinearApproach_iff_bounded.1 b.2.2
  refine ⟨mul_mem a.1 b.1, fun γ u y v => ?_, isLinearApproach_iff_bounded.2 ⟨C * C', fun y v => ?_⟩⟩
  · rw [Pi.mul_apply, a.2.1 γ u y v, b.2.1 γ u y v, Pi.mul_apply, pow_add, mul_mul_mul_comm]
  rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem IsBoundedModularForm.pow (a : IsBoundedModularForm Γ k f) (n : ℕ) : IsBoundedModularForm Γ (k * n) (f ^ n) := by
  induction n with
  | zero => exact ⟨pow_mem a.1 0, fun _ _ _ _ => by simp, 1, fun _ _ => by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul a
variable (Γ) in
structure StructuralData where
  k : ℕ
  ι : Type
  [fin : Finite ι]
  u : ι → Vec2 D.n ℝ → ℂ
  pos : 0 < k
  finite_top : ∀ i, IsBoundedModularForm Γ k (u i)
attribute [instance] StructuralData.fin
def StructuralData.NoCommonZero (F : StructuralData Γ) : Prop := ∀ y ∈ D.X, ∃ i, F.u i y ≠ 0
theorem exists_family (v : Environment) (s : PoincareSeriesConvergence) (ar : IsArithmeticSubgroup D.L D.y₀ Γ) : ∃ F : StructuralData Γ, F.NoCommonZero := by
  have h := grading_rep v ar
  obtain ⟨_, ⟨F, rfl⟩, m⟩ := h.n.wf (range fun F : StructuralData Γ => {x ∈ D.X | ∀ f ∈ range F.u, f x = 0})
    ⟨_, ⟨1, Empty, Empty.elim, one_pos, fun i => i.elim⟩, rfl⟩ (by
      rintro _ ⟨F, rfl⟩
      exact ⟨_, range_subset_iff.2 fun i => ⟨F.k, (F.finite_top i).1.1, (F.finite_top i).2⟩, rfl⟩)
  refine ⟨F, fun x u => by_contra fun n => ?_⟩
  obtain ⟨a, b⟩ := s D Γ h.g1
  obtain ⟨Q, -, e, e0, b⟩ := b x u
  obtain ⟨witness, hEventually⟩ := b _ (const_mem_holomorphic_growth 1)
  obtain ⟨j, hjNe3, c1, c2⟩ := ((Filter.eventually_gt_atTop 0).and ((hEventually one_ne_zero).and
    ((Filter.tendsto_id.const_mul_atTop' e0).eventually (a _ witness)))).exists
  have w := mul_pos e0 hjNe3
  refine pow_ne_zero F.k c1 ((m ⟨⟨F.k * (e * j), Option F.ι, fun o => o.elim (_ ^ F.k) fun i => F.u i ^ (e * j), mul_pos F.pos w, fun o => ?_⟩, rfl⟩
    (fun y t => ⟨t.1, forall_mem_range.2 fun i => pow_eq_zero_iff w.ne' |>.1 (t.2 _ ⟨some i, rfl⟩)⟩)
    ⟨u, forall_mem_range.2 fun i => by_contra fun z => n ⟨i, z⟩⟩).2 _ ⟨none, rfl⟩)
  cases o
  exacts [mul_comm F.k _ ▸ IsBoundedModularForm.pow ⟨c2.1, c2.2.1, c2.2.2.1⟩ _, (F.finite_top _).pow _]

theorem projective_chart_result_of_embedding : EmbeddingCoordinatesReduction := fun v s D Γ ar => by
  obtain ⟨E, e, h⟩ := posDef_succ_smul_sub_of_form_le D D
  obtain ⟨Δ, g, hDeltaG⟩ := exists_product_arithmetic_subgroup h v ar ar
  have b := grading_rep v hDeltaG
  have g1 := (grading_rep v ar).g1
  let Z : StructuralData Γ → Set (Vec2 E.n ℝ) := fun F => {z | ∃ x ∈ D.X, ∃ y ∈ D.X, z = hJT e x y ∧ ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y}
  have mZ : ∀ F x y, hJT e x y ∈ Z F → ∀ i j, F.u i x * F.u j y = F.u j x * F.u i y := fun F x y ⟨x', _, y', _, q, r⟩ => by
    obtain ⟨rfl, rfl⟩ := (append_mem_productSet_iff (Z := {x'}) (V := {y'})).1 ⟨x', rfl, y', rfl, q⟩
    exact r
  obtain ⟨_, ⟨F, ne, rfl⟩, m⟩ := b.n.wf (Z '' {F | F.NoCommonZero}) (Nonempty.image Z (exists_family v s ar)) (by
    rintro _ ⟨F, -, rfl⟩
    refine (b.cl _).2 ⟨Siegel4.FiniteIndexZilberPink.closed_iff2.2 ⟨fun _ ⟨x, s, y, t, k, _⟩ => k ▸ (concat_mem_domain_iff h x y).2 ⟨s, t⟩, fun p t n => ?_⟩,
      orbit_eq_saturation.2 fun γ m _ ⟨x, s, y, t, k, r⟩ => ?_⟩
    · obtain ⟨x, y, rfl⟩ := exists_concat_eq e p
      obtain ⟨i, j, n⟩ : ∃ i j, F.u i x * F.u j y ≠ F.u j x * F.u i y := by
        by_contra! z
        exact n ⟨x, ((concat_mem_domain_iff h x y).1 t).1, y, ((concat_mem_domain_iff h x y).1 t).2, rfl, z⟩
      refine ⟨_, (hFinMod E).sub_mem ((hFinMod E).mul_mem (growth_pullback_left h v.ch (F.finite_top i).1) (growth_pullback_right h v.ch (F.finite_top j).1))
        ((hFinMod E).mul_mem (growth_pullback_left h v.ch (F.finite_top j).1) (growth_pullback_right h v.ch (F.finite_top i).1)), ?_, fun _ ⟨x, _, y, _, k, r⟩ => ?_⟩
      · simpa only [Pi.sub_apply, Pi.mul_apply, concat_left_part, concat_right_part, sub_ne_zero] using n
      · simp only [k, Pi.sub_apply, Pi.mul_apply, concat_left_part, concat_right_part, r i j, sub_self]
    obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    refine ⟨_, arithmeticAction_mem_of_terms v.lv (g1 i) s, _, arithmeticAction_mem_of_terms v.lv (g1 j) t, k ▸ action_pair_concat _ _ _ _, fun p q => ?_⟩
    rw [(F.finite_top p).2.1 α i x s, (F.finite_top q).2.1 α i x s, (F.finite_top p).2.1 β j y t, (F.finite_top q).2.1 β j y t, mul_mul_mul_comm, r, mul_mul_mul_comm])
  obtain ⟨r, ⟨q⟩⟩ := Finite.exists_equiv_fin F.ι
  refine ⟨r, F.k, fun y i => F.u (q.symm i) y, ⟨fun i => ⟨(F.finite_top _).1, (F.finite_top _).2.1⟩, fun y u z => (ne y u).elim fun i n => n (by
    simpa using congrFun z (q i)), fun x s y t ⟨c, _, p⟩ => by_contra fun n => ?_⟩, fun i => (F.finite_top _).2.2⟩
  obtain ⟨f, hFMem, f1, f2⟩ := (v.hOrderAux D Γ g1).2.2 y t {x} (singleton_subset_iff.2 s) (finite_singleton x) n
  obtain ⟨l, hExponent⟩ := id hFMem
  let G : StructuralData Γ := ⟨F.k * l + F.k, Option F.ι × F.ι, fun o => (o.1.elim (f ^ F.k) fun i => F.u i ^ l) * F.u o.2, Nat.add_pos_right _ F.pos,
    fun ⟨o, j⟩ => IsBoundedModularForm.mul (by
      cases o
      exacts [mul_comm F.k l ▸ IsBoundedModularForm.pow ⟨(v.hOrderAux D Γ g1).1 hFMem, hExponent.2⟩ _, (F.finite_top _).pow _]) (F.finite_top j)⟩
  have nz : ∀ {i y}, F.u i y ≠ 0 → F.u i y ^ l * F.u i y ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ z) z
  have key := mZ G x y (m ⟨G, fun y u => (ne y u).elim fun i z => ⟨(some i, i), nz z⟩, rfl⟩ (fun _ ⟨x, s, y, t, k, w⟩ => ⟨x, s, y, t, k, fun i j => by
    obtain ⟨a, a0⟩ := ne x s
    obtain ⟨b, hBNonzero⟩ := ne y t
    have hDiagonalCrossMul : F.u a x ^ l * F.u a x * (F.u b y ^ l * F.u b y) = _ * (F.u a y ^ l * F.u a y) := w (some a, a) (some b, b)
    have hMixedCrossMul : F.u a x ^ l * F.u i x * (F.u a y ^ l * F.u j y) = F.u a x ^ l * F.u j x * (F.u a y ^ l * F.u i y) := w (some a, i) (some a, j)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero l a0) (left_ne_zero_of_mul (right_ne_zero_of_mul (hDiagonalCrossMul ▸ mul_ne_zero (nz a0) (nz hBNonzero))))) ?_
    rw [mul_mul_mul_comm, hMixedCrossMul, mul_mul_mul_comm]⟩) ⟨x, s, y, t, rfl, fun i j => by
    have p : ∀ i, F.u i y = c * F.u i x := fun i => by simpa using congrFun p (q i)
    rw [p i, p j]; ring⟩)
  obtain ⟨a, a0⟩ := ne x s
  obtain ⟨j, hjNe3⟩ := ne y t
  have w : F.u a x ^ l * F.u a x * (f y ^ F.k * F.u j y) = f x ^ F.k * F.u j x * _ := key (some a, a) (none, j)
  rw [f2 x rfl, zero_pow F.pos.ne', zero_mul, zero_mul] at w
  exact mul_ne_zero (nz a0) (mul_ne_zero (pow_ne_zero _ f1) hjNe3) w

end PureShimura2.FiniteCoords.GradedForms
