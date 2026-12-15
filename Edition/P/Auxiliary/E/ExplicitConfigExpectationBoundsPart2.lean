/- Reading edition
Defines fiber-sum and synchronised configurations, computes pair weights and baselines,
and proves exponential upper bounds on their pair expectations, plus invariance under
reindexing and submultiplicativity over stacks.
-/

module

public import P.Auxiliary.L.LimitFormProductAndRowDominancePart2
public import P.Auxiliary.D.DeterministicConfigPushforwardPart3

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2
open Flat (halfSupportIntegral)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem scale_param_ex_le_exp {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → EuclideanPlane) (hG : 0 < G) {v : ℝ} (hWitness : halfSupportIntegral y ≤ v) :
    (WeightedTensor.scaleParameter M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  unfold WeightedTensor.ex
  split_ifs
  · positivity
  · rw [WeightedTensor.value_diagonal F M y]
    gcongr
    all_goals exact Real.log_natCast_nonneg _

theorem ex_shift (a : WeightedTensor) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  unfold WeightedTensor.ex
  change (if a.T = 0 then _ else _) = _
  split_ifs with h
  · rfl
  · rw [WeightedTensor.value_shift F a h c]

theorem pair_T_eq_sum (t u : Compatibility A) (z : ∀ v, (pair2 s t u).X v) :
    (pair2 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp [pair2, contract2, WeightedTensor.up, ite_mul, sum_ite_eq]

theorem pair_energy_eq_of_zero_weights {t u : Compatibility A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0)
    (z : ∀ v, (pair2 s t u).X v) :
    (pair2 s t u).UpperStack z = t.w0 + u.w0 - s * Real.log (Fintype.card A) := by
  rw [WeightedTensor.UpperStack, sum_eq_zero fun v _ => ?_]
  · simp only [pair2, contract2, WeightedTensor.up]; ring
  · rcases v with l | l
    exacts [ht l _, hu l _]

open Classical in
def fiberSumTensor (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : Compatibility M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  w0 := c

theorem fiberSumTensor_isDeterministic (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    IsDeterministic (fiberSumTensor M q c) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ _ h => if_neg h, fun _ _ => rfl⟩

private theorem pair_diagonal_refines_scale_param {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ)
    (q' : Q' → ℝ) (c c' : ℝ) : (pair2 s (fiberSumTensor M q c) (fiberSumTensor M q' c')).Reaches
      ((WeightedTensor.scaleParameter M (pair2 s (fiberSumTensor M q c) (fiberSumTensor M q' c')).y).up
        (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine WeightedTensor.Reaches.of_local_factorization id (fun _ => rfl) (fun _ _ => 1)
    (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
  · have D := fiberSumTensor_isDeterministic M q c
    have D' := fiberSumTensor_isDeterministic M q' c'
    rw [pair_T_eq_sum]
    simp only [WeightedTensor.up, WeightedTensor.scaleParameter, prod_const_one, one_mul]
    split_ifs with hz
    · set zNone : M := z (.inl none)
      rw [sum_eq_single zNone, show (fun l => z (.inl l)) = fun _ => zNone from
          funext fun l => hz (.inl l) (.inl none),
        show (fun l => z (.inr l)) = fun _ => zNone from funext fun l => hz (.inr l) (.inl none),
        D.one, D'.one, one_mul]
      · exact fun ω _ h => by
          rw [D.zero ω (fun l => z (.inl l)) fun e => h (congrFun e none).symm, zero_mul]
      · simp
    · refine sum_eq_zero fun ω _ => ?_
      by_cases h1 : (fun l => z (.inl l)) = fun _ => ω
      · by_cases h2 : (fun l => z (.inr l)) = fun _ => ω
        · exact (hz (by rintro (u | u) (v | v) <;> simp only [id, congrFun h1, congrFun h2])).elim
        · rw [D'.zero ω _ h2, mul_zero]
      · rw [D.zero ω _ h1, zero_mul]
  · rw [pair_energy_eq_of_zero_weights (t := fiberSumTensor M q c) (u := fiberSumTensor M q' c') (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [WeightedTensor.UpperStack, WeightedTensor.up, WeightedTensor.scaleParameter]
    exact le_rfl

private theorem mem_horizontal_segment {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : EuclideanPlane) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  obtain ⟨h0, h1⟩ := h
  rcases eq_or_lt_of_le (h0.trans h1) with hα | hα
  · obtain rfl : a = 0 := le_antisymm (h1.trans hα.symm.le) h0
    exact left_mem_segment ℝ _ _
  · refine ⟨1 - a / α, a / α, by rw [sub_nonneg, div_le_one hα]; exact h1,
      div_nonneg h0 hα.le, by ring, ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

theorem pair_diagonal_ex_le_exp_sq {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q']
    {q : Q → ℝ} {q' : Q' → ℝ} {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ)
    (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s) (hG : 0 < G) :
    (pair2 s (fiberSumTensor M q (-(γ / 2 * Real.log (Fintype.card M))))
        (fiberSumTensor M q' (-(α / 2 * Real.log (Fintype.card M))))).ex F G ≤
      Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  have hV : halfSupportIntegral (pair2 s (fiberSumTensor M q (-(γ / 2 * Real.log (Fintype.card M))))
      (fiberSumTensor M q' (-(α / 2 * Real.log (Fintype.card M))))).y ≤
      s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    set P : Fin 4 → EuclideanPlane := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
    have hS (i j) : segment ℝ (P i) (P j) ⊆ convexHull ℝ (Set.range P) :=
      segment_subset_convexHull ⟨i, rfl⟩ ⟨j, rfl⟩
    refine (halfSupport_mono_hull _ P fun v => ?_).trans ?_
    · rcases v with (_ | p) | (_ | p) <;> [convert hS 2 3 (mem_horizontal_segment ⟨le_rfl, hγ⟩ s) using 1;
        convert hS 2 3 (mem_horizontal_segment (hq p) s) using 1;
        convert hS 0 1 (mem_horizontal_segment ⟨le_rfl, hα⟩ 0) using 1;
        exact hS 0 1 (mem_horizontal_segment (hq' p) 0)] <;>
        ext i <;> fin_cases i <;> simp [pair2, contract2, fiberSumTensor, WeightedTensor.up]
    · rw [hP, halfSupport_trapezoid hα hγ hs.le]
      have h1 := (sqrt_sq_add_bounds (x := 0 - 0) hs).2
      have h2 := (sqrt_sq_add_bounds (x := α - γ) hs).2
      have h3 : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by
        field_simp; ring
      have h4 : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
      linarith
  refine (WeightedTensor.Reaches.ex_le F (pair_diagonal_refines_scale_param q q' _ _) hG).trans ?_
  rw [WeightedTensor.ex_up]
  refine (mul_le_mul_of_nonneg_left (scale_param_ex_le_exp F M _ hG hV) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

open Classical in
def syncConfig (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → EuclideanPlane) (c : ℝ) : Compatibility Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  w0 := c

private theorem half_support_integral_shift_le {V : Type} [Fintype V] (y : V → EuclideanPlane) (c : EuclideanPlane) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R) : halfSupportIntegral (fun v => y v + c) ≤ Real.pi * R := by
  rw [halfSupport_translate]
  refine (halfSupport_le_of_close y (fun _ => 0) hR fun v => ?_).trans ?_
  · rw [dist_zero_right]; exact h v
  · rw [halfSupport_const, zero_add]

theorem sync_config_d_norm_le {M Q : Type} [Fintype M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (l) : ‖(syncConfig M q c).d l‖ ≤ R := by
  rcases l with _ | p
  · simpa [syncConfig] using hR
  · exact hq p

theorem sync_pair_ex_le_exp {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → EuclideanPlane} {R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) :
    (pair2 s (syncConfig M q c) (syncConfig M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  classical
  have hd := sync_config_d_norm_le (M := M) hR hq c
  have h1 : halfSupportIntegral (fun l => (syncConfig M q c).d l + !₂[0, s]) ≤ Real.pi * R := half_support_integral_shift_le _ _ hR hd
  have h2 : halfSupportIntegral (syncConfig M q c).d ≤ Real.pi * R := by simpa using half_support_integral_shift_le _ 0 hR hd
  have hPairSpec : (pair2 s (syncConfig M q c) (syncConfig M q c)).Reaches
      (((WeightedTensor.scaleParameter M fun l => (syncConfig M q c).d l + !₂[0, s]).mul (WeightedTensor.scaleParameter M (syncConfig M q c).d)).up
        (2 * c)) := by
    refine WeightedTensor.Reaches.of_local_factorization id (fun _ => rfl) (fun _ _ => 1)
      (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
    · rw [pair_T_eq_sum, Fintype.sum_unique]
      simp only [prod_const_one, one_mul]
      rfl
    · rw [pair_energy_eq_of_zero_weights (t := syncConfig M q c) (u := syncConfig M q c) (fun _ _ => rfl) (fun _ _ => rfl), WeightedTensor.UpperStack,
        sum_eq_zero fun v _ => ?_]
      · simp [syncConfig, WeightedTensor.up, WeightedTensor.mul, WeightedTensor.scaleParameter] <;> linarith
      · rcases v <;> rfl
  refine (WeightedTensor.Reaches.ex_le F hPairSpec hG).trans ?_
  rw [WeightedTensor.ex_up, WeightedTensor.ex_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (scale_param_ex_le_exp F M _ hG h1) (scale_param_ex_le_exp F M _ hG h2)
    (WeightedTensor.ex_nonneg F G _) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem pair_comap_equiv_ex_eq (e : B ≃ A) (t u : Compatibility A) :
    (pair2 s (t.comap2 e) (u.comap2 e)).ex F G = (pair2 s t u).ex F G := by
  rw [← ex_unit_matrix_eq_pair F s G (t.comap2 e) (u.comap2 e), ← ex_unit_matrix_eq_pair F s G t u]
  exact ex_matrix_pair_comap_equiv F e s G (fun _ => t) (fun _ => u) 1

private theorem stack_succ_refines_mul {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, Compatibility (M i)}
    {ψ : ∀ i, M i → ∀ l, (e i).X l} (h : ∀ i, IsDeterministic (e i) (ψ i)) :
    (Compatibility.stack e).Reaches (((e 0).mul (Compatibility.stack fun i : Fin q => e i.succ)).comap2
      (Fin.consEquiv M).symm) := by
  refine refines_of_deterministic (IsDeterministic.stack h) ((IsDeterministic.mul (h 0) (IsDeterministic.stack fun i => h i.succ)).comap2 _) ?_ ?_
    (Fin.sum_univ_succ _).le
  · rintro ⟨i, l⟩
    right
    revert l
    exact Fin.cases (fun l => ⟨Sum.inl l, rfl⟩) (fun j l => ⟨Sum.inr ⟨j, l⟩, rfl⟩) i
  · rintro ⟨i, l⟩ β β' H
    revert l
    exact Fin.cases (fun l H => H (Sum.inl l) rfl) (fun j l H => H (Sum.inr ⟨j, l⟩) rfl) i

theorem stack_pair_ex_le_prod (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, Compatibility (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, IsDeterministic (t i) (ψ i)) (hu : ∀ i, IsDeterministic (u i) (ψ' i)) :
    (pair2 s (Compatibility.stack t) (Compatibility.stack u)).ex F G ≤ ∏ i, (pair2 s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    haveI : Nonempty (∀ i : Fin 0, M i) := ⟨fun i => i.elim0⟩
    have hp : ∀ {e : ∀ i, Compatibility (M i)} {φ : ∀ i, M i → ∀ l, (e i).X l},
        (∀ i, IsDeterministic (e i) (φ i)) → (Compatibility.stack e).Reaches (Compatibility.basis2 _) := fun h =>
      refines_of_deterministic (IsDeterministic.stack h) (IsDeterministic.basis2 _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [Compatibility.stack, Compatibility.basis2])
    rw [Fin.prod_univ_zero]
    exact (WeightedTensor.Reaches.ex_le F (pair_mono (hp ht) (hp hu)) hG).trans (ex_identity_pair_eq_one F hs G).le
  | succ q ih =>
    rw [Fin.prod_univ_succ]
    refine (WeightedTensor.Reaches.ex_le F (pair_mono (stack_succ_refines_mul ht) (stack_succ_refines_mul hu)) hG).trans ?_
    rw [pair_comap_equiv_ex_eq F (Fin.consEquiv M).symm, pair_ex_mul F s G]
    exact mul_le_mul_of_nonneg_left (ih (ht := fun i => ht i.succ) (hu := fun i => hu i.succ))
      (WeightedTensor.ex_nonneg F G _)

end AuxiliaryTheory.PlanarValuation.Transfer2
