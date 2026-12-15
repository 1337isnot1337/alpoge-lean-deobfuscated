/- Reading edition
Symmetrizes the relative distance between subobjects into a pseudo-extended metric,
characterizes convergent and Cauchy sequences, proves continuity of map, comap, meet and
join, and derives completeness from monotone limit hypotheses.
-/

module

public import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.MeasuredSystem2
universe u

variable {R : Type} [CommRing R] {M : MeasuredSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem valDist_triangle (A B C : M.toSubmoduleModel.Sub ι) :
    M.rel A C + M.rel C A ≤ M.rel A B + M.rel B A + (M.rel B C + M.rel C B) :=
  calc M.rel A C + M.rel C A ≤ (M.rel A B + M.rel B C) + (M.rel C B + M.rel B A) :=
        add_le_add (rel_triangle M A B C) (rel_triangle M C B A)
    _ = M.rel A B + M.rel B A + (M.rel B C + M.rel C B) := by ring

scoped instance submoduleEMetricSpace : PseudoEMetricSpace (M.toSubmoduleModel.Sub ι) where
  edist A B := M.rel A B + M.rel B A
  edist_self A := by
    show M.rel A A + M.rel A A = 0
    simp [rel_self]
  edist_comm A B := add_comm _ _
  edist_triangle := valDist_triangle

theorem edist_eq_rel_add_rel (A B : M.toSubmoduleModel.Sub ι) : edist A B = M.rel A B + M.rel B A := rfl
theorem rel_le_edist (A B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ edist A B := le_self_add
theorem rel_le_edist_swap (A B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ edist B A := le_add_self

theorem tendsto_iff_rel_add_rel {α : Type*} {l : Filter α} {A : α → M.toSubmoduleModel.Sub ι} {B : M.toSubmoduleModel.Sub ι} :
    Tendsto A l (𝓝 B) ↔ Tendsto (fun x => M.rel (A x) B + M.rel B (A x)) l (𝓝 0) :=
  tendsto_iff_edist_tendsto_0

theorem cauchySeq_iff_rel_le {A : ℕ → M.toSubmoduleModel.Sub ι} :
    CauchySeq A ↔ ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε := by
  rw [EMetric.cauchySeq_iff]
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := h ε hε
    exact ⟨k, fun m hm n hn => (rel_le_edist _ _).trans (hk m hm n hn).le⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hDeltaLtEps⟩ := exists_between hε
    obtain ⟨k, hk⟩ := h _ (ENNReal.half_pos hδ.ne')
    exact ⟨k, fun m hm n hn => ((add_le_add (hk m hm n hn) (hk n hn m hm)).trans
      (ENNReal.add_halves δ).le).trans_lt hDeltaLtEps⟩

theorem tendsto_unique_of_strict {N : StrictMeasuredSystem.{u} R} {α : Type*} {l : Filter α} [l.NeBot] {A : α → N.toSubmoduleModel.Sub ι}
    {B C : N.toSubmoduleModel.Sub ι} (hB : Tendsto A l (𝓝 B)) (hC : Tendsto A l (𝓝 C)) : B = C := by
  have h := add_eq_zero.1 (EMetric.inseparable_iff.1 (tendsto_nhds_unique_inseparable hB hC))
  exact le_antisymm (N.strict h.1) (N.strict h.2)

theorem continuous_rel : Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => M.rel p.1 p.2 := by
  refine continuous_of_le_add_edist 2 ENNReal.ofNat_ne_top fun p q => ?_
  show M.rel p.1 p.2 ≤ M.rel q.1 q.2 + 2 * edist p q
  rw [Prod.edist_eq, two_mul]
  calc M.rel p.1 p.2 ≤ M.rel p.1 q.1 + M.rel q.1 q.2 + M.rel q.2 p.2 :=
        (rel_triangle M _ q.2 _).trans (add_le_add (rel_triangle M _ _ _) le_rfl)
    _ = M.rel q.1 q.2 + (M.rel p.1 q.1 + M.rel q.2 p.2) := by ring
    _ ≤ _ := add_le_add le_rfl (add_le_add ((rel_le_edist _ _).trans (le_max_left _ _))
        ((rel_le_edist_swap _ _).trans (le_max_right _ _)))

theorem continuous_of_rel_le {f : M.toSubmoduleModel.Sub ι → M.toSubmoduleModel.Sub κ}
    (h : ∀ A B, M.rel (f A) (f B) ≤ M.rel A B) : Continuous f :=
  (LipschitzWith.of_edist_le fun A B =>
    show M.rel (f A) (f B) + M.rel (f B) (f A) ≤ M.rel A B + M.rel B A
    from add_le_add (h A B) (h B A)).continuous

theorem continuous_of_rel_le_add {f : M.toSubmoduleModel.Sub ι → M.toSubmoduleModel.Sub ι → M.toSubmoduleModel.Sub ι}
    (h : ∀ A A' B B', M.rel (f A B) (f A' B') ≤ M.rel A A' + M.rel B B') :
    Continuous fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => f p.1 p.2 := by
  have hL : LipschitzWith 2 fun p : M.toSubmoduleModel.Sub ι × M.toSubmoduleModel.Sub ι => f p.1 p.2 := fun p q => by
    rw [Prod.edist_eq, ENNReal.coe_ofNat, two_mul]
    calc edist (f p.1 p.2) (f q.1 q.2)
          = M.rel (f p.1 p.2) (f q.1 q.2) + M.rel (f q.1 q.2) (f p.1 p.2) := rfl
      _ ≤ (M.rel p.1 q.1 + M.rel p.2 q.2) + (M.rel q.1 p.1 + M.rel q.2 p.2) :=
          add_le_add (h _ _ _ _) (h _ _ _ _)
      _ = edist p.1 q.1 + edist p.2 q.2 := by simp only [edist_eq_rel_add_rel]; ring
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_right _ _)
  exact hL.continuous

section Tendsto
variable {α : Type*} {l : Filter α} {A A' : α → M.toSubmoduleModel.Sub ι} {S S' : M.toSubmoduleModel.Sub ι}
  {B : α → M.toSubmoduleModel.Sub κ} {T : M.toSubmoduleModel.Sub κ}
theorem tendsto_rel (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => M.rel (A x) (A' x)) l (𝓝 (M.rel S S')) :=
  (continuous_rel.tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_map2 (t : Matrix κ ι R) (h : Tendsto A l (𝓝 S)) :
    Tendsto (fun x => (A x).map t) l (𝓝 (S.map t)) :=
  ((continuous_of_rel_le (rel_map_le M t)).tendsto S).comp h
theorem tendsto_comap2 (t : Matrix κ ι R) (h : Tendsto B l (𝓝 T)) :
    Tendsto (fun x => (B x).comap2 t) l (𝓝 (T.comap2 t)) :=
  ((continuous_of_rel_le (rel_comap_le M t)).tendsto T).comp h
theorem tendsto_val_inf_apply (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊓ A' x) l (𝓝 (S ⊓ S')) :=
  ((continuous_of_rel_le_add (f := fun X Y : M.toSubmoduleModel.Sub ι => X ⊓ Y)
    fun X X' Y Y' => rel_inf_le_add M X X' Y Y').tendsto (S, S')).comp (h.prodMk_nhds h')
theorem tendsto_sup (h : Tendsto A l (𝓝 S)) (h' : Tendsto A' l (𝓝 S')) :
    Tendsto (fun x => A x ⊔ A' x) l (𝓝 (S ⊔ S')) := by
  rw [AuxiliaryTheory.MeasuredSystem2.tendsto_iff_rel_add_rel] at h h' ⊢
  refine tendsto_nhds_bot_mono' (by simpa using h.add h') fun x => ?_
  calc _ ≤ (M.rel (A x) S + M.rel (A' x) S') + (M.rel S (A x) + M.rel S' (A' x)) :=
        add_le_add (rel_sup_le_add M _ _ _ _) (rel_sup_le_add M _ _ _ _)
    _ = _ := by ring
end Tendsto

private theorem exists_limit_of_tsum_edist_ne_top (hM : M.Complete2) (u : ℕ → M.toSubmoduleModel.Sub ι)
    (h : ∑' j, edist (u j) (u (j + 1)) ≠ ∞) : ∃ E, Tendsto u atTop (𝓝 E) := by
  set s : ℕ → ℝ≥0∞ := fun j => edist (u j) (u (j + 1))
  set T : ℕ → ℝ≥0∞ := fun n => ∑' k, s (k + n)
  have hTailTendstoZero : Tendsto T atTop (𝓝 0) := ENNReal.tendsto_sum_nat_add s h
  have hTfin (n : ℕ) : T n ≠ ∞ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective n) s)
  have hRelSuccLe (j : ℕ) : M.rel (u (j + 1)) (u j) ≤ s j := rel_le_edist_swap _ _
  have hRelToSuccLe (j : ℕ) : M.rel (u j) (u (j + 1)) ≤ s j := rel_le_edist _ _
  obtain ⟨P, hP0, hPs⟩ : ∃ P : ℕ → ℕ → M.toSubmoduleModel.Sub ι, (∀ n, P n 0 = u n) ∧
      ∀ n m, P n (m + 1) = P n m ⊔ u (n + (m + 1)) :=
    ⟨fun n m => Nat.rec (motive := fun _ => M.toSubmoduleModel.Sub ι) (u n) (fun k X => X ⊔ u (n + (k + 1))) m,
      fun _ => rfl, fun _ _ => rfl⟩
  have hPMonotone : ∀ n, Monotone (P n) := fun n =>
    monotone_nat_of_le_succ fun m => by rw [hPs]; exact le_sup_left
  have hUAddLeP : ∀ n m, u (n + m) ≤ P n m := by
    rintro n (_ | m)
    · exact (hP0 n).ge
    · rw [hPs]; exact le_sup_right
  have hRelPToULeTail : ∀ n m, M.rel (P n m) (u n) ≤ T n := by
    intro n m
    have key : M.rel (P n m) (u n) ≤ ∑ i ∈ Finset.range m, s (i + n) := by
      induction m with
      | zero => simp [hP0, rel_self]
      | succ m ih =>
        rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range m, s (i + n))]
        refine (rel_triangle M _ (P n m) _).trans (add_le_add ?_ ih)
        rw [hPs, sup_comm, rel_sup_left]
        calc M.rel (u (n + (m + 1))) (P n m) ≤ M.rel (u (n + (m + 1))) (u (n + m)) :=
              rel_anti_right M _ (hUAddLeP n m)
          _ ≤ s (m + n) := by rw [add_comm m n]; exact hRelSuccLe (n + m)
    exact key.trans (ENNReal.sum_le_tsum _)
  choose D hDLe10 hPTendsto using fun n => hM.up (P n) (hPMonotone n)
    (ne_top_of_le_ne_top (hTfin n) (iSup_le fun m => by rw [hP0]; exact hRelPToULeTail n m))
  have hRelUToDZero : ∀ n k, M.rel (u (n + k)) (D n) = 0 := fun n k =>
    nonpos_iff_eq_zero.1 ((rel_triangle M _ (P n k) _).trans
      (by rw [M.rel_eq_zero_of_le (hUAddLeP n k), hDLe10 n k, add_zero]))
  have hRelLeT (n : ℕ) : M.rel (D n) (u n) ≤ T n := by
    simpa using ge_of_tendsto' ((hPTendsto n).add_const (T n)) fun m =>
      (rel_triangle M (D n) (P n m) (u n)).trans (add_le_add le_rfl (hRelPToULeTail n m))
  obtain ⟨F, hF0, hFs⟩ : ∃ F : ℕ → M.toSubmoduleModel.Sub ι, F 0 = D 0 ∧ ∀ n, F (n + 1) = F n ⊓ D (n + 1) :=
    ⟨fun n => Nat.rec (motive := fun _ => M.toSubmoduleModel.Sub ι) (D 0) (fun k X => X ⊓ D (k + 1)) n,
      rfl, fun _ => rfl⟩
  have hFAntitone : Antitone F := antitone_nat_of_succ_le fun n => by rw [hFs]; exact inf_le_left
  have hFLeD : ∀ n, F n ≤ D n := by
    rintro (_ | n)
    · exact hF0.le
    · rw [hFs]; exact inf_le_right
  have huF (m n : ℕ) (hn : m ≤ n) : M.rel (u n) (F m) = 0 := by
    induction m generalizing n with
    | zero => simpa [hF0] using hRelUToDZero 0 n
    | succ m ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      have key := rel_inf_le_add M (u (m + 1 + k)) (F m) (u (m + 1 + k)) (D (m + 1))
      rwa [inf_idem, ih _ (by omega), hRelUToDZero, add_zero, ← hFs, nonpos_iff_eq_zero] at key
  have hu0 : ∀ n, M.rel (u 0) (u n) ≤ ∑' j, s j := by
    intro n
    refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range n))
    induction n with
    | zero => simp [rel_self]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (rel_triangle M _ (u n) _).trans (add_le_add ih (hRelToSuccLe n))
  have hbound (n : ℕ) : M.rel (F 0) (F n) ≤ T 0 + ∑' j, s j := by
    refine (rel_triangle M _ (u n) _).trans ?_
    rw [hF0, huF n n le_rfl, add_zero]
    exact (rel_triangle M _ (u 0) _).trans (add_le_add (hRelLeT 0) (hu0 n))
  obtain ⟨E, hEDown, hEBound⟩ := hM.down F hFAntitone
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hTfin 0, h⟩) (iSup_le hbound))
  refine ⟨E, AuxiliaryTheory.MeasuredSystem2.tendsto_iff_rel_add_rel.2 ?_⟩
  refine tendsto_nhds_bot_mono' (by simpa using hEBound.add hTailTendstoZero) fun n => add_le_add ?_ ?_
  · exact (rel_triangle M _ (F n) _).trans (by rw [huF n n le_rfl, zero_add])
  · refine (rel_triangle M _ (F n) _).trans ?_
    rw [hEDown n, zero_add]
    exact (rel_mono_left M (hFLeD n) _).trans (hRelLeT n)

theorem submoduleCompleteSpace (hM : M.Complete2) : CompleteSpace (M.toSubmoduleModel.Sub ι) := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => 2⁻¹ ^ n)
    (fun n => ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) n) fun u hu => ?_
  refine exists_limit_of_tsum_edist_ne_top hM u (ne_top_of_le_ne_top ?_
    (ENNReal.tsum_le_tsum fun j => (hu j j (j + 1) le_rfl j.le_succ).le))
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.ofNat_ne_top

theorem exists_limit_of_cauchy (hM : M.Complete2) {A : ℕ → M.toSubmoduleModel.Sub ι} (hA : CauchySeq A) :
    ∃ B, Tendsto A atTop (𝓝 B) :=
  haveI := AuxiliaryTheory.MeasuredSystem2.submoduleCompleteSpace (ι := ι) hM
  cauchySeq_tendsto_of_complete hA

private theorem exists_le_add_of_iSup_ne_top {a : ℕ → ℝ≥0∞} (h : (⨆ n, a n) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k, ∀ m, a m ≤ ε + a k := by
  rcases eq_or_ne (⨆ n, a n) 0 with h0 | h0
  · exact ⟨0, fun m => (le_iSup a m).trans (h0.le.trans (zero_le))⟩
  · obtain ⟨k, hk⟩ := lt_iSup_iff.1 (ENNReal.sub_lt_self h h0 hε.ne')
    refine ⟨k, fun m => (le_iSup a m).trans ?_⟩
    rw [add_comm]
    exact tsub_le_iff_right.1 hk.le

theorem cauchySeq_of_monotone_bounded_rel {A : ℕ → M.toSubmoduleModel.Sub ι} (hA : Monotone A)
    (h : (⨆ n, M.rel (A n) (A 0)) ≠ ∞) : CauchySeq A := by
  refine AuxiliaryTheory.MeasuredSystem2.cauchySeq_iff_rel_le.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_le_add_of_iSup_ne_top h hε
  have hfin : M.rel (A k) (A 0) ≠ ∞ :=
    ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A n) (A 0)) k)
  refine ⟨k, fun m hm n hn => (rel_anti_right M _ (hA hn)).trans ?_⟩
  refine ENNReal.le_of_add_le_add_right hfin ?_
  rw [← M.rel_add (hA (Nat.zero_le k)) (hA hm)]
  exact hk m

theorem cauchySeq_of_antitone_bounded_rel {A : ℕ → M.toSubmoduleModel.Sub ι} (hA : Antitone A)
    (h : (⨆ n, M.rel (A 0) (A n)) ≠ ∞) : CauchySeq A := by
  refine AuxiliaryTheory.MeasuredSystem2.cauchySeq_iff_rel_le.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_le_add_of_iSup_ne_top h hε
  have hfin : M.rel (A 0) (A k) ≠ ∞ :=
    ne_top_of_le_ne_top h (le_iSup (fun n => M.rel (A 0) (A n)) k)
  refine ⟨k, fun m hm n hn => (rel_mono_left M (hA hm) _).trans ?_⟩
  refine ENNReal.le_of_add_le_add_left hfin ?_
  rw [← M.rel_add (hA hn) (hA (Nat.zero_le k)), add_comm]
  exact hk n

private theorem tendsto_zero_of_add_tendsto_zero {α : Type*} {l : Filter α} {a b : α → ℝ≥0∞}
    (h : Tendsto (fun x => a x + b x) l (𝓝 0)) : Tendsto a l (𝓝 0) ∧ Tendsto b l (𝓝 0) :=
  ⟨tendsto_nhds_bot_mono' h fun _ => le_self_add, tendsto_nhds_bot_mono' h fun _ => le_add_self⟩

theorem complete_of_cauchy_seq_tendsto
    (h : ∀ ι [Fintype ι] (A : ℕ → M.toSubmoduleModel.Sub ι), CauchySeq A → ∃ B, Tendsto A atTop (𝓝 B)) :
    M.Complete2 := by
  constructor
  · intro ι _ A hA hb
    obtain ⟨B, hB⟩ := h ι A (cauchySeq_of_monotone_bounded_rel hA hb)
    obtain ⟨h1, h2⟩ := tendsto_zero_of_add_tendsto_zero (AuxiliaryTheory.MeasuredSystem2.tendsto_iff_rel_add_rel.1 hB)
    refine ⟨B, fun n => nonpos_iff_eq_zero.1 (ge_of_tendsto h1 ?_), h2⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa [M.rel_eq_zero_of_le (hA hm)] using rel_triangle M (A n) (A m) B
  · intro ι _ A hA hb
    obtain ⟨B, hB⟩ := h ι A (cauchySeq_of_antitone_bounded_rel hA hb)
    obtain ⟨h1, h2⟩ := tendsto_zero_of_add_tendsto_zero (AuxiliaryTheory.MeasuredSystem2.tendsto_iff_rel_add_rel.1 hB)
    refine ⟨B, fun n => nonpos_iff_eq_zero.1 (ge_of_tendsto h2 ?_), h1⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    simpa [M.rel_eq_zero_of_le (hA hm)] using rel_triangle M B (A m) (A n)

end AuxiliaryTheory.MeasuredSystem2
