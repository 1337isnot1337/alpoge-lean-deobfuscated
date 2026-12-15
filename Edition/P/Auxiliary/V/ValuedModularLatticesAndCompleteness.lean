/- Reading edition
Develops lattices with a strictly monotone modular valuation, proving modularity, the
induced metric and its completeness, existence of suprema and infima, closures, interval
sublattices and continuity of directed suprema.
-/

module

public import P.Auxiliary.M.ModularValuedLatticeClasses
import P.Auxiliary.G.GridCornerDistributivity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace ValuedLattice
variable {L : Type*} [Lattice L] [ValuedLattice L]
theorem isModularLattice_of_valuation : IsModularLattice L := ⟨fun {x} y {z} h => by
  have l : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)
  have e₁ := val_sup_add_val_inf2 (x ⊔ y) z
  have e₂ := val_sup_add_val_inf2 y z
  have e₃ := val_sup_add_val_inf2 x (y ⊓ z)
  have e₄ := val_sup_add_val_inf2 x y
  rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at e₁
  rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at e₃
  exact (l.eq_or_lt.resolve_right fun c => (strict c).not_ge (by linarith)).ge⟩
instance (priority := 100) instIsModularLattice : IsModularLattice L := isModularLattice_of_valuation
theorem val_mono {a b : L} (h : a ≤ b) : val a ≤ val b := strict.monotone h
theorem eq_of_le_of_val_le {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_or_lt.resolve_right fun l => (strict l).not_ge h'
theorem rel_nonneg (a b : L) : 0 ≤ rel a b := sub_nonneg.2 (val_mono inf_le_left)
theorem rel_eq_val_sup_sub (a b : L) : rel a b = val (a ⊔ b) - val b := by rw [rel]; linarith [val_sup_add_val_inf2 a b]
theorem rel_eq_zero_of_le {a b : L} (h : a ≤ b) : rel a b = 0 := by rw [rel, inf_eq_left.2 h, sub_self]
theorem le_of_rel_nonpos {a b : L} (h : rel a b ≤ 0) : a ≤ b :=
  inf_eq_left.1 (eq_of_le_of_val_le inf_le_left (sub_nonpos.1 h))
theorem rel_mono_left {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [rel_eq_val_sup_sub, rel_eq_val_sup_sub]; exact sub_le_sub_right (val_mono (sup_le_sup_right h b)) _
theorem rel_anti_right (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b :=
  sub_le_sub_left (val_mono (inf_le_inf_left a h)) _
theorem rel_inf_le (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  have := rel_mono_left (inf_le_left : a ⊓ c ≤ a) b
  rwa [rel, show a ⊓ c ⊓ b = a ⊓ c ⊓ (b ⊓ c) by ac_rfl] at this
theorem rel_sup_le (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  have := rel_anti_right a (le_sup_left : b ≤ b ⊔ c)
  rwa [rel_eq_val_sup_sub, show a ⊔ (b ⊔ c) = a ⊔ c ⊔ (b ⊔ c) by ac_rfl, ← rel_eq_val_sup_sub] at this
theorem rel_triangle (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have h₁ := rel_inf_le b c a
  have h₂ := val_mono (show b ⊓ a ⊓ (c ⊓ a) ≤ a ⊓ c from le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans inf_le_left))
  simp only [rel, inf_comm b a] at *
  linarith
theorem rel_sup_left_le2 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  have h := rel_triangle (a ⊔ a') (b ⊔ a') b
  have h₁ := rel_sup_le a b a'
  have h₂ := rel_sup_le a' b b
  rw [sup_idem, sup_comm a' b] at h₂
  linarith
theorem rel_inf_right_le2 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  have h := rel_triangle a (a ⊓ b') (b ⊓ b')
  have h₁ := rel_inf_le a b b'
  have h₂ := rel_inf_le a b' a
  rw [inf_idem, inf_comm b' a] at h₂
  linarith
theorem valDist_eq_rel_add_rel (a b : L) : dist2 a b = rel a b + rel b a := by
  rw [rel_eq_val_sup_sub a b, rel, dist2, inf_comm b a]; ring
theorem valDist_nonneg (a b : L) : 0 ≤ dist2 a b := sub_nonneg.2 (val_mono inf_le_sup)
theorem valDist_of_le {a b : L} (h : a ≤ b) : dist2 a b = val b - val a := by rw [dist2, sup_eq_right.2 h, inf_eq_left.2 h]
theorem val_sub_eq_rel_sub (a b : L) : val a - val b = rel a b - rel b a := by rw [rel, rel, inf_comm]; ring
theorem abs_val_sub_le_valDist (a b : L) : |val a - val b| ≤ dist2 a b := by
  rw [valDist_eq_rel_add_rel, val_sub_eq_rel_sub, abs_le]; constructor <;> linarith [rel_nonneg a b, rel_nonneg b a]
theorem valDist_sup_le (a b c : L) : dist2 (a ⊔ c) (b ⊔ c) ≤ dist2 a b := by
  rw [valDist_eq_rel_add_rel, valDist_eq_rel_add_rel]; exact add_le_add (rel_sup_le ..) (rel_sup_le ..)
theorem valDist_inf_le (a b c : L) : dist2 (a ⊓ c) (b ⊓ c) ≤ dist2 a b := by
  rw [valDist_eq_rel_add_rel, valDist_eq_rel_add_rel]; exact add_le_add (rel_inf_le ..) (rel_inf_le ..)
theorem rel_map_le {L' : Type*} [Lattice L'] [ValuedLattice L'] {f : L → L'} (hf : Monotone f)
    (hWitness : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  rw [rel, rel, hWitness, ← hWitness (a ⊓ b)]; exact sub_le_sub_left (val_mono (hf.map_inf_le a b)) _
theorem valDist_map_le {L' : Type*} [Lattice L'] [ValuedLattice L'] {f : L → L'} (hf : Monotone f)
    (hWitness : ∀ a, val (f a) = val a) (a b : L) : dist2 (f a) (f b) ≤ dist2 a b := by
  rw [valDist_eq_rel_add_rel, valDist_eq_rel_add_rel]; exact add_le_add (rel_map_le hf hWitness a b) (rel_map_le hf hWitness b a)
theorem valDist_self (a : L) : dist2 a a = 0 := by simp [dist2]
theorem valDist_comm (a b : L) : dist2 a b = dist2 b a := by rw [dist2, dist2, sup_comm, inf_comm]
theorem valDist_triangle (a b c : L) : dist2 a c ≤ dist2 a b + dist2 b c := by
  simp only [valDist_eq_rel_add_rel]; linarith [rel_triangle a b c, rel_triangle c b a]
theorem eq_of_valDist_eq_zero {a b : L} (h : dist2 a b = 0) : a = b := by
  rw [valDist_eq_rel_add_rel] at h
  exact le_antisymm (le_of_rel_nonpos (by linarith [rel_nonneg b a])) (le_of_rel_nonpos (by linarith [rel_nonneg a b]))
@[reducible] def toMetricSpace2 : MetricSpace L where
  dist := dist2
  dist_self := valDist_self
  dist_comm := valDist_comm
  dist_triangle := valDist_triangle
  eq_of_dist_eq_zero := eq_of_valDist_eq_zero
private theorem rel_of_ge {a b : L} (h : b ≤ a) : rel a b = val a - val b := by rw [rel, inf_eq_right.2 h]
private theorem rel_le_valDist (a b : L) : rel a b ≤ dist2 a b := by linarith [valDist_eq_rel_add_rel a b, rel_nonneg b a]
private theorem exists_lub_directed_aux {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) : ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  set M := sSup (val '' s)
  obtain ⟨u, -, -, hu, hus⟩ := hM.exists_seq_monotone_tendsto (ne.image val)
  choose a has_transfer hau using hus
  obtain rfl : u = fun n => val (a n) := funext fun n => (hau n).symm
  have hc : ∀ n, ∃ e ∈ s, partialSups a n ≤ e := fun n => by
    induction n with
    | zero => exact ⟨a 0, has_transfer 0, (partialSups_zero a).le⟩
    | succ n ih =>
      obtain ⟨e, he, hle⟩ := ih
      obtain ⟨e', hNextWitness, h₁, h₂⟩ := hs e he _ (has_transfer (n + 1))
      exact ⟨e', hNextWitness, (partialSups_add_one a n).le.trans (sup_le (hle.trans h₁) h₂)⟩
  have hcM : ∀ n, val (partialSups a n) ≤ M := fun n => by
    obtain ⟨e, he, hle⟩ := hc n
    exact (val_mono hle).trans (hM.1 ⟨e, he, rfl⟩)
  obtain ⟨b, hcb, hlim⟩ := up (partialSups a) (partialSups a).monotone ⟨M, Set.forall_mem_range.2 hcM⟩
  have hab : ∀ n, a n ≤ b := fun n => (le_partialSups a n).trans (hcb n)
  have hValEqMax : val b = M := le_antisymm (le_of_tendsto' hlim hcM) (le_of_tendsto' hu fun n => val_mono (hab n))
  have h0 : Tendsto (fun n => M - val (a n)) atTop (𝓝 0) := by simpa using hu.const_sub M
  refine ⟨b, ⟨fun x hx => le_of_rel_nonpos (ge_of_tendsto' h0 fun n => ?_),
    fun y hy => le_of_rel_nonpos (ge_of_tendsto' h0 fun n => ?_)⟩, hValEqMax ▸ hM⟩
  · obtain ⟨e, he, h₁, h₂⟩ := hs x hx _ (has_transfer n)
    calc rel x b ≤ rel e (a n) := (rel_anti_right x (hab n)).trans (rel_mono_left h₁ _)
      _ ≤ M - val (a n) := (rel_of_ge h₂).le.trans (sub_le_sub_right (hM.1 ⟨e, he, rfl⟩) _)
  · exact (rel_anti_right b (hy (has_transfer n))).trans (by rw [rel_of_ge (hab n), hValEqMax])
private theorem exists_lub_of_geometric (u : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (u (k + 1)) (u k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range u) b ∧ val b ≤ val (u 0) + 2 * ε := by
  have hc : ∀ k, val (partialSups u k) ≤ val (u 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := (rel_anti_right (u (k + 1)) (le_partialSups u k)).trans (h k)
      rw [rel_eq_val_sup_sub, sup_comm, ← partialSups_add_one] at h₁
      rw [pow_succ]
      linarith
  have hUpperBound7 : val (u 0) + 2 * ε ∈ upperBounds (val '' Set.range (partialSups u)) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hc k).trans (sub_le_self _ (by positivity))
  obtain ⟨b, hb, hWitness⟩ := exists_lub_directed_aux (partialSups u).monotone.directed_le.directedOn_range
    (Set.range_nonempty _) ⟨_, hUpperBound7⟩
  refine ⟨b, ?_, hWitness.2 hUpperBound7⟩
  rwa [IsLUB, upperBounds_range_partialSups] at hb
private theorem exists_limit_of_fast_cauchy (u : ℕ → L) (h : ∀ N n m, N ≤ n → N ≤ m → dist2 (u n) (u m) < (1 / 2) ^ N) :
    ∃ x, Tendsto (fun n => dist2 (u n) x) atTop (𝓝 0) := by
  have hb : ∀ n, ∃ b, IsLUB (Set.range fun k => u (n + k)) b ∧ val b ≤ val (u n) + 2 * (1 / 2) ^ n := fun n =>
    exists_lub_of_geometric _ (by positivity) fun k =>
      (rel_le_valDist ..).trans ((h (n + k) _ _ (by omega) le_rfl).le.trans_eq (pow_add ..))
  choose b hb hWitness using hb
  have hUpperBound7 : ∀ n, u n ≤ b n := fun n => (hb n).1 ⟨0, rfl⟩
  have anti : Antitone b := antitone_nat_of_succ_le fun n => (hb (n + 1)).2 <| by
    rintro _ ⟨k, rfl⟩
    exact (hb n).1 ⟨k + 1, congrArg u (by omega)⟩
  have bdd : BddBelow (Set.range fun n => val (b n)) := ⟨val (u 0) - 1, Set.forall_mem_range.2 fun n => by
    have h₁ := (abs_le.1 ((abs_val_sub_le_valDist (u 0) (u n)).trans (h 0 0 n le_rfl n.zero_le).le)).2
    linarith [val_mono (hUpperBound7 n)]⟩
  obtain ⟨x, hx, hlim⟩ := down b anti bdd
  have h0 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n + (val (b n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).add (hlim.sub_const (val x))
  refine ⟨x, squeeze_zero (fun n => valDist_nonneg ..) (fun n => ?_) h0⟩
  have h₁ := valDist_triangle (u n) (b n) x
  rw [valDist_of_le (hUpperBound7 n), valDist_comm (b n), valDist_of_le (hx n)] at h₁
  linarith [hWitness n]
theorem importedComplete : @CompleteSpace L (toMetricSpace2 (L := L)).toUniformSpace := by
  let := toMetricSpace2 (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (fun n => by positivity)
    fun u hu => ?_
  obtain ⟨x, hx⟩ := exists_limit_of_fast_cauchy u hu
  exact ⟨x, tendsto_iff_dist_tendsto_zero.2 hx⟩
theorem exists_lub_directed {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty) (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := exists_lub_directed_aux hs ne hb
@[reducible] private def dualValuation : ValuedLattice Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  val_sup_add_val_inf2 a b := by
    rw [ofDual_sup, ofDual_inf]
    linarith [val_sup_add_val_inf2 (OrderDual.ofDual a) (OrderDual.ofDual b)]
  strict _ _ h := neg_lt_neg (strict (L := L) h)
  up a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := down (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => neg_le.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
  down a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := up (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => le_neg.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
theorem exists_glb_codirected {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty) (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨b, hb, hWitness⟩ := @exists_lub_directed Lᵒᵈ _ dualValuation s hs ne
    ⟨-C, Set.forall_mem_image.2 fun a ha => neg_le_neg (hC ⟨a, ha, rfl⟩)⟩
  refine ⟨b, hb, Set.forall_mem_image.2 fun a ha => val_mono (L := L) (hb.1 ha), fun c hc => ?_⟩
  exact neg_le_neg_iff.1 (hWitness.2 (Set.forall_mem_image.2 fun a ha => neg_le_neg (hc ⟨a, ha, rfl⟩)))
theorem exists_limit_of_cauchy (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, dist2 (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => dist2 (a n) b) atTop (𝓝 0) := by
  let := toMetricSpace2 (L := L)
  have := importedComplete (L := L)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (u := a) (Metric.cauchySeq_iff.2 h)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.1 hb⟩
theorem le_of_tendsto_of_le {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => dist2 (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => dist2 (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine le_of_rel_nonpos (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  have h₁ := rel_triangle x (a i) y
  have h₂ := (rel_mono_left hi y).trans (rel_le_valDist ..)
  linarith [rel_le_valDist x (a i), valDist_comm x (a i)]
theorem exists_isLUB2 [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  have mono : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := exists_lub_directed mono.directed_le.directedOn_range (Set.range_nonempty _)
    ⟨val (⊤ : L), Set.forall_mem_image.2 fun _ _ => val_mono le_top⟩
  refine ⟨b, fun a ha => hb.1 ⟨{⟨a, ha⟩}, Finset.sup_singleton⟩, fun c hc => hb.2 ?_⟩
  exact Set.forall_mem_range.2 fun t => Finset.sup_le fun a _ => hc a.2
theorem exists_isGLB [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b :=
  @exists_isLUB2 Lᵒᵈ _ dualValuation _ s
def valClosure (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, dist2 a b < ε}
theorem subset_valClosure (s : Set L) : s ⊆ valClosure s := fun a ha ε hε => ⟨a, ha, by rwa [valDist_self]⟩
theorem valClosure_idem (s : Set L) : valClosure (valClosure s) = valClosure s := by
  refine (subset_valClosure _).antisymm' fun a ha ε hε => ?_
  obtain ⟨b, hb, hab⟩ := ha _ (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb _ (half_pos hε)
  exact ⟨c, hc, by linarith [valDist_triangle a b c]⟩
theorem supClosed_valClosure {s : Set L} (h : SupClosed s) : SupClosed (valClosure s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := valDist_sup_le b b' a'
  rw [sup_comm b, sup_comm b'] at h₃
  linarith [valDist_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), valDist_sup_le a a' b]
theorem infClosed_valClosure {s : Set L} (h : InfClosed s) : InfClosed (valClosure s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := valDist_inf_le b b' a'
  rw [inf_comm b, inf_comm b'] at h₃
  linarith [valDist_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), valDist_inf_le a a' b]
end ValuedLattice

namespace CompleteValuedLattice
@[reducible] def toCompleteValued (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : ValuedLattice L] (h : val (⊥ : L) = 0) :
    CompleteValuedLattice L where
  __ := i
  __ := j
  sSup s := (ValuedLattice.exists_isLUB2 s).choose
  sInf s := (ValuedLattice.exists_isGLB s).choose
  isLUB_sSup s := (ValuedLattice.exists_isLUB2 s).choose_spec
  isGLB_sInf s := (ValuedLattice.exists_isGLB s).choose_spec
  toValuedLattice := v
  val_bot := h
variable {L : Type*} [CompleteValuedLattice L]
theorem val_nonneg (a : L) : 0 ≤ val a := val_bot (L := L) ▸ ValuedLattice.val_mono bot_le
theorem val_le_total (a : L) : val a ≤ mass2 L := ValuedLattice.val_mono le_top
theorem total_nonneg : 0 ≤ mass2 L := val_nonneg ⊤
theorem eq_bot_of_val_nonpos {a : L} (h : val a ≤ 0) : a = ⊥ := (ValuedLattice.eq_of_le_of_val_le bot_le (by rwa [val_bot])).symm
theorem eq_top_of_total_le {a : L} (h : mass2 L ≤ val a) : a = ⊤ := ValuedLattice.eq_of_le_of_val_le le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem isLUB_val_iSup (h : Directed (· ≤ ·) a) : IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hWitness⟩ := ValuedLattice.exists_lub_directed h.directedOn_range (Set.range_nonempty a)
    ⟨mass2 L, Set.forall_mem_image.2 fun x _ => val_le_total x⟩
  rwa [hb.unique isLUB_iSup, ← Set.range_comp] at hWitness
theorem isGLB_val_iInf (h : Directed (· ≥ ·) a) : IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, hWitness⟩ := ValuedLattice.exists_glb_codirected h.directedOn_range (Set.range_nonempty a)
    ⟨0, Set.forall_mem_image.2 fun x _ => val_nonneg x⟩
  rwa [hb.unique isGLB_iInf, ← Set.range_comp] at hWitness
omit [Nonempty ι] in
private theorem le_zero_of_le_mul_glb {g : ι → ℝ} (hg : IsGLB (Set.range g) 0) {r C : ℝ} (h : ∀ i, r ≤ C * g i) :
    r ≤ 0 := by
  have hC : 0 < |C| + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨i, rfl⟩, h₀, hi⟩ := hg.exists_between (div_pos hε hC)
  have h₁ := (lt_div_iff₀ hC).1 hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) h₀]
private theorem map_iSup_directed_aux {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hWitness : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  have hl := isLUB_val_iSup h
  have hg : IsGLB (Set.range fun i => val (⨆ i, a i) - val (a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_comm.1 (hc ⟨i, rfl⟩))]⟩
  refine (ValuedLattice.eq_of_le_of_val_le hf.le_map_iSup (sub_nonpos.1 (le_zero_of_le_mul_glb hg (C := C) fun i => ?_))).symm
  exact (sub_le_sub_left (ValuedLattice.val_mono (le_iSup (fun i => f (a i)) i)) _).trans (hWitness _ _ (le_iSup a i))
private theorem map_iInf_directed_aux {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hWitness : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  have hl := isGLB_val_iInf h
  have hg : IsGLB (Set.range fun i => val (a i) - val (⨅ i, a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_iff_add_le'.1 (hc ⟨i, rfl⟩))]⟩
  refine ValuedLattice.eq_of_le_of_val_le hf.map_iInf_le (sub_nonpos.1 (le_zero_of_le_mul_glb hg (C := C) fun i => ?_))
  exact (sub_le_sub_right (ValuedLattice.val_mono (iInf_le (fun i => f (a i)) i)) _).trans (hWitness _ _ (iInf_le a i))
theorem inf_iSup_directed (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i := by
  refine map_iSup_directed_aux (f := fun x => b ⊓ x) (fun _ _ hxy => inf_le_inf_left b hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ValuedLattice.rel_inf_le x y b
  rw [ValuedLattice.rel_of_ge (inf_le_inf_right b hxy), ValuedLattice.rel_of_ge hxy, inf_comm x, inf_comm y] at h₁
  rwa [one_mul]
theorem sup_iInf_directed (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i := by
  refine map_iInf_directed_aux (f := fun x => b ⊔ x) (fun _ _ hxy => sup_le_sup_left hxy b) (C := 1) (fun x y hxy => ?_) h
  have h₁ := ValuedLattice.rel_sup_le x y b
  rw [ValuedLattice.rel_of_ge (sup_le_sup_right hxy b), ValuedLattice.rel_of_ge hxy, sup_comm x, sup_comm y] at h₁
  rwa [one_mul]
theorem map_iSup_directed {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hWitness : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := map_iSup_directed_aux hf hWitness h
theorem map_iInf_directed {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hWitness : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := map_iInf_directed_aux hf hWitness h
end Directed
theorem tendsto_val_iSup {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Monotone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => ValuedLattice.val_mono (h hij)) (isLUB_val_iSup h.directed_le)
theorem tendsto_val_iInf {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Antitone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => ValuedLattice.val_mono (h hij)) (isGLB_val_iInf h.directed_ge)
theorem exists_finset_val_iSup_lt {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  have mono : Monotone fun s : Finset ι => s.sup a := fun _ _ h => Finset.sup_mono h
  have hle : ⨆ i, a i ≤ ⨆ s : Finset ι, s.sup a := iSup_le fun i => le_iSup_of_le {i} Finset.sup_singleton.ge
  obtain ⟨_, ⟨s, rfl⟩, hs, -⟩ := (isLUB_val_iSup mono.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨s, by linarith [ValuedLattice.val_mono hle]⟩
theorem exists_finset_val_iInf_lt {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  have anti : Antitone fun s : Finset ι => s.inf a := fun _ _ h => Finset.inf_mono h
  have hle : ⨅ s : Finset ι, s.inf a ≤ ⨅ i, a i := le_iInf fun i => iInf_le_of_le {i} Finset.inf_singleton.le
  obtain ⟨_, ⟨s, rfl⟩, -, hs⟩ := (isGLB_val_iInf anti.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨s, by linarith [ValuedLattice.val_mono hle]⟩
theorem exists_upper_limit_Icc {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩, le_iSup fun n => (c n).1,
    (tendsto_val_iSup (a := fun n => (c n).1) h).sub_const _⟩
theorem exists_lower_limit_Icc {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩, iInf_le fun n => (c n).1,
    (tendsto_val_iInf (a := fun n => (c n).1) h).sub_const _⟩
@[reducible] def intervalValuation (b a : L) : ValuedLattice (Set.Icc b a) where
  val c := val c.1 - val b
  val_sup_add_val_inf2 c d := by
    have := ValuedLattice.val_sup_add_val_inf2 c.1 d.1
    change val (c.1 ⊔ d.1) - _ + (val (c.1 ⊓ d.1) - _) = _
    linarith
  strict _ _ h := sub_lt_sub_right (ValuedLattice.strict (L := L) h) _
  up c h _ := exists_upper_limit_Icc c h
  down c h _ := exists_lower_limit_Icc c h
instance instIccValued (b a : L) [Fact (b ≤ a)] : CompleteValuedLattice (Set.Icc b a) :=
  @toCompleteValued (Set.Icc b a) _ _ (intervalValuation b a) (sub_self (val b))
theorem val_Icc {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end CompleteValuedLattice

theorem sup_inf_sup_antitone_prod {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
    {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := UltraproductLattice.sup_inf_sup_eq_prod_sup hx hy s t

end AuxiliaryTheory
