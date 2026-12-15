/- Reading edition
Establishes distance estimates for lattice maps and extends a dense correspondence to a
map preserving valuations and binary meets.
-/

module

public import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory

namespace ValuedLattice
variable {L L' L'' : Type*} [Lattice L] [ValuedLattice L] [Lattice L'] [ValuedLattice L'] [Lattice L'']
  [ValuedLattice L'']

private theorem eq_of_dist_le_every_pos {a b : L} (h : ∀ ε > 0, dist2 a b ≤ ε) : a = b :=
  letI := metricSpace2 (L := L); eq_of_forall_dist_le h

private theorem dist_inf_inf_le2 (a b c d : L) : dist2 (a ⊓ b) (c ⊓ d) ≤ dist2 a c + dist2 b d := by
  linarith [dist_sup_inf_le_add a c b d, valDist_nonneg (a ⊔ b) (c ⊔ d)]

theorem dist_le_of_val_sub_le {f : L → L'} (hf : Monotone f)
    (hWitness : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    dist2 (f a) (f b) ≤ dist2 a b := by
  unfold dist2
  linarith [val_mono (le_inf (hf inf_le_left) (hf inf_le_right) : f (a ⊓ b) ≤ f a ⊓ f b),
    val_mono (sup_le (hf le_sup_left) (hf le_sup_right) : f a ⊔ f b ≤ f (a ⊔ b)),
    hWitness (a ⊔ b) (a ⊓ b) (inf_le_left.trans le_sup_left)]

theorem eq_of_agree_on_dense {s : Set L} (dense : ∀ a, a ∈ valClosure s) {f g : L → L'}
    (hf : ∀ a b, dist2 (f a) (f b) ≤ dist2 a b)
    (hg : ∀ a b, dist2 (g a) (g b) ≤ dist2 a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine eq_of_dist_le_every_pos fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (by positivity)
  linarith [valDist_triangle (f a) (f b) (g a), hf a b, (h b hb).symm ▸ hg b a, valDist_comm b a]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b'))
  (dense : ∀ a, a ∈ valClosure {b | ∃ b', P b b'})
include val_eq inf

theorem dist_eq_of_related {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') :
    dist2 a' b' = dist2 a b := by
  rw [dist_eq_val_sub_two_inf, dist_eq_val_sub_two_inf, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem exists_dist_le_for_related_points (a : L) : ∃ c : L', ∀ x x', P x x' → dist2 c x' ≤ dist2 a x := by
  choose y hy hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose y' hy using hy
  have ht : Tendsto (fun n : ℕ => dist2 a (y n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => valDist_nonneg _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_limit_of_cauchy y' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨k, fun m hm n hn => by
      linarith [dist_eq_of_related val_eq inf (hy m) (hy n), hk m hm, hk n hn,
        valDist_triangle (y m) a (y n), valDist_comm (y m) a]⟩
  refine ⟨c, fun x x' hxx => ?_⟩
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds ((hc.add ht).add_const (dist2 a x))
    fun n => by linarith [valDist_triangle c (y' n) x', valDist_comm c (y' n), valDist_triangle (y n) a x,
      dist_eq_of_related    val_eq inf (hy n) hxx, valDist_comm (y n) a]

theorem reduction_baseChange : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using exists_dist_le_for_related_points val_eq inf dense
  refine ⟨f, fun a a' h => ?_, fun a => ?_, fun a b => ?_⟩
  · exact eq_of_valDist_eq_zero (le_antisymm (by simpa [valDist_self] using hf a a a' h) (valDist_nonneg _ _))
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 2) (by positivity)
    rw [Real.dist_eq]
    linarith [val_eq hx ▸ abs_val_sub_le_valDist (f a) x', abs_sub_le (val (f a)) (val x) (val a),
      abs_val_sub_le_valDist x a, hf a x x' hx, valDist_comm x a]
  · refine eq_of_dist_le_every_pos fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, hby⟩ := dense b (ε / 4) (by positivity)
    linarith [hf (a ⊓ b) _ _ (inf hx hy), dist_inf_inf_le2 a b x y, hf a x x' hx, hf b y y' hy,
      dist_inf_inf_le2 (f a) (f b) x' y', valDist_triangle (f (a ⊓ b)) (x' ⊓ y') (f a ⊓ f b),
      valDist_comm (x' ⊓ y') (f a ⊓ f b)]
end Extend
end ValuedLattice

end AuxiliaryTheory
