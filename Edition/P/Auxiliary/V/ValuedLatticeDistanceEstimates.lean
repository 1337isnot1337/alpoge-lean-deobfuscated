/- Reading edition
Proves inequalities relating the relative valuation and the lattice distance, transfers
distances along a correspondence, and constructs order-preserving valuation-preserving
maps from dense relations.
-/

module

public import P.Auxiliary.V.ValuedLatticeMapExtension

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory

namespace ValuedLattice
variable {L L' : Type*} [Lattice L] [ValuedLattice L] [Lattice L'] [ValuedLattice L']

theorem rel_le_dist2 (a b : L) : rel a b ≤ dist2 a b := by
  linarith [valDist_eq_rel_add_rel a b, rel_nonneg b a]

theorem rel_le_rel_add_dist (a b a' b' : L) : rel a b ≤ rel a' b' + dist2 a a' + dist2 b b' := by
  linarith [rel_triangle a a' b, rel_triangle a' b' b, rel_le_dist2 a a', rel_le_dist2 b' b,
    valDist_comm b' b]

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ valClosure {b | ∃ b', P b b'})
include short

theorem dist_le_of_related {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : dist2 a' b' ≤ dist2 a b := by
  linarith [valDist_eq_rel_add_rel a b, valDist_eq_rel_add_rel a' b', short ha hb, short hb ha]

include dense

theorem exists_dist_le_related (a : L) : ∃ c : L', ∀ x x', P x x' → dist2 c x' ≤ dist2 a x := by
  choose b hP hb using fun n : ℕ => dense a _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose b' hP using hP
  have hDistTendstoZero : Tendsto (fun n => dist2 a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => valDist_nonneg _ _) (fun n => (hb n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_limit_of_cauchy b' fun ε hε => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [dist_le_of_related short (hP m) (hP n), valDist_triangle (b m) a (b n), valDist_comm (b m) a, hb m,
      hb n, Nat.one_div_le_one_div (α := ℝ) hm, Nat.one_div_le_one_div (α := ℝ) hn]
  refine ⟨c, fun x x' hx =>
    ge_of_tendsto' (by simpa using (hc.add hDistTendstoZero).add_const (dist2 a x)) fun n => ?_⟩
  linarith [valDist_triangle c (b' n) x', valDist_comm c (b' n), dist_le_of_related short (hP n) hx,
    valDist_triangle (b n) a x, valDist_comm (b n) a]

theorem exists_monotone_extension (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose g hg using exists_dist_le_related short dense
  have hExistsApproxPair : ∀ a {ε : ℝ}, 0 < ε → ∃ x x', P x x' ∧ dist2 a x < ε ∧ dist2 (g a) x' < ε := fun a ε hε => by
    obtain ⟨x, ⟨x', hx⟩, h⟩ := dense a ε hε
    exact ⟨x, x', hx, h, (hg a x x' hx).trans_lt h⟩
  have hrel : ∀ a b, rel (g a) (g b) ≤ rel a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, x', hx, h1, h2⟩ := hExistsApproxPair a (by positivity : 0 < ε / 4)
    obtain ⟨y, y', hy, h3, h4⟩ := hExistsApproxPair b (by positivity : 0 < ε / 4)
    linarith [rel_le_rel_add_dist (g a) (g b) x' y', short hx hy, rel_le_rel_add_dist x y a b, valDist_comm x a,
      valDist_comm y b]
  have hValInvariant : ∀ a, val (g a) = val a := fun a => sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨x, x', hx, h1, h2⟩ := hExistsApproxPair a (by positivity : 0 < ε / 2)
      have e := abs_val_sub_le_valDist (g a) x'
      rw [val_eq hx] at e
      linarith [abs_sub_le (val (g a)) (val x) (val a), abs_sub_comm (val x) (val a),
        abs_val_sub_le_valDist a x]
  exact ⟨⟨g, fun a b h => le_of_rel_nonpos ((hrel a b).trans (rel_eq_zero_of_le h).le)⟩, fun a a' ha =>
    eq_of_valDist_eq_zero (le_antisymm ((hg a a a' ha).trans (valDist_self a).le) (valDist_nonneg _ _)), hValInvariant⟩
end Extend

theorem le_of_dense {s : Set L} (dense : ∀ a, a ∈ valClosure s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, dist2 a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c)
    (a : L) : f a ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hDeltaControl⟩ := hf a ε hε
  obtain ⟨b, hb, hab⟩ := dense a δ hδ
  linarith [hDeltaControl b hab, h b hb]

end ValuedLattice

namespace CompleteValuedLattice
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L']

theorem eq_sup_of_disjoint_val_le {f : L → L'} (hf : Monotone f) (hWitness : ∀ a, val (f a) = val a) {x a b : L}
    (ha : a ≤ x) (hb : b ≤ x) (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) :
    f x = f a ⊔ f b := by
  refine (ValuedLattice.eq_of_le_of_val_le (sup_le (hf ha) (hf hb)) ?_).symm
  have hm := ValuedLattice.val_sup_add_val_inf2 (f a) (f b)
  rw [disjoint_iff.mp ind, CompleteValuedLattice.val_bot] at hm
  linarith [hWitness a, hWitness b, hWitness x]

end CompleteValuedLattice

end AuxiliaryTheory
