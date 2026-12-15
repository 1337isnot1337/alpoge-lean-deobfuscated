import RationalAbc.SelectionPotential
import RationalAbc.SelectionQueries

/-!
# The cost of passing through a factor

Transport from the tagged point to the origin costs at most 7 w ε.
Intersecting with the factor contributes at most 3 w ε more. Summing
the two relative ranks over the factors and paying for the source and
target potentials leaves at most 14 m w ε / N after division by N.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

-- Project 11 · P.M11847 · line 14
variable {T : RuleSystem} {s : LocalParameters} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

-- Project 11 · P.M11847 · lines 20–24
private theorem RankModel.cost_nonpos (L : RankModel T s m dp w ε)
    {r : Rule T.ι T.V} (hr : r ∈ T.rules) {f : Factor T.ι T.V} (hf : f ∈
        r.pl)
    {S S' : L.𝔏} (h : S ≤ S') : L.cost r f S S' ≤ 0 := by
  simpa [rel, inf_eq_left.mpr h] using L.cost_le r hr f hf S S'

-- Project 11 · P.M11847 · lines 31–81
theorem RankModel.transport (L : RankModel T s m dp w ε) (h : RuleSize T s m)
    (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) (r : Rule T.ι T.V) (hr : r ∈ T.rules)
    (f : Factor T.ι T.V) (hf : f ∈ r.pl) :
    L.cost r f (L.ev T true (.atom (.atPoint r.z {f.ϖ} r.θ)))
      (L.ev T false (.atom (.atPoint T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w *
          ε := by
  have hm := (show 1 ≤ m from h.wf.card.2.2.trans_le h.k)
  have hbudget : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : LatticeExpression (RankAtom T) := box T.dep s
  set O : LatticeExpression (RankAtom T) := margin T.dep s
  set Y : LatticeExpression (RankAtom T) := .atom (point T.dep s ((r.z, true) : Tagged T) {f.ϖ}
      r.θ)
  set Y' : LatticeExpression (RankAtom T) := .atom (point T.dep s (0 : Tagged T) {f.ϖ} (f.g +
      r.θ))
  have hsource : ((M ⊓ Y) ⊔ O).All
      (fun a => RankAtom.Bounded T m a ∧ RankAtom.Allowed T (some r.z) a) :=
    source_ok T s m h r.z {f.ϖ} r.θ
      ((rule_bounds T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have horigin : ((M ⊓ Y') ⊔ O).All
      (fun a => RankAtom.Bounded T m a ∧ RankAtom.Allowed T none a) :=
    small_ok T s m h (.atom (.atPoint T.o {f.ϖ} (f.g + r.θ)))
      ⟨((target_structure T h.wf r hr).2 f hf).2, h.wf.zero⟩
  have hsource_width : leafCount (M ⊓ Y) + leafCount O ≤ 7 * m ^ 2 * 1 :=
    leaves_up T s m h true (.atom (.atPoint r.z {f.ϖ} r.θ))
  have horigin_width : leafCount M + leafCount Y' + leafCount O ≤ 7 * m ^ 2 * 1 :=
    leaves_up T s m h false (.atom (.atPoint T.o {f.ϖ} (f.g + r.θ)))
  have hio_source := L.io_le hε (some r.z) (M ⊓ Y) O hsource.1 hsource.2 (by omega)
  have hio_origin := L.io_le hε none M Y' horigin.1.1 horigin.1.2 (by omega)
  have hcon : L.cost r f (Y.eval L.val) (Y'.eval L.val) ≤ ε :=
    L.con r hr f hf
  have split := L.cost_sup r hr f hf (M ⊓ Y) O
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.cost_inf r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have htarget := L.triangle r hr f hf (M.eval L.val ⊓ Y.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have htransport := L.triangle r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val)
    (Y'.eval L.val)
  have h1 := L.cost_nonpos hr hf (le_sup_right (a := M.eval L.val ⊓ Y'.eval L.val)
    (b := O.eval L.val))
  have h2 := L.cost_nonpos hr hf (le_sup_left (a := M.eval L.val ⊓ Y'.eval L.val)
    (b := O.eval L.val))
  have h3 := L.cost_nonpos hr hf
    (inf_le_left (a := M.eval L.val) (b := Y.eval L.val))
  have h4 := L.cost_nonpos hr hf
    (inf_le_right (a := M.eval L.val) (b := Y.eval L.val))
  simp only [eval_inf] at hio_source split
  have hεw : ε ≤ w * ε := by nlinarith
  change L.cost r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith

-- Project 11 · P.M24522 · lines 14–22
private theorem sum_plus_error {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

-- Project 11 · P.M24522 · lines 48–52
private theorem sum_mul {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

variable {threshold : T.V → ℝ}

-- Project 11 · P.M24522 · lines 141–184
variable (L : RankModel T s m dp w ε)

theorem factor_cost (hH : RuleSize T s m) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) {r : Rule T.ι T.V} (hr : r ∈ T.rules)
    {f : Factor T.ι T.V} (hf : f ∈ r.pl) (S : L.𝔏) :
    L.cost r f S (L.ev T false (r.K T.o)) ≤ dp r.z f.ϖ * (f.g * s.N) * (rel L.rank S (L.ev T false f.P) +
      rel L.rank S (L.ev T true (.atom (.atPoint r.z {f.ϖ} r.θ)))) + 10 * w * ε := by
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.atPoint T.o {f.ϖ} (f.g + r.θ)))
  set Y := L.ev T true (.atom (.atPoint r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, hparts⟩ := target_structure T hH.wf r hr
  obtain ⟨hP, hO⟩ := hparts f hf
  have hleaves : leafCount f.P ≤ T.k := ((rule_bounds T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hP_ok := small_ok T s m hH f.P hP
  have hO_ok := small_ok T s m hH (.atom (.atPoint T.o {f.ϖ} (f.g + r.θ))) ⟨hO, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have hwidth : leafCount (up T s false f.P) + leafCount (up T s false (.atom (.atPoint T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := leaves_up T s m hH false f.P
    have h2 := leaves_up T s m hH false (.atom (.atPoint T.o {f.ϖ} (f.g + r.θ)))
    have h3 : leafCount (LatticeExpression.atom (Constraint.atPoint T.o {f.ϖ} (f.g + r.θ)) : LatticeExpression (Constraint T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * leafCount f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (hleaves.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * leafCount f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.triangle r hr f hf S (P ⊓ O) K
  have e2 := L.cost_le r hr f hf (P ⊓ O) K
  have hmeet : P ⊓ O ≤ K := (target_parts T s L.val r).2 f hf
  rw [show rel L.rank (P ⊓ O) K = 0 by simp [rel, inf_eq_left.mpr hmeet], mul_zero] at e2
  have hsplit := L.cost_inf r hr f hf (up T s false f.P) (up T s false (.atom (.atPoint T.o {f.ϖ} (f.g + r.θ)))) S
  have htriangle := L.triangle r hr f hf S Y O
  have hcost_P := L.cost_le r hr f hf S P
  have hcost_Y := L.cost_le r hr f hf S Y
  have htransport : L.cost r f Y O ≤ 7 * w * ε :=
    L.transport hH hε hw r hr f hf
  have hio : L.io P O ≤ 3 * w * ε := L.io_le hε none _ _ hP_ok hO_ok hwidth
  change L.cost r f S (P ⊓ O) ≤ L.cost r f S P + L.cost r f S O + L.io P O at hsplit
  change L.io P O ≤ 3 * w * ε at hio
  change L.cost r f S K ≤ c * (rel L.rank S P + rel L.rank S Y) + 10 * w * ε
  rw [mul_add]
  linarith

-- Project 11 · P.M24522 · lines 186–268
theorem ideal_rule (hH : RuleSize T s m) (hl : ∀ r ∈ T.rules, 0 ≤ threshold r.z ∧ threshold r.z ≤ T.k) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w)
    {r : Rule T.ι T.V} (hr : r ∈ T.rules) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T false f.P) +
        rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T true (.atom (.atPoint r.z {f.ϖ} r.θ))))).sum +
        14 * (m : ℝ) * (w : ℝ) * ε / s.N := by
  obtain ⟨-, -, hsize, -, -, hlen, -⟩ := rule_bounds T hH.wf T.k le_rfl r hr
  have hN := s.N_pos
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.N_lower
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have hm : 1 ≤ m := by exact_mod_cast hm1
  have hkm := hH.k
  have hsource : (up T s true (sourceTest threshold r)).All (fun a => RankAtom.Bounded T m a ∧ RankAtom.Allowed T (some r.z) a) :=
    source_ok T s m hH r.z r.T _ (threshold_ok hH hl hr)
  have hK' : (up T s false (r.K T.o)).All (fun a => RankAtom.Bounded T m a ∧ RankAtom.Allowed T none a) :=
    small_ok T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have hsource_width : leafCount (up T s true (sourceTest threshold r)) ≤ 7 * m ^ 2 := by
    have h1 : leafCount (up T s true (sourceTest threshold r)) ≤ 7 * m ^ 2 * leafCount (sourceTest threshold r) :=
      leaves_up T s m hH true (sourceTest threshold r)
    simpa [sourceTest, leafCount] using h1
  have htarget_width : leafCount (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := leaves_up T s m hH false (r.K T.o)
    have h2 : leafCount (r.K T.o) ≤ m := hsize.trans hkm
    calc leafCount (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * leafCount (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have hsquare : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm (by norm_num)
  have hwidth : leafCount (up T s true (sourceTest threshold r)) + leafCount (up T s false (r.K T.o)) ≤ w := by omega
  have hcut : ((up T s true (sourceTest threshold r)).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (cutoff T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((box T.dep s : LatticeExpression (RankAtom T)).eval L.val ⊓ L.val (cutoff T.dep s r.ω r.γ)) ⊔
        (margin T.dep s : LatticeExpression (RankAtom T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (target_parts T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (up_le_box T s L.val true (sourceTest threshold r)) (up_le_box T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hbalance : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.cost r f (L.ev T true (sourceTest threshold r)) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true (sourceTest threshold r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.balance r hr _ _ (all_mono hsource fun _ h => h.1) (all_mono hK' fun _ h => h.1) (all_mono hsource fun _ h => h.2)
      (all_mono hK' fun _ h => h.2) hwidth
      (fun β => (up_le_box T s L.val true (sourceTest threshold r)).trans (box_le_single T s L.val β)) hcut
  have hTS : -((3 * (leafCount (up T s true (sourceTest threshold r)) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true (sourceTest threshold r)) :=
    L.potential_lower (some r.z) _ hsource ((Nat.le_add_right _ _).trans hwidth)
  have hTK : -((3 * (leafCount (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    L.potential_lower none _ hK' ((Nat.le_add_left _ _).trans hwidth)
  have hwidth_real : (leafCount (up T s true (sourceTest threshold r)) : ℝ) + leafCount (up T s false (r.K T.o)) ≤ w := by exact_mod_cast hwidth
  have hpot : -L.Ψ (some r.z) (L.ev T true (sourceTest threshold r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right hwidth_real hε
    nlinarith
  have hparts : (r.pl.map fun f => L.cost r f (L.ev T true (sourceTest threshold r)) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T false f.P) +
        rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T true (.atom (.atPoint r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sum_plus_error r.pl (fun f => L.cost r f (L.ev T true (sourceTest threshold r)) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T false f.P) +
        rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T true (.atom (.atPoint r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := factor_cost L hH hε hw hr hf (L.ev T true (sourceTest threshold r))
        linarith
    rwa [sum_mul] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sum_mul _ _ _
  rw [hC] at hbalance
  have hlength : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans hkm
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have herror : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right hlength hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have cancel_N : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, cancel_N]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      rel L.rank (L.ev T true (sourceTest threshold r)) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

end Selection

end RationalAbcReading.Preliminary
