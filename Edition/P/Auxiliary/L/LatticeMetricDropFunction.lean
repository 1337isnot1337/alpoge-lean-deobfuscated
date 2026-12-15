/- Reading edition
Defines the drop function from relative distance to shifted lattice elements, proves it is
nonnegative, antitone and eventually zero, builds bounded one-dimensional points, and
shows truncations converge in the metric.
-/

module
public import P.Auxiliary.S.SaturatedShiftStepIndex

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.BaseLattice
open SubmoduleModel SubmoduleModel.Sub Closed2
variable {T : Closed2} {n : T.toSubmoduleModel.Sub Unit}

theorem integrableOn_Ioi_of_antitone_zero {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have cover : Ioi (0 : ℝ) ⊆ Icc 0 (max a 0) ∪ Ioi (max a 0) := fun r hr => by
    rcases le_or_gt r (max a 0) with h' | h'
    exacts [.inl ⟨le_of_lt hr, h'⟩, .inr h']
  refine (IntegrableOn.union ((hf.antitoneOn _).integrableOn_isCompact isCompact_Icc) ?_).mono_set cover
  exact integrableOn_zero.congr_fun (fun r hr => (h r ((le_max_left _ _).trans (le_of_lt hr))).symm)
    measurableSet_Ioi

def drop (A B : T.toSubmoduleModel.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.scale2 (-r) B)).toReal

theorem drop_nonneg (A B : T.toSubmoduleModel.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem rel_shift_eq_drop (A B : T.L Unit) (r : ℝ) : ValuedLattice.rel A (ShiftValuedLattice.shift r B) = drop A.1 B.1 r := by
  rw [drop, T.tensorPowEqShift, neg_neg, MeasuredLattice.rel_eq_ofReal, ENNReal.toReal_ofReal (ValuedLattice.rel_nonneg _ _)]
  rfl

theorem pairing_eq_of_comparable (x x' : T.toMeasuredLattice.X) (r : ℝ) : ImportedChain.shiftOverlap x x' r = drop x.pt.1 x'.pt.1 r :=
  rel_shift_eq_drop x.pt x'.pt r

theorem base_val_eq_origin : (ShiftValuedLattice.base : T.L Unit).1 = T.o := Closed2.pow_unit T.o

variable {A A' B B' : T.toSubmoduleModel.Sub Unit}

theorem drop_zero2 (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, shift_zero (T.closure3 _ hB)]

theorem antitone_drop (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r r' h => by
  have le : T.scale2 (-r) B ≤ T.scale2 (-r') B := shift_antitone (neg_le_neg h) (T.closure3 _ hB)
  refine ENNReal.toReal_mono (MeasuredLattice.rel_ne_top (N := T.toMeasuredLattice) ⟨A, hA⟩ ⟨_, shift_mem_lattice (-r) hB⟩) ?_
  simpa only [T.rel_eq_zero_of_le le, add_zero] using T.rel_triangle A (T.scale2 (-r) B) (T.scale2 (-r') B)

theorem drop_eq_zero_of_bounds (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.scale2 (-a) T.o) (h' : T.scale2 b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have hC := T.closure3 _ base_mem_unit
  have e : T.scale2 (-r + b) T.o = T.scale2 (-r) (T.scale2 b T.o) := shift_add5 _ _ hC
  have le : A ≤ T.scale2 (-r) B := h.trans <| (shift_antitone (by linarith) hC).trans <| e.trans_le <|
    (shift_le_shift_iff _ (T.tensorPow_mem _ _ hC) (T.closure3 _ hB)).2 h'
  rw [drop, T.rel_eq_zero_of_le le, ENNReal.toReal_zero]

def trivialAbelianVariety (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.scale2 φ T.o ≤ n) (h' : n ≤ T.scale2 (-φ) T.o) : T.toMeasuredLattice.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.tensorPowEqShift (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((shift_zero (T.closure3 _ hn)).ge.trans (shift_antitone (neg_nonpos.2 hs) (T.closure3 _ hn))).trans this.le
  integrableShift := by
    simp only [rel_shift_eq_drop, base_val_eq_origin]
    exact integrableOn_Ioi_of_antitone_zero (antitone_drop hn base_mem_unit) (a := φ + 0) fun r =>
      drop_eq_zero_of_bounds base_mem_unit h' (shift_zero (T.closure3 _ base_mem_unit)).le
  integrablePt := by
    simp only [rel_shift_eq_drop, base_val_eq_origin]
    refine integrableOn_Ioi_of_antitone_zero (antitone_drop base_mem_unit hn) (a := 0 + φ) fun r => drop_eq_zero_of_bounds hn ?_ h
    rw [neg_zero, shift_zero (T.closure3 _ base_mem_unit)]

theorem rel_le_dist (x x' : T.toMeasuredLattice.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  have h := ImportedChain.dist_map_le x x'
  have rk : ShiftValuedLattice.rank (T.L Unit) = 1 := by
    show ((Fintype.card Unit : ℕ) : ℝ) = 1
    simp
  rw [rk, Real.sqrt_one, one_mul, ValuedLattice.valDist_eq_rel_add_rel] at h
  rw [MeasuredLattice.rel_eq_ofReal, ENNReal.toReal_ofReal (ValuedLattice.rel_nonneg _ _)]
  linarith [ValuedLattice.rel_nonneg x'.pt x.pt]

theorem dist_eq2 (x x' : T.toMeasuredLattice.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [ImportedChain.dist_eq_sqrt_shiftOverlap, pairing_eq_of_comparable]

theorem reduction_dist_sq_le_step_error_sum (x x' : T.toMeasuredLattice.X) {φ : ℝ} (h₁ : T.scale2 φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.scale2 (-φ) T.o)
    (h₁' : T.scale2 φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.scale2 (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ : 0 ≤ φ := nonneg_of_shift_le_shift (h₁.trans h₂)
  have hx := x.pt.2
  have hx' := x'.pt.2
  set g := fun r => drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r
  have anti : Antitone g := (antitone_drop hx hx').add (antitone_drop hx' hx)
  have zero : ∀ r, φ + φ ≤ r → g r = 0 := fun r hr => by
    simp only [g, drop_eq_zero_of_bounds hx' h₂ h₁' hr, drop_eq_zero_of_bounds hx h₂' h₁ hr, add_zero]
  have int := integrableOn_Ioi_of_antitone_zero anti zero
  have split : ∫ r in Ioi (0:ℝ), g r = ∫ r in (0:ℝ)..φ + φ, g r := by
    rw [intervalIntegral.integral_of_le (by linarith), ← Ioc_union_Ioi_eq_Ioi (by linarith : (0:ℝ) ≤ φ + φ),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (int.mono_set Ioc_subset_Ioi_self)
        (int.mono_set (Ioi_subset_Ioi (by linarith))),
      show ∫ r in Ioi (φ + φ), g r = 0 from setIntegral_eq_zero_of_forall_eq_zero fun r hr => zero r (le_of_lt hr),
      add_zero]
  have bound : ∫ r in (0:ℝ)..φ + φ, g r ≤ ∫ _ in (0:ℝ)..φ + φ, g 0 :=
    intervalIntegral.integral_mono_on (by linarith) anti.intervalIntegrable intervalIntegrable_const
      fun r hr => anti hr.1
  have hGZero : g 0 = (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal := by
    simp only [g, drop_zero2 hx', drop_zero2 hx]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hGZero] at bound
  have pos : 0 ≤ ∫ r in Ioi (0:ℝ), g r :=
    setIntegral_nonneg measurableSet_Ioi fun r _ => add_nonneg (drop_nonneg _ _ _) (drop_nonneg _ _ _)
  rw [dist_eq2, Real.sq_sqrt (mul_nonneg zero_le_two pos), split]
  nlinarith [bound]

def trunc (x : T.toMeasuredLattice.X) (φ : ℕ) : T.toMeasuredLattice.X :=
  trivialAbelianVariety (n := x.pt.1 ⊓ T.scale2 (-(φ : ℝ)) T.o ⊔ T.scale2 φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (shift_mem_lattice _ base_mem_unit)) (shift_mem_lattice _ base_mem_unit)) le_sup_right
    (sup_le inf_le_right (shift_antitone (neg_le_self φ.cast_nonneg) (T.closure3 _ base_mem_unit)))

theorem trunc_val (x : T.toMeasuredLattice.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.scale2 (-(φ : ℝ)) T.o ⊔ T.scale2 φ T.o := rfl

theorem tendsto_rel_trunc (x : T.toMeasuredLattice.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have tails := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  simp only [Closed2.pow_unit] at tails
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tails (fun _ => bot_le) fun φ => ?_
  simp only [Function.comp_apply, trunc_val]
  rw [add_comm]
  generalize T.scale2 (-(φ : ℝ)) T.o = P
  generalize T.scale2 (φ : ℝ) T.o = Q
  generalize x.pt.1 = X
  refine add_le_add ((T.rel_triangle X (X ⊓ P) _).trans ?_) ((T.rel_triangle _ (Q ⊔ X) X).trans ?_)
  · rw [T.rel_eq_zero_of_le le_sup_left, add_zero]
    simpa only [inf_idem, inf_comm P] using T.rel_inf_le X P X
  · rw [T.rel_eq_zero_of_le (sup_le (inf_le_left.trans le_sup_right) le_sup_left), zero_add]
    simpa only [sup_idem] using T.rel_sup_le Q X X

theorem drop_trunc_le (x : T.toMeasuredLattice.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have hC := T.closure3 _ base_mem_unit
  let O : T.L Unit := ⟨T.o, base_mem_unit⟩
  let P : T.L Unit := ⟨_, shift_mem_lattice (-(φ : ℝ)) base_mem_unit⟩
  let Q : T.L Unit := ⟨_, shift_mem_lattice (φ : ℝ) base_mem_unit⟩
  have hQLeO : Q ≤ O := T.pow_le_pow_of_le _ φ.cast_nonneg _ hC
  have hOLeP : O ≤ P := (shift_zero hC).ge.trans (shift_antitone (neg_nonpos.2 φ.cast_nonneg) hC)
  have hx : x.pt ≤ ShiftValuedLattice.shift r x.pt := x.chain r hr
  have e₁ : drop (trunc x φ).pt.1 x.pt.1 r = ValuedLattice.rel (x.pt ⊓ P ⊔ Q) (ShiftValuedLattice.shift r x.pt) :=
    (rel_shift_eq_drop _ _ r).symm
  have e₂ : drop x.pt.1 (trunc x φ).pt.1 r = ValuedLattice.rel x.pt (ShiftValuedLattice.shift r (x.pt ⊓ P ⊔ Q)) :=
    (rel_shift_eq_drop _ _ r).symm
  have e₃ : drop T.o x.pt.1 r = ValuedLattice.rel O (ShiftValuedLattice.shift r x.pt) := (rel_shift_eq_drop O x.pt r).symm
  have e₄ : drop x.pt.1 T.o r = ValuedLattice.rel x.pt (ShiftValuedLattice.shift r O) := (rel_shift_eq_drop x.pt O r).symm
  rw [e₁, e₂, e₃, e₄]
  refine add_le_add ?_ ?_
  · refine (ValuedLattice.rel_sup_left_le2 _ _ _).trans ?_
    rw [ValuedLattice.rel_eq_zero_of_le (inf_le_left.trans hx), zero_add]
    exact ValuedLattice.rel_mono_left hQLeO _
  · have le : x.pt ⊓ ShiftValuedLattice.shift r O ≤ ShiftValuedLattice.shift r (x.pt ⊓ P ⊔ Q) := by
      rw [OrderIso.map_sup, OrderIso.map_inf]
      exact le_sup_of_le_left (inf_le_inf hx ((ShiftValuedLattice.shift r).monotone hOLeP))
    refine (ValuedLattice.rel_anti_right _ le).trans_eq ?_
    rw [ValuedLattice.rel, ValuedLattice.rel, ← inf_assoc, inf_idem]

theorem tendsto_trunc (x : T.toMeasuredLattice.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hx := x.pt.2
  have hG : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) :=
    ((ImportedChain.integrableOn_pair ImportedChain.o x).add (ImportedChain.integrableOn_pair x ImportedChain.o)).congr_fun
      (fun r _ => by simp only [Pi.add_apply, pairing_eq_of_comparable, ImportedChain.origin_pt, base_val_eq_origin]) measurableSet_Ioi
  have lim : Tendsto (fun φ : ℕ => ∫ r in Ioi (0:ℝ),
      (drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r)) atTop (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun φ => ((antitone_drop (trunc x φ).pt.2 hx).add
      (antitone_drop hx (trunc x φ).pt.2)).measurable.aestronglyMeasurable) hG (fun φ => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      rw [Real.norm_of_nonneg (add_nonneg (drop_nonneg _ _ _) (drop_nonneg _ _ _))]
      exact drop_trunc_le x φ (le_of_lt hr)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      have up := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_rel_trunc x)
      rw [ENNReal.toReal_zero] at up
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
        (fun φ => add_nonneg (drop_nonneg _ _ _) (drop_nonneg _ _ _)) fun φ => ?_
      have ht := (trunc x φ).pt.2
      refine (add_le_add (antitone_drop ht hx (le_of_lt hr)) (antitone_drop hx ht (le_of_lt hr))).trans_eq ?_
      rw [drop_zero2 hx, drop_zero2 ht, Function.comp_apply, ENNReal.toReal_add
        (MeasuredLattice.rel_ne_top (N := T.toMeasuredLattice) _ _) (MeasuredLattice.rel_ne_top (N := T.toMeasuredLattice) _ _)]
  rw [integral_zero] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  have := (lim.const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at this
  exact this.congr fun φ => (dist_eq2 _ _).symm

end AuxiliaryTheory.BaseLattice
