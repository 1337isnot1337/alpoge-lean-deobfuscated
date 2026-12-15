/- Reading edition
Builds the ultraproduct of a family of valued lattices by identifying sequences whose
distances tend to zero along an ultrafilter, and shows the quotient inherits lattice
operations, bounds and a modular strictly monotone valuation.
-/

module

public import P.Auxiliary.V.ValuedLatticeMetricAndCompleteness
public import P.Auxiliary.U.UltrafilterLimitsOfRealSequences

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory.UltraproductTheory
open ValuedLattice
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)]

def ControlledApprox (a b : ∀ i, L i) : Prop := Tendsto (fun i => dist2 (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem ControlledApprox.of_le2 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0))
    (h : ∀ i, dist2 (a i) (b i) ≤ f i) :
    ControlledApprox 𝒰 L a b :=
  squeeze_zero (fun _ => valDist_nonneg _ _) h hf

theorem ControlledApprox.of_eventually_eq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) :
    ControlledApprox 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun _ hi => by simp only [hi, valDist_self])

theorem ControlledApprox.symm {a b : ∀ i, L i} (h : ControlledApprox 𝒰 L a b) : ControlledApprox 𝒰 L b a :=
  Tendsto.congr (fun _ => valDist_comm _ _) h

theorem ControlledApprox.trans {a b c : ∀ i, L i} (h : ControlledApprox 𝒰 L a b) (h' : ControlledApprox 𝒰 L b c) : ControlledApprox 𝒰 L a c :=
  ControlledApprox.of_le2 (by simpa using Tendsto.add h h') fun i => valDist_triangle (a i) (b i) (c i)

theorem ControlledApprox.sup2 {a a' b b' : ∀ i, L i} (h : ControlledApprox 𝒰 L a a') (h' : ControlledApprox 𝒰 L b b') :
    ControlledApprox 𝒰 L (a ⊔ b) (a' ⊔ b') :=
  ControlledApprox.of_le2 (by simpa using Tendsto.add h h') fun i =>
    (valDist_triangle (a i ⊔ b i) (a' i ⊔ b i) (a' i ⊔ b' i)).trans (add_le_add (valDist_sup_le ..)
      (by rw [sup_comm (a' i), sup_comm (a' i)]; exact valDist_sup_le ..))

theorem ControlledApprox.inf2 {a a' b b' : ∀ i, L i} (h : ControlledApprox 𝒰 L a a') (h' : ControlledApprox 𝒰 L b b') :
    ControlledApprox 𝒰 L (a ⊓ b) (a' ⊓ b') :=
  ControlledApprox.of_le2 (by simpa using Tendsto.add h h') fun i =>
    (valDist_triangle (a i ⊓ b i) (a' i ⊓ b i) (a' i ⊓ b' i)).trans (add_le_add (valDist_inf_le ..)
      (by rw [inf_comm (a' i), inf_comm (a' i)]; exact valDist_inf_le ..))

variable (𝒰 L)

def approxSetoid : Setoid (∀ i, L i) :=
  ⟨ControlledApprox 𝒰 L, fun _ => .of_eventually_eq (.of_forall fun _ => rfl), .symm, .trans⟩

def ModThreeReduction : Type u := Quotient (approxSetoid 𝒰 L)

variable {L}

def ModThreeReduction.mk (a : ∀ i, L i) : ModThreeReduction 𝒰 L := Quotient.mk (approxSetoid 𝒰 L) a

variable {𝒰}

theorem ModThreeReduction.mk_surjective3 : Function.Surjective (ModThreeReduction.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem ModThreeReduction.mk_eq_mk_iff2 {a b : ∀ i, L i} : ModThreeReduction.mk 𝒰 a = ModThreeReduction.mk 𝒰 b ↔ ControlledApprox 𝒰 L a b := Quotient.eq

instance : Max (ModThreeReduction 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => ControlledApprox.sup2 h h'⟩
instance : Min (ModThreeReduction 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => ControlledApprox.inf2 h h'⟩

theorem ModThreeReduction.mk_sup (a b : ∀ i, L i) : ModThreeReduction.mk 𝒰 (a ⊔ b) = ModThreeReduction.mk 𝒰 a ⊔ ModThreeReduction.mk 𝒰 b := rfl
theorem ModThreeReduction.mk_inf (a b : ∀ i, L i) : ModThreeReduction.mk 𝒰 (a ⊓ b) = ModThreeReduction.mk 𝒰 a ⊓ ModThreeReduction.mk 𝒰 b := rfl

instance : Lattice (ModThreeReduction 𝒰 L) :=
  Lattice.mk'
    (ModThreeReduction.mk_surjective3.forall₂.2 fun a b => congrArg (ModThreeReduction.mk 𝒰) (sup_comm a b))
    (ModThreeReduction.mk_surjective3.forall₃.2 fun a b c => congrArg (ModThreeReduction.mk 𝒰) (sup_assoc a b c))
    (ModThreeReduction.mk_surjective3.forall₂.2 fun a b => congrArg (ModThreeReduction.mk 𝒰) (inf_comm a b))
    (ModThreeReduction.mk_surjective3.forall₃.2 fun a b c => congrArg (ModThreeReduction.mk 𝒰) (inf_assoc a b c))
    (ModThreeReduction.mk_surjective3.forall₂.2 fun _ _ => congrArg (ModThreeReduction.mk 𝒰) sup_inf_self)
    (ModThreeReduction.mk_surjective3.forall₂.2 fun _ _ => congrArg (ModThreeReduction.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def ModThreeReduction.weightLevelSet : LatticeHom (∀ i, L i) (ModThreeReduction 𝒰 L) := ⟨⟨ModThreeReduction.mk 𝒰, ModThreeReduction.mk_sup⟩, ModThreeReduction.mk_inf⟩

theorem ModThreeReduction.mk_monotone : Monotone (ModThreeReduction.mk 𝒰 (L := L)) := fun _ _ h =>
  sup_eq_right.1 (congrArg (ModThreeReduction.mk 𝒰) (sup_eq_right.2 h))

theorem ModThreeReduction.mk_le_mk_of_eventually {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    ModThreeReduction.mk 𝒰 a ≤ ModThreeReduction.mk 𝒰 b :=
  inf_eq_left.1 <| ModThreeReduction.mk_eq_mk_iff2.2 (.of_eventually_eq (h.mono fun _ => inf_eq_left.2))

instance : BoundedOrder (ModThreeReduction 𝒰 L) where
  top := ModThreeReduction.mk 𝒰 ⊤
  le_top := ModThreeReduction.mk_surjective3.forall.2 fun _ => ModThreeReduction.mk_monotone le_top
  bot := ModThreeReduction.mk 𝒰 ⊥
  bot_le := ModThreeReduction.mk_surjective3.forall.2 fun _ => ModThreeReduction.mk_monotone bot_le

theorem exists_majorant_with_pos_bounds {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm1, hOneLeMSq⟩ := exists_enat_cutoff 𝒰 (fun n i => val (a n i) ≤ M + 1 / (n + 1))
    fun n => ((hw n).eventually (gt_mem_nhds (lt_add_of_le_of_pos (hM n)
      Nat.one_div_pos_of_nat))).mono fun _ h => h.le
  refine ⟨fun i => ⨆ j : {n : ℕ // (n : ℕ∞) < m i}, a j i, fun n => ?_, fun k => ?_⟩
  · filter_upwards [hm1 (n + 1)] with i hi using
      le_iSup_of_le ⟨n, (Nat.cast_lt.2 n.lt_succ_self).trans_le hi⟩ le_rfl
  refine (hm1 (k + 1)).mono fun i hi => ?_
  have hk : (k : ℕ∞) < m i := (Nat.cast_lt.2 k.lt_succ_self).trans_le hi
  have : Nonempty {n : ℕ // (n : ℕ∞) < m i} := ⟨⟨k, hk⟩⟩
  refine (CompleteValuedLattice.isLUB_val_iSup ?_).2 ?_
  · exact Monotone.directed_le fun _ _ h => ha h i
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rcases le_total k n with h | h
  · exact (hOneLeMSq i n hn).trans ((add_le_add_iff_left M).2 (Nat.one_div_le_one_div h))
  · exact (val_mono (ha h i)).trans (hOneLeMSq i k hk)

theorem exists_eventual_lower_bound_with_val {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm1, hOneLeMSq⟩ := exists_enat_cutoff 𝒰 (fun n i => M - 1 / (n + 1) ≤ val (a n i))
    fun n => ((hw n).eventually (lt_mem_nhds ((sub_lt_self M
      Nat.one_div_pos_of_nat).trans_le (hM n)))).mono fun _ h => h.le
  refine ⟨fun i => ⨅ j : {n : ℕ // (n : ℕ∞) < m i}, a j i, fun n => ?_, fun k => ?_⟩
  · filter_upwards [hm1 (n + 1)] with i hi using
      iInf_le_of_le ⟨n, (Nat.cast_lt.2 n.lt_succ_self).trans_le hi⟩ le_rfl
  refine (hm1 (k + 1)).mono fun i hi => ?_
  have hk : (k : ℕ∞) < m i := (Nat.cast_lt.2 k.lt_succ_self).trans_le hi
  have : Nonempty {n : ℕ // (n : ℕ∞) < m i} := ⟨⟨k, hk⟩⟩
  refine (CompleteValuedLattice.isGLB_val_iInf ?_).2 ?_
  · exact Antitone.directed_ge fun _ _ h => ha h i
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rcases le_total k n with h | h
  · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hOneLeMSq i n hn)
  · exact (hOneLeMSq i k hk).trans (val_mono (ha h i))

theorem ModThreeReduction.exists_monotone_lift {A : ℕ → ModThreeReduction 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, ModThreeReduction.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => ModThreeReduction.mk_surjective3 (A n)
  refine ⟨fun n => Nat.rec (r 0) (fun k x => x ⊔ r (k + 1)) n,
    monotone_nat_of_le_succ fun n => le_sup_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih => exact (congrArg₂ (· ⊔ ·) ih (hr _)).trans (sup_eq_right.2 (hA n.le_succ))

theorem ModThreeReduction.exists_antitone_lift {A : ℕ → ModThreeReduction 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, ModThreeReduction.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => ModThreeReduction.mk_surjective3 (A n)
  refine ⟨fun n => Nat.rec (r 0) (fun k x => x ⊓ r (k + 1)) n,
    antitone_nat_of_succ_le fun n => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih => exact (congrArg₂ (· ⊓ ·) ih (hr _)).trans (inf_eq_right.2 (hA n.le_succ))

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), mass2 (L i) ≤ C)
include hC

theorem tendsto_val_ultrafilterLimit (a : ∀ i, L i) :
    Tendsto (fun i => val (a i)) 𝒰 (𝓝 (exists_ultrafilter_limit 𝒰 fun i => val (a i))) :=
  tendsto_ultrafilterLimit_of_bounded 𝒰 (hC.mono fun _ hi =>
    (abs_of_nonneg (CompleteValuedLattice.val_nonneg _)).trans_le ((CompleteValuedLattice.val_le_total _).trans hi))

theorem ControlledApprox.ultrafilterLimit_eq_of_tendsto {a b : ∀ i, L i} (h : ControlledApprox 𝒰 L a b) :
    (exists_ultrafilter_limit 𝒰 fun i => val (a i)) = exists_ultrafilter_limit 𝒰 fun i => val (b i) := by
  refine (AuxiliaryTheory.ultrafilterLimit_eq_of_tendsto ?_).symm
  simpa using (tendsto_val_ultrafilterLimit hC a).sub (squeeze_zero_norm (fun i => abs_val_sub_le_valDist _ _) h)

def ModThreeReduction.val : ModThreeReduction 𝒰 L → ℝ :=
  Quotient.lift (fun a => exists_ultrafilter_limit 𝒰 fun i => AuxiliaryTheory.val (a i)) fun _ _ h => ControlledApprox.ultrafilterLimit_eq_of_tendsto hC h

theorem ModThreeReduction.tendsto_val_of_dist_tendsto_zero (a : ∀ i, L i) :
    Tendsto (fun i => AuxiliaryTheory.val (a i)) 𝒰 (𝓝 (ModThreeReduction.val hC (ModThreeReduction.mk 𝒰 a))) :=
  tendsto_val_ultrafilterLimit hC a

theorem ModThreeReduction.val_sup_add_val_inf2 (A B : ModThreeReduction 𝒰 L) :
    ModThreeReduction.val hC (A ⊔ B) + ModThreeReduction.val hC (A ⊓ B) = ModThreeReduction.val hC A + ModThreeReduction.val hC B := by
  induction A, B using Quotient.inductionOn₂ with | _ a b
  exact tendsto_nhds_unique (((ModThreeReduction.tendsto_val_of_dist_tendsto_zero hC (a ⊔ b)).add (ModThreeReduction.tendsto_val_of_dist_tendsto_zero hC (a ⊓ b))).congr
    fun i => ValuedLattice.val_sup_add_val_inf2 (a i) (b i)) ((ModThreeReduction.tendsto_val_of_dist_tendsto_zero hC a).add (ModThreeReduction.tendsto_val_of_dist_tendsto_zero hC b))

theorem ModThreeReduction.strict : StrictMono (ModThreeReduction.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := ModThreeReduction.mk_surjective3 A
  obtain ⟨b, rfl⟩ := ModThreeReduction.mk_surjective3 B
  have e := (inf_eq_left.2 hAB.le).symm
  rw [e] at hAB ⊢
  have hd := ((ModThreeReduction.tendsto_val_of_dist_tendsto_zero hC b).sub (ModThreeReduction.tendsto_val_of_dist_tendsto_zero hC (a ⊓ b))).congr fun i =>
    (valDist_of_le (inf_le_right : a i ⊓ b i ≤ b i)).symm
  exact (sub_nonneg.1 (ge_of_tendsto' hd fun i => valDist_nonneg _ _)).lt_of_ne fun h =>
    hAB.ne (ModThreeReduction.mk_eq_mk_iff2.2 (by rwa [h, sub_self] at hd))

theorem ModThreeReduction.up (A : ℕ → ModThreeReduction 𝒰 L) (hA : Monotone A)
    (hb : BddAbove (Set.range fun n => ModThreeReduction.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => ModThreeReduction.val hC (A n)) atTop (𝓝 (ModThreeReduction.val hC B)) := by
  obtain ⟨a, ha, hValEq29⟩ := ModThreeReduction.exists_monotone_lift hA
  obtain ⟨b, hab, hTendsto13⟩ := exists_majorant_with_pos_bounds (w := fun n => ModThreeReduction.val hC (A n)) ha
    (fun n => by simpa only [hValEq29 n] using ModThreeReduction.tendsto_val_of_dist_tendsto_zero hC (a n)) (le_ciSup hb)
  have hle : ∀ n, A n ≤ ModThreeReduction.mk 𝒰 b := fun n => hValEq29 n ▸ ModThreeReduction.mk_le_mk_of_eventually (hab n)
  refine ⟨ModThreeReduction.mk 𝒰 b, hle, ?_⟩
  rw [le_antisymm (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
      sub_le_iff_le_add'.2 (le_of_tendsto (ModThreeReduction.tendsto_val_of_dist_tendsto_zero hC b) (hTendsto13 k))))
      (ciSup_le fun n => (ModThreeReduction.strict hC).monotone (hle n))]
  exact tendsto_atTop_ciSup ((ModThreeReduction.strict hC).monotone.comp hA) hb

theorem ModThreeReduction.dropUnit (A : ℕ → ModThreeReduction 𝒰 L) (hA : Antitone A)
    (hb : BddBelow (Set.range fun n => ModThreeReduction.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => ModThreeReduction.val hC (A n)) atTop (𝓝 (ModThreeReduction.val hC B)) := by
  obtain ⟨a, ha, hValEq29⟩ := ModThreeReduction.exists_antitone_lift hA
  obtain ⟨b, hab, hTendsto13⟩ := exists_eventual_lower_bound_with_val (w := fun n => ModThreeReduction.val hC (A n)) ha
    (fun n => by simpa only [hValEq29 n] using ModThreeReduction.tendsto_val_of_dist_tendsto_zero hC (a n)) (ciInf_le hb)
  have hle : ∀ n, ModThreeReduction.mk 𝒰 b ≤ A n := fun n => hValEq29 n ▸ ModThreeReduction.mk_le_mk_of_eventually (hab n)
  refine ⟨ModThreeReduction.mk 𝒰 b, hle, ?_⟩
  rw [le_antisymm (le_ciInf fun n => (ModThreeReduction.strict hC).monotone (hle n))
      (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
        sub_le_comm.1 (ge_of_tendsto (ModThreeReduction.tendsto_val_of_dist_tendsto_zero hC b) (hTendsto13 k))))]
  exact tendsto_atTop_ciInf ((ModThreeReduction.strict hC).monotone.comp_antitone hA) hb

@[reducible] def ModThreeReduction.completeValuedLattice2 : ValuedLattice (ModThreeReduction 𝒰 L) where
  val := ModThreeReduction.val hC
  val_sup_add_val_inf2 := ModThreeReduction.val_sup_add_val_inf2 hC
  strict := ModThreeReduction.strict hC
  up := ModThreeReduction.up hC
  down := ModThreeReduction.dropUnit hC

theorem ModThreeReduction.val_bot4 : ModThreeReduction.val hC ⊥ = 0 :=
  tendsto_nhds_unique (ModThreeReduction.tendsto_val_of_dist_tendsto_zero hC ⊥)
    (tendsto_const_nhds.congr fun i => (CompleteValuedLattice.val_bot (L := L i)).symm)

@[reducible] def ModThreeReduction.completeValuedLattice : CompleteValuedLattice (ModThreeReduction 𝒰 L) := @CompleteValuedLattice.toCompleteValued _ _ _ (ModThreeReduction.completeValuedLattice2 hC) (ModThreeReduction.val_bot4 hC)

end AuxiliaryTheory.UltraproductTheory
